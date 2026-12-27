import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s31135 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 57349) (lf 57349)) (node (lf 125905692565637) (lf 1135032463510175844) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007486189767) (lf 9372062992111659581512) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925227) (lf 140747018862606) (lf 1925227) (lf 1925227))) (node (node (lf 110512261111943) (lf 3539285) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040452263) (lf 9150422815860589019164) (lf 16040452263) (lf 16040452263)) (node (lf 7449731087) (lf 882803944261713956) (lf 7449731087) (lf 7449731087)) (node (lf 70926084186217) (lf 8191246166121964421146) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5838675991) (lf 878300893584719896) (lf 5838675991) (lf 5838675991)) (node (lf 12416622761) (lf 8412490009113151242280) (lf 12416622761) (lf 12416622761)) (node (lf 16711868569) (lf 7305604282303086018568) (lf 16711868569) (lf 16711868569)) (node (lf 13872496543863466164280) (lf 8191345268403510935620) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 121508719730843) (lf 878307492130979886) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697948) (lf 1116987273641721900) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6913040483) (lf 8117261023746805940236) (lf 6913040483) (lf 6913040483)) (lf 140203773386943))) (node (node (node (lf 873787397950718084) (lf 3309861) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745419427) (lf 6198817663272125448220) (lf 11745419427) (lf 11745419427)) (node (lf 13490512009) (lf 1135043453861691488) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 8781641049076476379150) (lf 1941613) (lf 1941613))) (node (node (lf 112160656171140) (lf 3490145) (lf 112160656171140) (lf 112160656171140)) (node (lf 1482805) (lf 963856088607408156) (lf 1482805) (lf 1482805)) (node (lf 16107815116) (lf 16577708126) (lf 16107815116) (lf 16107815116)) (node (lf 2007267) (lf 8191237164420267802660) (lf 2007267) (lf 2007267))) (node (node (lf 1261038683667202056) (lf 878307490923020316) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 16845873339) (lf 9150485872852442087464) (lf 16845873339) (lf 16845873339)) (node (lf 16846135515) (lf 7231970428395444469768) (lf 16846135515) (lf 16846135515)) (lf 17114816731)) (node (node (lf 10551960982613777399830) (lf 1135014320561684532) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 7896161325630509187124) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681061) (lf 129751768203276) (lf 130307497681061) (lf 130307497681061)) (lf 70927023611969))) (node (node (node (lf 10000375941) (lf 3391803) (lf 10000375941) (lf 10000375941)) (node (lf 101166412513444) (lf 8412471988117571960860) (lf 101166412513444) (lf 101166412513444)) (node (lf 1794253) (lf 16577003528) (lf 1794253) (lf 1794253)) (node (lf 139104396091621) (lf 103364025614356) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1812127763) (lf 3457393) (lf 1812127763) (lf 1812127763)) (node (lf 516153) (lf 9298194926834138529820) (lf 516153) (lf 516153)) (node (lf 51132995510293) (lf 1112497972765573188) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131109) (lf 13154189380) (lf 8121131109) (lf 8121131109))) (node (node (lf 85232590957989897477251082) (lf 954870333990141982) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738221977645) (lf 8855473075661373751336) (lf 35738221977645) (lf 35738221977645)) (node (lf 105181121531399715726983244) (lf 8781641045777941495816) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 141304224768237)) (node (node (lf 12953313437) (lf 1035935129564659776) (lf 12953313437) (lf 12953313437)) (node (lf 17248559295) (lf 9298185936127558189114) (lf 17248559295) (lf 17248559295)) (node (lf 108203214782563847118798886) (lf 8707754992490189996044) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304358904001))) (node (node (node (lf 11208351879) (lf 3293509) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 9150359765465805717532) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679557) (lf 9529876494) (lf 1679557) (lf 1679557)) (node (lf 110621361578709332567638062) (lf 9445723839029763080212) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 99516071190675) (lf 3219847) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564823) (lf 9371720695450234617886) (lf 1564823) (lf 1564823)) (node (lf 9003002017000365523092) (lf 78074452492296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 129757271130206) (lf 16443547861) (lf 16443547861))) (node (node (lf 51129237069837) (lf 1080971124227833896) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399665309) (lf 7896107278036934131756) (lf 103916399665309) (lf 103916399665309)) (node (lf 69825364418591) (lf 5682263784414951669772) (lf 69825364418591) (lf 69825364418591)) (lf 9445872513900345131228)) (node (node (lf 1351717) (lf 1144030866671910996) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 9371909869724328706120) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755017) (lf 7231817309306648477710) (lf 66527500755017) (lf 66527500755017)) (lf 3293449)))) (node (node (node (node (lf 548883) (lf 3162395) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 1135033563021803622) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489772093634) (lf 9298185950421209350228) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960547) (lf 8191237152325639897102) (lf 7449960547) (lf 7449960547))) (node (node (lf 900803497552822404) (lf 3490135) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403384938639) (lf 900805693824106524) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695887) (lf 16577429564) (lf 1695887) (lf 1695887)) (node (lf 17248952557) (lf 103365099356196) (lf 17248952557) (lf 17248952557))) (node (node (lf 14429659287) (lf 963877532842246168) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 9371756729744811786280) (lf 12953526425) (lf 12953526425)) (node (lf 16711753881) (lf 8781343808202534502408) (lf 16711753881) (lf 16711753881)) (node (lf 17249018041) (lf 9445804930211334963268) (lf 17249018041) (lf 17249018041))) (node (node (lf 12684861581) (lf 1116999921649516590) (lf 12684861581) (lf 12684861581)) (node (lf 4362592303) (lf 8855464070661142249516) (lf 4362592303) (lf 4362592303)) (node (lf 8634112179769926238370) (lf 90169349013516) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9445881518900173848766))) (node (node (node (lf 2483101701) (lf 3440943) (lf 2483101701) (lf 2483101701)) (node (lf 15503515783) (lf 7895918118056491204636) (lf 15503515783) (lf 15503515783)) (node (lf 13490495625) (lf 9150621013826612281444) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930661) (lf 8781650056275731136526) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1171471) (lf 3359079) (lf 1171471) (lf 1171471)) (node (lf 93091568007182266614972436) (lf 1026906483659112476) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5839151123) (lf 2023528) (lf 5839151123) (lf 5839151123)) (node (lf 2023651) (lf 8707863092075386617892) (lf 2023651) (lf 2023651))) (node (node (lf 1253527) (lf 107212853477404) (lf 1253527) (lf 1253527)) (node (lf 9224227824150620029082) (lf 9298113868637915480104) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070875) (lf 7305793433487435923464) (lf 14967070875) (lf 14967070875)) (lf 9372081034554964132026)) (node (node (lf 14966579355) (lf 963877535123947578) (lf 14966579355) (lf 14966579355)) (node (lf 12819226783) (lf 864793389479493690) (lf 12819226783) (lf 12819226783)) (node (lf 130307497435301) (lf 7305757406889440149516) (lf 130307497435301) (lf 130307497435301)) (lf 70926889525345))) (node (node (node (lf 13221666949) (lf 3244349) (lf 13221666949) (lf 13221666949)) (node (lf 12550791341) (lf 9297915703657241051164) (lf 12550791341) (lf 12550791341)) (node (lf 1925327) (lf 1112473779751305228) (lf 1925327) (lf 1925327)) (node (lf 139104127590573) (lf 122055723565076) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403111059) (lf 3424627) (lf 10403111059) (lf 10403111059)) (node (lf 516119) (lf 9372062967922403770396) (lf 516119) (lf 516119)) (node (lf 14832804051) (lf 1153057309057876060) (lf 14832804051) (lf 14832804051)) (node (lf 8389566549) (lf 120959567364166) (lf 8389566549) (lf 8389566549))) (node (node (lf 120409073901723) (lf 1116999920575774750) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311917) (lf 6862999537914772619308) (lf 68723839311917) (lf 68723839311917)) (node (lf 121510733455517) (lf 8781650052977196253192) (lf 121510733455517) (lf 121510733455517)) (lf 139105067180221)) (node (node (lf 10604478616) (lf 1144021520621748288) (lf 10604478616) (lf 10604478616)) (node (lf 1153027620231151800) (lf 9150485886046581620800) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108016365720846534) (lf 8781641047976964751372) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 141303956250817))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906218149) (lf 9150368772665060474908) (lf 15906218149) (lf 15906218149)) (node (lf 14832738501) (lf 9932529684) (lf 14832738501) (lf 14832738501)) (node (lf 132507192058031) (lf 8707601877799440515098) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525703317) (lf 3441021) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361316282518) (lf 9298059819944828796958) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12618104422856248573974) (lf 81372987424776) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 991351) (lf 15972810856) (lf 991351) (lf 991351))) (node (node (lf 51131384569877) (lf 878300894926897196) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021021) (lf 9150485875051465343020) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699579551) (lf 7231790286609372577804) (lf 140202699579551) (lf 140202699579551)) (lf 9335178535360133824700)) (node (node (lf 55528894308389) (lf 1117010368419266646) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907571875973) (lf 1144024264971386952) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454227529) (lf 8117306060842591354894) (lf 62129454227529) (lf 62129454227529)) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3293467) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1144046259834699888) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1135024762163822678) (lf 1646665) (lf 1646665)) (node (lf 15906726115) (lf 9445615749340171108366) (lf 15906726115) (lf 15906726115))) (node (node (lf 900812294652502148) (lf 3277149) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 434227) (lf 9298059818845317169180) (lf 434227) (lf 434227)) (node (lf 16040845519) (lf 13288128563) (lf 16040845519) (lf 16040845519)) (node (lf 958515) (lf 122056797306916) (lf 958515) (lf 958515))) (node (node (lf 14429708439) (lf 1116999920173121560) (lf 14429708439) (lf 14429708439)) (node (lf 1531963) (lf 9150422822457658785832) (lf 1531963) (lf 1531963)) (node (lf 136353804779672) (lf 107761266884616) (lf 136353804779672) (lf 136353804779672)) (lf 8389615723)) (node (node (lf 121506572181645) (lf 878307492533633076) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228341791) (lf 9150620983040286703660) (lf 4228341791) (lf 4228341791)) (node (lf 59930430971973) (lf 8707601870102859120652) (lf 59930430971973) (lf 59930430971973)) (lf 70927023841393))) (node (node (node (lf 4630618117) (lf 3473717) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 9297870667660967264284) (lf 57727112224777) (lf 57727112224777)) (node (lf 647235) (lf 9372081021903331885156) (lf 647235) (lf 647235)) (node (lf 110016824881924623630630956) (lf 84672327663636) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 95668115988614) (lf 3244397) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702859460773) (lf 1144000075715575836) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916691) (lf 16577822828) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 122058407919676) (lf 2056403) (lf 2056403))) (node (node (lf 10268876937) (lf 1116999920441557020) (lf 10268876937) (lf 10268876937)) (node (lf 35738222026781) (lf 1026913080728879144) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 8781532959386884407304) (lf 1810525) (lf 1810525)) (lf 70926889558109)) (node (node (lf 14966579343) (lf 1116999922454822970) (lf 14966579343) (lf 14966579343)) (node (lf 1441187619047702584) (lf 9371846811632964010042) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1062975421309026468) (lf 8117450174931155845132) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 70926621089857))) (node (node (node (lf 1006706695) (lf 3408193) (lf 1006706695) (lf 1006706695)) (node (lf 128654538801314) (lf 7084324429206577840156) (lf 128654538801314) (lf 128654538801314)) (node (lf 1053962173398220994) (lf 16577036300) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9298240007368015970476) (lf 140747421515796) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 29139004497941) (lf 3375481) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564857) (lf 756691605259616286) (lf 1564857) (lf 1564857)) (node (lf 14832804037) (lf 76974940848136) (lf 14832804037) (lf 14832804037)) (node (lf 7852433461) (lf 130855172161606) (lf 7852433461) (lf 7852433461))) (node (node (lf 981886983952629915) (lf 878297596123529256) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723570810909) (lf 7084387488397454164012) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135028616763703452) (lf 1152996279988322312) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304224719037)) (node (node (lf 12886179992) (lf 1135017070347386952) (lf 12886179992) (lf 12886179992)) (node (lf 680003) (lf 1144019866924875840) (lf 680003) (lf 680003)) (node (lf 9076870067985174806694) (lf 1062926485121990668) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162371))) (node (node (node (lf 2751537157) (lf 3162443) (lf 2751537157) (lf 2751537157)) (node (lf 103915460010125) (lf 7379508363183486566428) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832738445) (lf 10335182874) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762366017742) (lf 120956614574106) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117110136283269) (lf 3383707) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120639541) (lf 9298122870339612098590) (lf 8120639541) (lf 8120639541)) (node (lf 14967038103) (lf 8117233999950018412552) (lf 14967038103) (lf 14967038103)) (node (lf 2040055) (lf 140753461313646) (lf 2040055) (lf 2040055))) (node (node (lf 10537361549) (lf 963877534184423468) (lf 10537361549) (lf 10537361549)) (node (lf 106115557073053) (lf 8412670155297269645356) (lf 106115557073053) (lf 106115557073053)) (node (lf 1144036915530023070) (lf 666609717644263436) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 115457138711704186634747998)) (node (node (lf 88255274414894044227608580) (lf 126456924258400) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412670170696942895236) (lf 9371972920119112007752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139051561) (lf 103363622961166) (lf 57731139051561) (lf 57731139051561)) (lf 3162383)))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 1597575) (lf 1597575)) (node (lf 11342766243) (lf 9150395792063801491480) (lf 11342766243) (lf 11342766243)) (node (lf 57729259970569) (lf 9372081014206750490710) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846282987) (lf 9445624756539425865742) (lf 16846282987) (lf 16846282987))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 1482931) (lf 8855392004271011168284) (lf 1482931) (lf 1482931)) (node (lf 16174915785) (lf 14765416540) (lf 16174915785) (lf 16174915785)) (node (lf 679987) (lf 140748495257636) (lf 679987) (lf 679987))) (node (node (lf 1261021641035644936) (lf 878296495806578716) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11585104751532957909018) (lf 900812290893873192) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869851) (lf 9127657480) (lf 6241869851) (lf 6241869851)) (lf 16980599019)) (node (node (lf 1302559) (lf 1026927929504596020) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 837768493180338228) (lf 8523341855) (lf 8523341855)) (node (lf 59930162274341) (lf 108861046964236) (lf 59930162274341) (lf 59930162274341)) (lf 70927023808609))) (node (node (node (lf 9463472261) (lf 3408183) (lf 9463472261) (lf 9463472261)) (node (lf 10920940896786378440712) (lf 6862945485923151052828) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 876635) (lf 2023475) (lf 876635) (lf 876635)) (node (lf 110016824881924623227781164) (lf 9445426601454356086804) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 927837191354310790) (lf 3211631) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 9002857885867424759972) (lf 9298185919634883772444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 17180917811) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 140750105870396) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 878297595452440606) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 8486529186987256873000) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555767837) (lf 8707754990291166740488) (lf 53332555767837) (lf 53332555767837)) (lf 68727329235005)) (node (node (lf 122606218043535) (lf 954870336271843392) (lf 122606218043535) (lf 122606218043535)) (node (lf 1441222253865320504) (lf 9150539925943575281722) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1892455) (lf 9445615748240659480588) (lf 1892455) (lf 1892455)) (lf 141304359002353))) (node (node (node (lf 10134560903) (lf 3178821) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 774704904257503260) (lf 1417261) (lf 1417261)) (node (lf 5167947789) (lf 98415686778892) (lf 5167947789) (lf 5167947789)) (node (lf 61030076833839) (lf 8191237155624174780436) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 83418980732527781374738436) (lf 3473785) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564851) (lf 7895981169550786134046) (lf 1564851) (lf 1564851)) (node (lf 14295802005) (lf 630578721601978376) (lf 14295802005) (lf 14295802005)) (node (lf 16712114357) (lf 129757136912476) (lf 16712114357) (lf 16712114357))) (node (node (lf 15944730714125) (lf 954870334661230632) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557187757) (lf 8412553061706957799468) (lf 106115557187757) (lf 106115557187757)) (node (lf 1826911) (lf 78074720927756) (lf 1826911) (lf 1826911)) (lf 139104664527069)) (node (node (lf 1351843) (lf 1035944475614822484) (lf 1351843) (lf 1351843)) (node (lf 1859779) (lf 9298113886230101524552) (lf 1859779) (lf 1859779)) (node (lf 57731273498665) (lf 7305577264003856629774) (lf 57731273498665) (lf 57731273498665)) (lf 3326211))) (node (node (node (lf 40134926082057) (lf 3293515) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062952877763625100) (lf 837755299040804892) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731143) (lf 1112492472388780058) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 130852219371546) (lf 1974385) (lf 1974385))) (node (node (lf 7822230218758660702340) (lf 878288798956634136) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825541145) (lf 9298275992726942973982) (lf 3825541145) (lf 3825541145)) (node (lf 16711868629) (lf 8781316786604770230280) (lf 16711868629) (lf 16711868629)) (node (lf 2039929) (lf 8781532987974186729532) (lf 2039929) (lf 2039929))) (node (node (lf 103914386186389) (lf 1080971124496269356) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100905971885) (lf 9150548925446248644652) (lf 139100905971885) (lf 139100905971885)) (node (lf 193520556818524) (lf 84671790792716) (lf 193520556818524) (lf 193520556818524)) (lf 141304358985951)) (node (node (lf 125905692598437) (lf 139651063988320) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768226848834) (lf 9371981927318366765128) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500509225) (lf 122055320911886) (lf 66527500509225) (lf 66527500509225)) (lf 3277077))))) (node (node (node (node (node (lf 155655) (lf 3473689) (lf 155655) (lf 155655)) (node (lf 125906229436549) (lf 1144039662764933220) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 9372081006510169096264) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 7231970431693979353102) (lf 7449976939) (lf 7449976939))) (node (node (lf 92919001325701) (lf 3359063) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819226767) (lf 9297996768450533867548) (lf 12819226767) (lf 12819226767)) (node (lf 1695943) (lf 1112496871106445348) (lf 1695943) (lf 1695943)) (node (lf 1657395039200706664) (lf 8707755000186771390490) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5838725143) (lf 878304192119652376) (lf 5838725143) (lf 5838725143)) (node (lf 12416622745) (lf 9150359772062875484200) (lf 12416622745) (lf 12416622745)) (node (lf 16711852233) (lf 8191047997842755108872) (lf 16711852233) (lf 16711852233)) (node (lf 13872528070710259417144) (lf 990899677141106756) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537312397) (lf 954870335063883822) (lf 10537312397) (lf 10537312397)) (node (lf 9298023808194401632412) (lf 1135001672419639340) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15504023779) (lf 8191048000041778364428) (lf 15504023779) (lf 15504023779)) (lf 9445881521099734106334))) (node (node (node (lf 1089541) (lf 3424553) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 6346391615862070296604) (lf 15503515811) (lf 15503515811)) (node (lf 13490512009) (lf 1144050653250650208) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478821) (lf 9445723835731228196878) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 112161729912964) (lf 3514795) (lf 112161729912964) (lf 112161729912964)) (node (lf 33538661720085) (lf 9150548916650155622428) (lf 33538661720085) (lf 33538661720085)) (node (lf 16107815112) (lf 852019) (lf 16107815112) (lf 16107815112)) (node (lf 2007251) (lf 8707745998485074772004) (lf 2007251) (lf 2007251))) (node (node (lf 10268893333) (lf 900827138327379996) (lf 10268893333) (lf 10268893333)) (node (lf 138001394393243) (lf 9371846801737359360040) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853147) (lf 8117414143935113560072) (lf 14832853147) (lf 14832853147)) (lf 17114816699)) (node (node (lf 10671579287) (lf 1144021519816441908) (lf 10671579287) (lf 10671579287)) (node (lf 12819325103) (lf 1135006070466150452) (lf 12819325103) (lf 12819325103)) (node (lf 125909316706469) (lf 130851279847436) (lf 125909316706469) (lf 125909316706469)) (lf 70926889590897))) (node (node (node (lf 11074117765) (lf 3440955) (lf 11074117765) (lf 11074117765)) (node (lf 92919873962120) (lf 8486258964412544385052) (lf 92919873962120) (lf 92919873962120)) (node (lf 1925325) (lf 1112492471180820488) (lf 1925325) (lf 1925325)) (node (lf 132507057823917) (lf 107762072190996) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 466983) (lf 9150666010240467468316) (lf 466983) (lf 466983)) (node (lf 64327135043605) (lf 135802840219716) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131093) (lf 129755526299716) (lf 8121131093) (lf 8121131093))) (node (node (lf 85232590957988797898440714) (lf 963877533244899358) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738221977629) (lf 9150620980841263448104) (lf 35738221977629) (lf 35738221977629)) (node (lf 105180088500219139439820828) (lf 9445723832432693313544) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 141304224768221)) (node (node (lf 12953313433) (lf 1080971125838446656) (lf 12953313433) (lf 12953313433)) (node (lf 12953559225) (lf 9298194943326812946490) (lf 12953559225) (lf 12953559225)) (node (lf 108203214755541699262988326) (lf 8781541968785162420236) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 141304224751857))) (node (node (node (lf 13355835527) (lf 3342661) (lf 13355835527) (lf 13355835527)) (node (lf 1351139265865949220) (lf 9297933718055750565916) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 1810637) (lf 12013649934) (lf 1810637) (lf 1810637)) (node (lf 110621361578709332299202606) (lf 999880488116797460) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 99516339626131) (lf 3375485) (lf 99516339626131) (lf 99516339626131)) (node (lf 2023615) (lf 9297942726354516951070) (lf 2023615) (lf 2023615)) (node (lf 1761367) (lf 8117206978352254140424) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 130856782774366) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569883) (lf 1116999921246863400) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021045) (lf 900814489917128748) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424664186958) (lf 6051198665889813790732) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9445872513900345131196)) (node (node (lf 29140078338083) (lf 117660831187030) (lf 29140078338083) (lf 29140078338083)) (node (lf 97926681079912863791333380) (lf 1035937872303882312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500754985) (lf 90169483231246) (lf 66527500754985) (lf 66527500754985)) (lf 3326217)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 1144040762276560998) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7896134315035445444742) (lf 9298239993616737894484) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255299691) (lf 882783599270068238) (lf 8255299691) (lf 8255299691))) (node (node (lf 900812293645844612) (lf 3539287) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131404458745999) (lf 8412616103305648078876) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966972615) (lf 13153894451) (lf 14966972615) (lf 14966972615)) (node (lf 140753663541484) (lf 107763145932836) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10671546515) (lf 107212585041944) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 7822257249148155150376) (lf 16711688377) (lf 16711688377)) (node (lf 136353804878024) (lf 90169080578056) (lf 136353804878024) (lf 136353804878024)) (node (lf 1153058410315284664) (lf 1062958370959196230) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14832345229) (lf 1135014320159031342) (lf 14832345229) (lf 14832345229)) (node (lf 4362592287) (lf 9150611975841031946284) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 7231862344203410636812) (lf 1876069) (lf 1876069)) (lf 9408965512754617893054))) (node (node (node (lf 4630585349) (lf 3375413) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 711654509474201628) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646729) (lf 9150666049822886068324) (lf 1646729) (lf 1646729)) (node (lf 62129722662957) (lf 9445732842930482954254) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 3154239495) (lf 3309929) (lf 3154239495) (lf 3154239495)) (node (lf 103916265447573) (lf 1080949679992864796) (lf 103916265447573) (lf 103916265447573)) (node (lf 102157552558725185994768402) (lf 15838576691) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023635) (lf 107764756545596) (lf 2023635) (lf 2023635))) (node (node (lf 10268876937) (lf 1026927927893983260) (lf 10268876937) (lf 10268876937)) (node (lf 1548349) (lf 963862685677174824) (lf 1548349) (lf 1548349)) (node (lf 14698569883) (lf 8191237149027105013768) (lf 14698569883) (lf 14698569883)) (lf 2072701)) (node (node (lf 10671546511) (lf 107214866743354) (lf 10671546511) (lf 10671546511)) (node (lf 17114325167) (lf 900822186498523194) (lf 17114325167) (lf 17114325167)) (node (lf 134705543946405) (lf 8117414146134136815628) (lf 134705543946405) (lf 134705543946405)) (lf 70926889525313))) (node (node (node (lf 13221798021) (lf 3277117) (lf 13221798021) (lf 13221798021)) (node (lf 15772115117) (lf 9371702679952213475356) (lf 15772115117) (lf 15772115117)) (node (lf 1794243) (lf 9395658764) (lf 1794243) (lf 1794243)) (node (lf 9298240007368016167116) (lf 9932963860) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161240211) (lf 3473779) (lf 14161240211) (lf 14161240211)) (node (lf 319511) (lf 9372080982320913285148) (lf 319511) (lf 319511)) (node (lf 14295916741) (lf 135804585050206) (lf 14295916741) (lf 14295916741)) (node (lf 8389566517) (lf 122059079008326) (lf 8389566517) (lf 8389566517))) (node (node (lf 120409073868947) (lf 1135014319085289502) (lf 120409073868947) (lf 120409073868947)) (node (lf 68723839311901) (lf 7084360466799689891884) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053717661) (lf 9445732839631948070920) (lf 139103053717661) (lf 139103053717661)) (lf 139105067049149)) (node (node (lf 105563720745112) (lf 109964249792584) (lf 105563720745112) (lf 105563720745112)) (node (lf 1597507) (lf 9371846814931498893376) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846502) (lf 9445723834631716569100) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1157564759124410560))) (node (node (node (lf 1122313) (lf 3260743) (lf 1122313) (lf 1122313)) (node (lf 12684992653) (lf 9297942725255005323292) (lf 12684992653) (lf 12684992653)) (node (lf 15906480325) (lf 12013699092) (lf 15906480325) (lf 15906480325)) (node (lf 140203907735759) (lf 103364428267546) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 99516071190661) (lf 3506557) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 9371846796239801221150) (lf 1515577) (lf 1515577)) (node (lf 14967038163) (lf 6936642379230459625480) (lf 14967038163) (lf 14967038163)) (node (lf 1040503) (lf 17180917864) (lf 1040503) (lf 1040503))) (node (node (lf 51131384569869) (lf 878304193461829676) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557138605) (lf 9298059827641410191404) (lf 106115557138605) (lf 106115557138605)) (node (lf 1144036915530088654) (lf 7305577262904345001996) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 9445872510601273245884)) (node (node (lf 55528894341157) (lf 1135024766928781398) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 8486529204579442917448) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454227497) (lf 8191093037137563779086) (lf 62129454227497) (lf 62129454227497)) (lf 3260685)))) (node (node (node (node (lf 1597573) (lf 3326235) (lf 1597573) (lf 1597573)) (node (lf 3154452519) (lf 1135043458626453624) (lf 3154452519) (lf 3154452519)) (node (lf 57729259987013) (lf 9298185951520720978006) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846266603) (lf 8117459183229922230286) (lf 16846266603) (lf 16846266603))) (node (node (lf 106507) (lf 3293533) (lf 106507) (lf 106507)) (node (lf 483379) (lf 9371846795140289593372) (lf 483379) (lf 483379)) (node (lf 14966972559) (lf 13289021510) (lf 14966972559) (lf 14966972559)) (node (lf 1007699) (lf 11006705700) (lf 1007699) (lf 1007699))) (node (node (lf 14429642887) (lf 1135014318682636312) (lf 14429642887) (lf 14429642887)) (node (lf 11584834534455804051482) (lf 9297996775047603634216) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136353670561944) (lf 108860778528776) (lf 136353670561944) (lf 136353670561944)) (lf 8389615675)) (node (node (lf 121508719730837) (lf 954870335466537012) (lf 121508719730837) (lf 121508719730837)) (node (lf 8523341883) (lf 9297996778346138517550) (lf 8523341883) (lf 8523341883)) (node (lf 59930430971941) (lf 9445471633052583362572) (lf 59930430971941) (lf 59930430971941)) (lf 70927023841377))) (node (node (node (lf 2483200005) (lf 3506485) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999369) (lf 9371657643955939688476) (lf 57728185999369) (lf 57728185999369)) (node (lf 745551) (lf 9150666050922397696102) (lf 745551) (lf 745551)) (node (lf 110016382146554406048989228) (lf 6936669407425293664276) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113260302033030) (lf 3260781) (lf 113260302033030) (lf 113260302033030)) (node (lf 134702859460757) (lf 8486529180390187106332) (lf 134702859460757) (lf 134702859460757)) (node (lf 14698602707) (lf 15972810803) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 12617318460) (lf 2056371) (lf 2056371))) (node (node (lf 12416393353) (lf 1135014318951071772) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311931) (lf 1116985074618466344) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057755) (lf 9445615746041636225032) (lf 68725987057755) (lf 68725987057755)) (lf 70926889492573)) (node (node (lf 14966841503) (lf 1135014320964337722) (lf 14966841503) (lf 14966841503)) (node (lf 11806492703664705601592) (lf 954865382027067450) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1099004218327990436) (lf 8191237151226128269324) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 70926620958785))) (node (node (node (lf 4764803079) (lf 3440961) (lf 4764803079) (lf 4764803079)) (node (lf 128655344124076) (lf 7379472334386467536924) (lf 128655344124076) (lf 128655344124076)) (node (lf 1679437) (lf 1112496869495832588) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 7231970434992514236436) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46731190542357) (lf 3408249) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515687) (lf 9150341752166807830558) (lf 1515687) (lf 1515687)) (node (lf 16443482325) (lf 7305541231908302716936) (lf 16443482325) (lf 16443482325)) (node (lf 16980582645) (lf 140750776959046) (lf 16980582645) (lf 16980582645))) (node (node (lf 981886983818403986) (lf 878300894658461736) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723570745373) (lf 7379535393577343860780) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135028616763637916) (lf 8781713103371979554824) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 141304224653533)) (node (node (lf 1335331) (lf 1144024269602144328) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 9298185939426093072448) (lf 1614019) (lf 1614019)) (node (lf 62129454243941) (lf 1152998479011577868) (lf 62129454243941) (lf 62129454243941)) (lf 3227907))) (node (node (node (lf 2751668233) (lf 3195211) (lf 2751668233) (lf 2751668233)) (node (lf 130304812884133) (lf 7084387479601361141788) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480269) (lf 12013748250) (lf 15906480269) (lf 15906480269)) (node (lf 8855513644349823500462) (lf 122056126218266) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6641530511650192507012) (lf 3441023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543145) (lf 1134993975838244894) (lf 4362543145) (lf 4362543145)) (node (lf 14430036119) (lf 8191020976244990836744) (lf 14430036119) (lf 14430036119)) (node (lf 2089207) (lf 7305793462074738245692) (lf 2089207) (lf 2089207))) (node (node (lf 12684861595) (lf 107213927219244) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472877) (lf 9150539918246993887276) (lf 139101174472877) (lf 139101174472877)) (node (lf 1144036915261587614) (lf 8781316788803793485836) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 115457138711704186634747966)) (node (node (lf 99517145063587) (lf 131954482479200) (lf 99517145063587) (lf 99517145063587)) (node (lf 8412670172895966150788) (lf 8855473093253559795784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642313) (lf 107761669537806) (lf 66528037642313) (lf 66528037642313)) (lf 3211535)))) (node (node (node (node (lf 1335443) (lf 3490079) (lf 1335443) (lf 1335443)) (node (lf 11745435815) (lf 8486403077401597247512) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 1117018059967332448) (lf 13490512069) (lf 13490512069)) (node (lf 1958123) (lf 8191345238716696985614) (lf 1958123) (lf 1958123))) (node (node (lf 3020136461) (lf 3342687) (lf 3020136461) (lf 3020136461)) (node (lf 1532083) (lf 9150539909450900865052) (lf 1532083) (lf 1532083)) (node (lf 131955221430472) (lf 16577691740) (lf 131955221430472) (lf 131955221430472)) (node (lf 111830139851395718072385586) (lf 7231970443788607258660) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1261038683667218452) (lf 878297595318222876) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12819341499) (lf 8412616109902717845544) (lf 12819341499) (lf 12819341499)) (node (lf 6376087579) (lf 129751499767816) (lf 6376087579) (lf 6376087579)) (lf 16980599003)) (node (node (lf 52228882915351) (lf 1035935128759353396) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953575611) (lf 864790090944610356) (lf 12953575611) (lf 12953575611)) (node (lf 107598678076773038304280612) (lf 120955675049996) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70927023808577))) (node (node (node (lf 10000343173) (lf 3424567) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 7379454319987958022172) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291233317385855844362) (lf 1112466082901360648) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 139104396091627) (lf 90169885884436) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1006739465) (lf 3260783) (lf 1006739465) (lf 1006739465)) (node (lf 9002857885867424759956) (lf 9371972895929856196636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51132995625029) (lf 17181335680) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056518695862450) (lf 108864805060676) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 32437673631771) (lf 878300893987373086) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064438813) (lf 8855464068462118993960) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057741) (lf 8781541966586139164680) (lf 68725987057741) (lf 68725987057741)) (lf 68726792364093)) (node (node (lf 122608365592719) (lf 963877535526600768) (lf 122608365592719) (lf 122608365592719)) (node (lf 1441222253865304120) (lf 9298113878533520130106) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 57731273482311) (lf 8117459182130410602508) (lf 57731273482311) (lf 57731273482311)) (lf 141304359002305))) (node (node (node (lf 11208302727) (lf 3195205) (lf 11208302727) (lf 11208302727)) (node (lf 33538124849165) (lf 8412490002516081475612) (lf 33538124849165) (lf 33538124849165)) (node (lf 7315628109) (lf 135799082123276) (lf 7315628109) (lf 7315628109)) (node (lf 69826438291503) (lf 882786897804951572) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980840614172431630340) (lf 3506553) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466535) (lf 774706003769131038) (lf 1466535) (lf 1466535)) (node (lf 16443416725) (lf 8707493781512778776584) (lf 16443416725) (lf 16443416725)) (node (lf 16980549861) (lf 130856648556636) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025429) (lf 107213658783784) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557187741) (lf 864785692898099244) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825498701911) (lf 6936615359831718608908) (lf 69825498701911) (lf 69825498701911)) (lf 139104664527037)) (node (node (lf 15235063971) (lf 1080980471888609364) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 9371900862525073948744) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 8191020979543525720078) (lf 66528037642343) (lf 66528037642343)) (lf 3514795))) (node (node (node (lf 79791760605869319544422404) (lf 3342667) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1433647) (lf 8412553052910864777244) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 11006271524) (lf 5302181903) (lf 5302181903)) (node (lf 62129856946281) (lf 140747824168986) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822230220957683957892) (lf 878294296514854936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120639529) (lf 7379472340983537303592) (lf 8120639529) (lf 8120639529)) (node (lf 14430150809) (lf 9445399573259522048008) (lf 14430150809) (lf 14430150809)) (node (lf 13872528070710259515496) (lf 9445615774628938547260) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 121506572230805) (lf 1116999921515298860) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100905971869) (lf 9298122878036193493036) (lf 139100905971869) (lf 139100905971869)) (node (lf 1585337444088922204) (lf 6936669403027247153164) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 141304358887647)) (node (node (lf 125906229469349) (lf 1035953271707844708) (lf 125906229469349) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 9150666034429723279432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487820872) (lf 9530310670) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3293461))))) (node (node (node (node (node (lf 286727) (lf 3490073) (lf 286727) (lf 286727)) (node (lf 6641602578041397330052) (lf 1080990367493259366) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007083520135) (lf 1026937269984690260) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315742819) (lf 7305793436785970806798) (lf 7315742819) (lf 7315742819))) (node (node (lf 110512261243017) (lf 3408215) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040583343) (lf 9371783744745506291740) (lf 16040583343) (lf 16040583343)) (node (lf 1827023) (lf 12616958003) (lf 1827023) (lf 1827023)) (node (lf 16175194349) (lf 8191345245313766752282) (lf 16175194349) (lf 16175194349))) (node (node (lf 10268893331) (lf 878307490654584856) (lf 10268893331) (lf 10268893331)) (node (lf 16711622837) (lf 810740298346299432) (lf 16711622837) (lf 16711622837)) (node (lf 14295834777) (lf 693629116385280008) (lf 14295834777) (lf 14295834777)) (node (lf 17249018101) (lf 8707854102468317904964) (lf 17249018101) (lf 17249018101))) (node (node (lf 12684861589) (lf 963877534318641198) (lf 12684861589) (lf 12684861589)) (node (lf 9298023808193998979228) (lf 1144008871808598060) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772475619) (lf 693631315408535564) (lf 15772475619) (lf 15772475619)) (lf 9445881521099734106302))) (node (node (node (lf 872488965) (lf 3457321) (lf 872488965) (lf 872488965)) (node (lf 11745419399) (lf 6862900449926877265948) (lf 11745419399) (lf 11745419399)) (node (lf 1646789) (lf 1144052852273938528) (lf 1646789) (lf 1646789)) (node (lf 59930565189677) (lf 999877189581914126) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 112161730035853) (lf 3539297) (lf 112161730035853) (lf 112161730035853)) (node (lf 93091568025198314593337380) (lf 9298122869240100470812) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16107798728) (lf 1466472) (lf 16107798728) (lf 16107798728)) (node (lf 2007219) (lf 8707755005684329529380) (lf 2007219) (lf 2007219))) (node (node (lf 84122774184073) (lf 954870333855924252) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325083) (lf 954855486422417448) (lf 12819325083) (lf 12819325083)) (node (lf 14967070931) (lf 846751503716155400) (lf 14967070931) (lf 14967070931)) (lf 16846250171)) (node (node (lf 10671579279) (lf 878307492936286266) (lf 10671579279) (lf 10671579279)) (node (lf 12819325087) (lf 9298185932829023305780) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079493) (lf 140746884644876) (lf 134706081079493) (lf 134706081079493)) (lf 70926889590881))) (node (node (node (lf 13221601413) (lf 3506491) (lf 13221601413) (lf 13221601413)) (node (lf 101166412513416) (lf 8855193845887406506012) (lf 101166412513416) (lf 101166412513416)) (node (lf 1695939) (lf 1112511162878771208) (lf 1695939) (lf 1695939)) (node (lf 139104396091565) (lf 108861583835156) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403094675) (lf 3359091) (lf 10403094675) (lf 10403094675)) (node (lf 466967) (lf 9298239962830412316700) (lf 466967) (lf 466967)) (node (lf 12544308438262509879364) (lf 1112519962998456388) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121131061) (lf 130855037943876) (lf 8121131061) (lf 8121131061))) (node (node (lf 85232590957989897410068490) (lf 107212987695134) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 68723839311925) (lf 9150666016837537234984) (lf 68723839311925) (lf 68723839311925)) (node (lf 105181121531399715726917660) (lf 999873891047030792) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 141304224768189)) (node (node (lf 12953297049) (lf 1116999922857476160) (lf 12953297049) (lf 12953297049)) (node (lf 17248559293) (lf 9298276008120105762874) (lf 17248559293) (lf 17248559293)) (node (lf 131407143526567) (lf 8191345237617185357836) (lf 131407143526567) (lf 131407143526567)) (lf 141304224751809))) (node (node (node (lf 13355901063) (lf 3162439) (lf 13355901063) (lf 13355901063)) (node (lf 12684992677) (lf 9371720694350722990108) (lf 12684992677) (lf 12684992677)) (node (lf 1941709) (lf 16577052686) (lf 1941709) (lf 1941709)) (node (lf 140203907735787) (lf 90170288537626) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117110136283283) (lf 3391869) (lf 117110136283283) (lf 117110136283283)) (node (lf 1368215) (lf 9297996769550045495326) (lf 1368215) (lf 1368215)) (node (lf 52232641470535) (lf 8190993954647226564616) (lf 52232641470535) (lf 52232641470535)) (node (lf 16443416757) (lf 140752387571806) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537050976269) (lf 1135014319756378152) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399599773) (lf 8412616112101741101100) (lf 103916399599773) (lf 103916399599773)) (node (lf 105784551419033653416149022) (lf 81373255860236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445872513900345000124)) (node (node (lf 29140078370853) (lf 1026938375871692886) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 1117002666804510792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273269289) (lf 7231862345302922264590) (lf 57731273269289) (lf 57731273269289)) (lf 3178765)))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1117024662070427760) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 9298276022413756923988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355992209000642732130) (lf 8707745986390446866446) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 7379454317793297612932) (lf 3178845) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176664227982) (lf 8486403079600620503068) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040714439) (lf 13154803780) (lf 16040714439) (lf 16040714439)) (node (lf 1007733) (lf 108862657576996) (lf 1007733) (lf 1007733))) (node (node (lf 14429642899) (lf 1026927927625547800) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 837761896110571560) (lf 12416524441) (lf 12416524441)) (node (lf 117661972889752) (lf 8191093033839028895752) (lf 117661972889752) (lf 117661972889752)) (node (lf 2056315) (lf 1071978764487688286) (lf 2056315) (lf 2056315))) (node (node (lf 14832607389) (lf 1144021519413788718) (lf 14832607389) (lf 14832607389)) (node (lf 8523358271) (lf 9298185928430976794668) (lf 8523358271) (lf 8523358271)) (node (lf 57731139264581) (lf 8117306059743079727116) (lf 57731139264581) (lf 57731139264581)) (lf 2105473))) (node (node (node (lf 1409392645) (lf 3391797) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 8412426952121298173980) (lf 1384489) (lf 1384489)) (node (lf 647245) (lf 9298276031209849946212) (lf 647245) (lf 647245)) (node (lf 68726792429613) (lf 1062927584633618446) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3154370575) (lf 3441003) (lf 3154370575) (lf 3154370575)) (node (lf 101716973625493) (lf 1116978477548699676) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150867) (lf 15839158380) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 108864268189756) (lf 2023603) (lf 2023603))) (node (node (lf 12416393365) (lf 1035935127148740636) (lf 12416393365) (lf 12416393365)) (node (lf 35738222026805) (lf 9150548923247225389096) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846119067) (lf 882780300735184904) (lf 16846119067) (lf 16846119067)) (lf 68727732019293)) (node (node (lf 14966579351) (lf 1026927929907249210) (lf 14966579351) (lf 14966579351)) (node (lf 17114325151) (lf 9150485882748046737466) (lf 17114325151) (lf 17114325151)) (node (lf 1099008066820260036) (lf 846753702739410956) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 70926889394241))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772115119) (lf 6641602571436743295004) (lf 15772115119) (lf 15772115119)) (node (lf 1925315) (lf 12013633548) (lf 1925315) (lf 1925315)) (node (lf 9298240007368016167084) (lf 129752305074196) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7748434236364146507923) (lf 3539315) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123072213014) (lf 6346436652957855711262) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295916693) (lf 1112519964743286878) (lf 14295916693) (lf 14295916693)) (node (lf 7852564565) (lf 13288407110) (lf 7852564565) (lf 7852564565))) (node (node (lf 837756402579759250) (lf 1144021518340046878) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661785629) (lf 810742497369554988) (lf 33538661785629) (lf 33538661785629)) (node (lf 1135028616763703500) (lf 1062924286098735112) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 141304224719085)) (node (node (lf 12886196380) (lf 1035937878545055816) (lf 12886196380) (lf 12886196380)) (node (lf 565315) (lf 1116998268757999680) (lf 565315) (lf 565315)) (node (lf 1108012517094375590) (lf 999876090070286348) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1157564758855909568))) (node (node (node (lf 1677795335) (lf 3293511) (lf 1677795335) (lf 1677795335)) (node (lf 15906349229) (lf 6862999529118679597084) (lf 15906349229) (lf 15906349229)) (node (lf 13758931085) (lf 16577101844) (lf 13758931085) (lf 13758931085)) (node (lf 140203907735727) (lf 107762474844186) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136316053) (lf 3539325) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543157) (lf 9150539910550412492830) (lf 4362543157) (lf 4362543157)) (node (lf 14430134471) (lf 7231790284410349322248) (lf 14430134471) (lf 14430134471)) (node (lf 974951) (lf 130857722298476) (lf 974951) (lf 974951))) (node (node (lf 10478164998020038606868) (lf 878307491996762156) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115557138589) (lf 9371846803936382615596) (lf 106115557138589) (lf 106115557138589)) (node (lf 1004422578034032798) (lf 8117234002149041668108) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 2089087)) (node (node (lf 88255274378863047984037892) (lf 1144031966183538774) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 8855464086054305038408) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500738633) (lf 738668411193950222) (lf 66527500738633) (lf 66527500738633)) (lf 3293453)))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 1204359) (lf 1204359)) (node (lf 6912548903) (lf 1144050657881211000) (lf 6912548903) (lf 6912548903)) (node (lf 40136939708425) (lf 9150621006130030886998) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941739) (lf 8191246159524894654478) (lf 1941739) (lf 1941739))) (node (node (lf 122891) (lf 3162463) (lf 122891) (lf 122891)) (node (lf 417827) (lf 954848889352650780) (lf 417827) (lf 417827)) (node (lf 16040714383) (lf 16577511494) (lf 16040714383) (lf 16040714383)) (node (lf 1007667) (lf 129753378816036) (lf 1007667) (lf 1007667))) (node (node (lf 1253401) (lf 1144021517937393688) (lf 1253401) (lf 1253401)) (node (lf 11585104751533025091634) (lf 864783493874843688) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1794139) (lf 120955406614536) (lf 1794139) (lf 1794139)) (lf 8523833403)) (node (node (lf 121508719730829) (lf 963877534721294388) (lf 121508719730829) (lf 121508719730829)) (node (lf 4228243487) (lf 9371846805035894243374) (lf 4228243487) (lf 4228243487)) (node (lf 57731139018789) (lf 103363488743436) (lf 57731139018789) (lf 57731139018789)) (lf 70927023841345))) (node (node (node (lf 4630683653) (lf 3522869) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786378440740) (lf 6346436651858344083484) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 876623) (lf 9298240003512342544486) (lf 876623) (lf 876623)) (node (lf 110016824881924623630434348) (lf 7231817312605183361044) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 113261375774854) (lf 3309933) (lf 113261375774854) (lf 113261375774854)) (node (lf 134702322458773) (lf 8855464061865049227292) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 15973376110) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 129754989428796) (lf 1859795) (lf 1859795))) (node (node (lf 1253513) (lf 1144021518205829148) (lf 1253513) (lf 1253513)) (node (lf 33539064504365) (lf 1134999473396383784) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605853) (lf 8117459179931387346952) (lf 68725718605853) (lf 68725718605853)) (lf 70926889492541)) (node (node (lf 87421577519247) (lf 1144021520219095098) (lf 87421577519247) (lf 87421577519247)) (node (lf 11806492703664705601592) (lf 8412670162993851039802) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9003074083391570215076) (lf 882782499758440460) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 70926084087873))) (node (node (node (lf 4764852231) (lf 3522881) (lf 4764852231) (lf 4764852231)) (node (lf 128655344107682) (lf 7822194192156302082076) (lf 128655344107682) (lf 128655344107682)) (node (lf 6241755205) (lf 1112510063635562508) (lf 6241755205) (lf 6241755205)) (node (lf 9298240007367613317292) (lf 8117414150532183326740) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46732801155093) (lf 3424633) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515671) (lf 9297915704756752678942) (lf 1515671) (lf 1515671)) (node (lf 14832803989) (lf 8117197971152999383048) (lf 14832803989) (lf 14832803989)) (node (lf 16712114405) (lf 122060555403356) (lf 16712114405) (lf 16712114405))) (node (node (lf 981886983952621714) (lf 878307491728326696) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 95507501207548606221221916) (lf 7822257251347178405932) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9298154428528259072156) (lf 5460875833932270125068) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224653501)) (node (node (lf 10699552943005363372067) (lf 116561319559252) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1630403) (lf 954873078608461896) (lf 1630403) (lf 1630403)) (node (lf 66527500755045) (lf 81373390077966) (lf 66527500755045) (lf 66527500755045)) (lf 3260675))) (node (node (node (lf 4899151881) (lf 3244363) (lf 4899151881) (lf 4899151881)) (node (lf 130303739076749) (lf 7379535384781250838556) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 16577151002) (lf 1695823) (lf 1695823)) (node (lf 9372026984762365821102) (lf 10335617050) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7822122132367603810436) (lf 3506559) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543129) (lf 9298185920734395400222) (lf 4362543129) (lf 4362543129)) (node (lf 9076798001593970114710) (lf 666607518621007880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023655) (lf 8117450201319434911804) (lf 2023655) (lf 2023655))) (node (node (lf 14832345243) (lf 1026927928967725100) (lf 14832345243) (lf 14832345243)) (node (lf 139101174472861) (lf 9298113870836938735660) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371950412022486253726) (lf 9445399575458545303564) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 115457138711704186634616894)) (node (node (lf 125906229436579) (lf 136352529055840) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 9150620998433449492552) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 108861181181966) (lf 66528037642281) (lf 66528037642281)) (lf 3244303)))) (node (node (node (node (lf 1597587) (lf 3359011) (lf 1597587) (lf 1597587)) (node (lf 11342766215) (lf 9371846792941266337816) (lf 11342766215) (lf 11342766215)) (node (lf 13490512069) (lf 1135032458745249888) (lf 13490512069) (lf 13490512069)) (node (lf 1925347) (lf 990869990327156750) (lf 1925347) (lf 1925347))) (node (node (lf 81000834017453136196747268) (lf 3375457) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1466531) (lf 9298113862040845713436) (lf 1466531) (lf 1466531)) (node (lf 13826097352) (lf 14898937907) (lf 13826097352) (lf 13826097352)) (node (lf 2023669) (lf 7305793448880598712356) (lf 2023669) (lf 2023669))) (node (node (lf 10330428896601853558792) (lf 878300893853155356) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105016045559963) (lf 8486403086197690269736) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967087323) (lf 130851011411976) (lf 14967087323) (lf 14967087323)) (lf 16980598971)) (node (node (lf 52228882915343) (lf 1080971125033140276) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575599) (lf 8412580087702768582708) (lf 12953575599) (lf 12953575599)) (node (lf 107598678058756990325784612) (lf 122055186694156) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 70927023743073))) (node (node (node (lf 11074084997) (lf 3522871) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 7822176177757792567324) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695949) (lf 9127223304) (lf 1695949) (lf 1695949)) (node (lf 139104127639781) (lf 7231862348601457147924) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 8855473069064303984668) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 17180917879) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 120959433146436) (lf 2007157) (lf 2007157))) (node (node (lf 85231410240267290920763402) (lf 878304192522305566) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 68723570860077) (lf 9150611973642008690728) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057693) (lf 8191345235418162102280) (lf 68725987057693) (lf 68725987057693)) (lf 114852675792889672658419772)) (node (node (lf 8191210140077751713934) (lf 107215269396544) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575613) (lf 9298122885732774887482) (lf 12953575613) (lf 12953575613)) (node (lf 61029942616135) (lf 8191246158425383026700) (lf 61029942616135) (lf 61029942616135)) (lf 141304358969585))) (node (node (node (lf 13355786375) (lf 3227973) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723173) (lf 8486276978811053899804) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241755149) (lf 1153019920293822476) (lf 6241755149) (lf 6241755149)) (node (lf 110621361578709332567834702) (lf 8707745989688981749780) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 83418980840616371454885892) (lf 3539321) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466519) (lf 9150359766565317345310) (lf 1466519) (lf 1466519)) (node (lf 121510330671253) (lf 5460875831733246869512) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549845) (lf 140752253354076) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129237069845) (lf 1026927928699289640) (lf 51129237069845) (lf 51129237069845)) (node (lf 139101174472891) (lf 8412580083304722071596) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690001951) (lf 7231763265011608305676) (lf 53332690001951) (lf 53332690001951)) (lf 139104664395965)) (node (node (lf 1368227) (lf 1117009268907638868) (lf 1368227) (lf 1368227)) (node (lf 55531042054213) (lf 8486466154184659615816) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243913) (lf 8781316789903305113614) (lf 62129454243913) (lf 62129454243913)) (lf 3547567))) (node (node (node (lf 92919001325703) (lf 3162451) (lf 92919001325703) (lf 92919001325703)) (node (lf 1360121175480778766) (lf 8486340029205837201436) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 7449862223) (lf 12013830180) (lf 7449862223) (lf 7449862223)) (node (lf 70926084202605) (lf 8117414153830718210074) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7822230220957885309060) (lf 878296495538143256) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120639513) (lf 7895981175048344272936) (lf 8120639513) (lf 8120639513)) (node (lf 16711868617) (lf 84671522357256) (lf 16711868617) (lf 16711868617)) (node (lf 113643749955258445950943288) (lf 8191246184813662093372) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914386186381) (lf 1135014320024813612) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905906333) (lf 9371909854331165917228) (lf 139100905906333) (lf 139100905906333)) (node (lf 193522637217886) (lf 7231817308207136849932) (lf 193522637217886) (lf 193522637217886)) (lf 141304358887615)) (node (node (lf 125905424130181) (lf 1080989267981631588) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217785703672605851654) (lf 9372026963314640552008) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 129751902421006) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375385))))) (node (node (node (node (node (lf 286739) (lf 3522841) (lf 286739) (lf 286739)) (node (lf 8412526040113757855906) (lf 1117019164512288870) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023044231) (lf 1135023662652194900) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255283307) (lf 8117450176030667472910) (lf 8255283307) (lf 8255283307))) (node (node (lf 756688309476966532) (lf 3424599) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16040452239) (lf 7822320292945868685340) (lf 16040452239) (lf 16040452239)) (node (lf 1958095) (lf 12617932860) (lf 1958095) (lf 1958095)) (node (lf 17248952559) (lf 1062934181703385114) (lf 17248952559) (lf 17248952559))) (node (node (lf 10671562903) (lf 954870333587488792) (lf 10671562903) (lf 10671562903)) (node (lf 12953526441) (lf 8412526037910170271784) (lf 12953526441) (lf 12953526441)) (node (lf 16711852185) (lf 8707556831907562078216) (lf 16711852185) (lf 16711852185)) (node (lf 16712114361) (lf 8781650085962545086532) (lf 16712114361) (lf 16712114361))) (node (node (lf 14832345237) (lf 107214061436974) (lf 14832345237) (lf 14832345237)) (node (lf 4362592315) (lf 8486529189186280128556) (lf 4362592315) (lf 4362592315)) (node (lf 15504007331) (lf 9445426597056309575692) (lf 15504007331) (lf 15504007331)) (lf 9445881521099733975230))) (node (node (node (lf 1409359877) (lf 3440941) (lf 1409359877) (lf 1409359877)) (node (lf 15503581351) (lf 7822131141761518780444) (lf 15503581351) (lf 15503581351)) (node (lf 13490495625) (lf 8855473108646722584676) (lf 13490495625) (lf 13490495625)) (node (lf 68726792478765) (lf 8707863079980758712334) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918828892453707908) (lf 3457381) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93091568025198314593337364) (lf 9371909845535072895004) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 974952) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 8707854084876131860516) (lf 2056439) (lf 2056439))) (node (node (lf 10268893321) (lf 963877533110681628) (lf 10268893321) (lf 10268893321)) (node (lf 16845856923) (lf 8412670153098246389800) (lf 16845856923) (lf 16845856923)) (node (lf 16846151899) (lf 8781496930589865377800) (lf 16846151899) (lf 16846151899)) (lf 16846119099)) (node (node (lf 12819095707) (lf 954870335869190202) (lf 12819095707) (lf 12819095707)) (node (lf 17114325179) (lf 9371981916323250487348) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079461) (lf 7231970430594467725324) (lf 134706081079461) (lf 134706081079461)) (lf 70926889590849))) (node (node (node (lf 11074183301) (lf 3522875) (lf 11074183301) (lf 11074183301)) (node (lf 101166412497032) (lf 9150341751067296202780) (lf 101166412497032) (lf 101166412497032)) (node (lf 1794255) (lf 1112470481216372748) (lf 1794255) (lf 1794255)) (node (lf 139104127590605) (lf 120956211920916) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161191059) (lf 3391859) (lf 14161191059) (lf 14161191059)) (node (lf 516135) (lf 9298275991627431346204) (lf 516135) (lf 516135)) (node (lf 12544308438262509879316) (lf 1112511167039520838) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566565) (lf 140750642741316) (lf 8389566565) (lf 8389566565))) (node (node (lf 102815008792731) (lf 1035935127282958366) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221912093) (lf 783720899605282860) (lf 35738221912093) (lf 35738221912093)) (node (lf 105181121517887267174711324) (lf 8707863076682223829000) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 139105067180253)) (node (node (lf 105563720745112) (lf 1135014321366990912) (lf 105563720745112) (lf 105563720745112)) (node (lf 17248559289) (lf 9372080998813587701818) (lf 17248559289) (lf 17248559289)) (node (lf 131407143297191) (lf 990868890815528972) (lf 131407143297191) (lf 131407143297191)) (lf 141304224686273))) (node (node (node (lf 13356032135) (lf 3211591) (lf 13356032135) (lf 13356032135)) (node (lf 11611185293) (lf 8412499009715336232988) (lf 11611185293) (lf 11611185293)) (node (lf 1679501) (lf 135799216341006) (lf 1679501) (lf 1679501)) (node (lf 140203907735783) (lf 7231862351899992031258) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516339658901) (lf 3416479) (lf 99516339658901) (lf 99516339658901)) (node (lf 2023591) (lf 8486403080700132130846) (lf 2023591) (lf 2023591)) (node (lf 12618104422856248672278) (lf 6051198663690790535176) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040562678857908) (lf 15838576744) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51129237020685) (lf 1144021519011135528) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021037) (lf 8486403088396713525292) (lf 139100906021037) (lf 139100906021037)) (node (lf 105785658228184424664121374) (lf 6936642381429482881036) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445872513899808129212)) (node (node (lf 55528357437477) (lf 1035945575126450262) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681115943859833552900) (lf 1135017065582428232) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642341) (lf 7305649321597894688782) (lf 66528037642341) (lf 66528037642341)) (lf 3195149)))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855876) (lf 1135039060579942512) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489704943750) (lf 9372081013107238862932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 8781532962685419290638) (lf 16040960235) (lf 16040960235))) (node (node (lf 900812294652502150) (lf 3244381) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1466419) (lf 9150485866255372320796) (lf 1466419) (lf 1466419)) (node (lf 13893165199) (lf 16577495108) (lf 13893165199) (lf 13893165199)) (node (lf 958547) (lf 120957285662756) (lf 958547) (lf 958547))) (node (node (lf 10671546503) (lf 1035935126880305176) (lf 10671546503) (lf 10671546503)) (node (lf 16711622825) (lf 8412553059507934543912) (lf 16711622825) (lf 16711622825)) (node (lf 136353804877976) (lf 103363220307976) (lf 136353804877976) (lf 136353804877976)) (lf 8523849851)) (node (node (lf 103914386137229) (lf 878304193998700596) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228341807) (lf 9371972904725949218860) (lf 4228341807) (lf 4228341807)) (node (lf 59930162520133) (lf 738667311682322444) (lf 59930162520133) (lf 59930162520133)) (lf 70927023841401))) (node (node (node (lf 2483134469) (lf 3424565) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 9150296715071022415900) (lf 57727112241161) (lf 57727112241161)) (node (lf 876621) (lf 9372063007504822370404) (lf 876621) (lf 876621)) (node (lf 110016824881924623630630988) (lf 9445804900524521013262) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 81605370723245044522893318) (lf 3178861) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 103915996881045) (lf 1134992876326617116) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698586323) (lf 15838666860) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 120958896275516) (lf 2056419) (lf 2056419))) (node (node (lf 1253525) (lf 1080971123422527516) (lf 1253525) (lf 1253525)) (node (lf 35738222026797) (lf 9298122875837170237480) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956933029675162) (lf 8707745983091911983112) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727731888189)) (node (node (lf 12819095695) (lf 1035935129162006586) (lf 12819095695) (lf 12819095695)) (node (lf 1581121) (lf 9298059835337991585850) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260004) (lf 7305793435686459179020) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 70926621089889))) (node (node (node (lf 1105927) (lf 3375425) (lf 1105927) (lf 1105927)) (node (lf 102266259734690) (lf 6862963500321660567580) (lf 102266259734690) (lf 102266259734690)) (node (lf 1925339) (lf 9396215820) (lf 1925339) (lf 1925339)) (node (lf 8855504637150434525356) (lf 130851816718356) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 1515699) (lf 7822176178857304195102) (lf 1515699) (lf 1515699)) (node (lf 121510330785941) (lf 5460866824533992112136) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852564533) (lf 129755660517446) (lf 7852564533) (lf 7852564533))) (node (node (lf 981871590655615122) (lf 878296496611885096) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723570810925) (lf 8412526040109193527340) (lf 68723570810925) (lf 68723570810925)) (node (lf 995415378645057692) (lf 1071931485487693832) (lf 995415378645057692) (lf 995415378645057692)) (lf 141304224719069)) (node (node (lf 12886196376) (lf 1080973874818842696) (lf 12886196376) (lf 12886196376)) (node (lf 581699) (lf 1135012667535917120) (lf 581699) (lf 581699)) (node (lf 1108016365720617126) (lf 9445732841830971326476) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1157563659344281792))) (node (node (node (lf 2751537159) (lf 3342663) (lf 2751537159) (lf 2751537159)) (node (lf 15906218125) (lf 7084360458003596869660) (lf 15906218125) (lf 15906218125)) (node (lf 15906611405) (lf 1112511163684077588) (lf 15906611405) (lf 15906611405)) (node (lf 131407411994799) (lf 108861986488346) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117110136348821) (lf 3359103) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639449) (lf 9298113863140357341214) (lf 3825639449) (lf 3825639449)) (node (lf 14967038151) (lf 7305577260705321746440) (lf 14967038151) (lf 14967038151)) (node (lf 974935) (lf 140753327095916) (lf 974935) (lf 974935))) (node (node (lf 10537361557) (lf 954870334929666092) (lf 10537361557) (lf 10537361557)) (node (lf 139101174472885) (lf 954857685445673004) (lf 139101174472885) (lf 139101174472885)) (node (lf 1144036915530088606) (lf 8191020978444014092300) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70927023726687)) (node (node (lf 88255274414894044026257412) (lf 125357412614240) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 9150611991234194735176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738601) (lf 8707601871202370748430) (lf 66527500738601) (lf 66527500738601)) (lf 3326221)))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 1335431) (lf 1335431)) (node (lf 6912598055) (lf 1144052856904466556) (lf 6912598055) (lf 6912598055)) (node (lf 57729259986953) (lf 9298276023513268551766) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943843) (lf 8707754993589701623822) (lf 16040943843) (lf 16040943843))) (node (node (lf 221195) (lf 3277151) (lf 221195) (lf 221195)) (node (lf 417811) (lf 8412670146501176623132) (lf 417811) (lf 417811)) (node (lf 16174932169) (lf 14764703795) (lf 16174932169) (lf 16174932169)) (node (lf 811091) (lf 130852890460196) (lf 811091) (lf 811091))) (node (node (lf 10330428896601853558792) (lf 878288799225069596) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550665754) (lf 8412580081105698816040) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376104027) (lf 122054918258696) (lf 6376104027) (lf 6376104027)) (lf 17114833147)) (node (node (lf 8117414155484147122316) (lf 107214464090164) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341871) (lf 7084387492795500675124) (lf 8523341871) (lf 8523341871)) (node (lf 64328745918533) (lf 107761535320076) (lf 64328745918533) (lf 64328745918533)) (lf 70927023808625))) (node (node (node (lf 4630814725) (lf 3359031) (lf 4630814725) (lf 4630814725)) (node (lf 89464347826474012186542088) (lf 6420223628153316507676) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 745539) (lf 9372026979807314968678) (lf 745539) (lf 745539)) (node (lf 110016824868412175078228012) (lf 8117261028144852451348) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 113261375897743) (lf 3342701) (lf 113261375897743) (lf 113261375897743)) (node (lf 6936804533563976614036) (lf 9150611967044938924060) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8043744303020015894674) (lf 16577839214) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859763) (lf 130854501072956) (lf 1859763) (lf 1859763))) (node (node (lf 1515673) (lf 878296495940796446) (lf 1515673) (lf 1515673)) (node (lf 33539064504349) (lf 1144006672785342504) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057749) (lf 8191246156226359771144) (lf 68725987057749) (lf 68725987057749)) (lf 70926889361469)) (node (node (lf 122606218076303) (lf 900827140743299136) (lf 122606218076303) (lf 122606218076303)) (node (lf 1441222253865320508) (lf 8486457139288823463994) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1099008066820014244) (lf 8781532961585907662860) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 141304359002361))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 128655344124066) (lf 7895981168451274506268) (lf 128655344124066) (lf 128655344124066)) (node (lf 7315497029) (lf 1112511163147206668) (lf 7315497029) (lf 7315497029)) (node (lf 1957999) (lf 8117450179329202356244) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (node (lf 2023609) (lf 7379472335485979164702) (lf 2023609) (lf 2023609)) (node (lf 16443416773) (lf 8190984947447971807240) (lf 16443416773) (lf 16443416773)) (node (lf 16712114389) (lf 14764802140) (lf 16712114389) (lf 16712114389))) (node (node (lf 1286173) (lf 900827139132686376) (lf 1286173) (lf 1286173)) (node (lf 106115557187765) (lf 837764095133827116) (lf 106115557187765) (lf 106115557187765)) (node (lf 1135028616360984732) (lf 5682236762817187397644) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 141304224522429)) (node (node (lf 11208532131) (lf 1026937276360065108) (lf 11208532131) (lf 11208532131)) (node (lf 1728707) (lf 8412670170690432434248) (lf 1728707) (lf 1728707)) (node (lf 57731273498697) (lf 7231790287708884205582) (lf 57731273498697) (lf 57731273498697)) (lf 3318163))) (node (node (node (lf 4899282953) (lf 3260747) (lf 4899282953) (lf 4899282953)) (node (lf 130304812884109) (lf 7822257242551085383708) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989319) (lf 846775146571595802) (lf 6375989319) (lf 6375989319)) (node (lf 9372022478413690945710) (lf 129752707727386) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7822230220957885309074) (lf 107213658325003) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120705081) (lf 9298194927933650157598) (lf 8120705081) (lf 8120705081)) (node (lf 14430150857) (lf 8707529810309797806088) (lf 14430150857) (lf 14430150857)) (node (lf 2023639) (lf 882808888037507132) (lf 2023639) (lf 2023639))) (node (node (lf 86322065875085) (lf 1035935128222482476) (lf 86322065875085) (lf 86322065875085)) (node (lf 103915996946589) (lf 963864884700430380) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329693) (lf 6051225687487578062860) (lf 70925010329693) (lf 70925010329693)) (lf 115457138711701987074490430)) (node (node (lf 99517413531813) (lf 138551552344160) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687899719) (lf 9298194951023394340936) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129453998121) (lf 120955809267726) (lf 62129453998121) (lf 62129453998121)) (lf 3227925)))) (node (node (node (node (lf 1597603) (lf 3457315) (lf 1597603) (lf 1597603)) (node (lf 15503532199) (lf 1143997876692320280) (lf 15503532199) (lf 15503532199)) (node (lf 1646791) (lf 1144040757645852768) (lf 1646791) (lf 1646791)) (node (lf 2056427) (lf 8707854072781503954958) (lf 2056427) (lf 2056427))) (node (node (lf 94568470126724) (lf 3440993) (lf 94568470126724) (lf 94568470126724)) (node (lf 1466515) (lf 9371900838335818137628) (lf 1466515) (lf 1466515)) (node (lf 131955221430472) (lf 14899634270) (lf 131955221430472) (lf 131955221430472)) (node (lf 2056437) (lf 8117450188125295378468) (lf 2056437) (lf 2056437))) (node (node (lf 1261038683667218440) (lf 878304192388087836) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12685107355) (lf 8855337967672552390696) (lf 12685107355) (lf 12685107355)) (node (lf 14832853203) (lf 140746616209416) (lf 14832853203) (lf 14832853203)) (lf 17114816747)) (node (node (lf 10551816850382935736334) (lf 1116999922052169780) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575583) (lf 9371846808334429126708) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681093) (lf 9396092940) (lf 130307497681093) (lf 130307497681093)) (lf 70927023743041))) (node (node (node (lf 13221568645) (lf 3359035) (lf 13221568645) (lf 13221568645)) (node (lf 828755251310133384) (lf 756690505747988508) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679555) (lf 12013600776) (lf 1679555) (lf 1679555)) (node (lf 139104127639725) (lf 8707601874500905631764) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1812111379) (lf 3309935) (lf 1812111379) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 9150620974244193681436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327672045637) (lf 17181892736) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389599349) (lf 122058944790596) (lf 8389599349) (lf 8389599349))) (node (node (lf 85232590831888008332066826) (lf 878307491057238046) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570860061) (lf 9298185926231953539112) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 990866691792273416) (lf 68725718556701) (lf 68725718556701)) (lf 114852675792889672658288700)) (node (node (lf 10671595673) (lf 1026927930309902400) (lf 10671595673) (lf 10671595673)) (node (lf 141300197744829) (lf 1135009369001033786) (lf 141300197744829) (lf 141300197744829)) (node (lf 57731273252903) (lf 891789699013197836) (lf 57731273252903) (lf 57731273252903)) (lf 141304358969537))) (node (node (node (lf 10134610055) (lf 3260741) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 8855211860285916020764) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315496973) (lf 1153057303689166860) (lf 7315496973) (lf 7315496973)) (node (lf 110620845065368920025317422) (lf 990873288862040084) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83418980840616371656237060) (lf 3187075) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564839) (lf 9297933719155262193694) (lf 1564839) (lf 1564839)) (node (lf 134705007206549) (lf 6051171642093026263048) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549813) (lf 14899019870) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537051025421) (lf 1035935127954047016) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399665325) (lf 7822320301741961707564) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701855) (lf 8707502790911056789516) (lf 69825498701855) (lf 69825498701855)) (lf 139104127525053)) (node (node (lf 1859747) (lf 1135023667417153620) (lf 1859747) (lf 1859747)) (node (lf 97926681115943860034904130) (lf 9298122893429356281928) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 62129454243881) (lf 84671925010446) (lf 62129454243881) (lf 62129454243881)) (lf 3383707))) (node (node (node (lf 110511187370119) (lf 3391829) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745419407) (lf 8855274910680699322396) (lf 11745419407) (lf 11745419407)) (node (lf 6375989263) (lf 16577232932) (lf 6375989263) (lf 6375989263)) (node (lf 70926084202601) (lf 882790196339834906) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 2080579607) (lf 878297595049787416) (lf 2080579607) (lf 2080579607)) (node (lf 12953526453) (lf 774711501327269928) (lf 12953526453) (lf 12953526453)) (node (lf 14430052505) (lf 7231817306008113594376) (lf 14430052505) (lf 14430052505)) (node (lf 13872528070710259515448) (lf 891820485338775620) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121506572230797) (lf 1144021519279570988) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401697964) (lf 1026915279752134700) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 193522637217884) (lf 7305604284502109274124) (lf 193522637217884) (lf 193522637217884)) (lf 141304358756543)) (node (node (lf 125906229502117) (lf 1117018065000661092) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 9298276015816687157320) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751488355205353373736) (lf 130851414065166) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408153))))))
set_option maxRecDepth 524288 in
private def p31135 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0c1744575836202dc231851d20de12842b8857521320eac847432985360e94194509d8d5e18642e68676a137119c2505099816e19b42b8509785360ca284ac2872127186c128509189aa1532847c7b91f09423630f86baa11704d40e7508984ce421e0ec8254a10b07340e483090791420e30d901ea103186c33a507f802e082283ec15520f70054059481b9146206a83cd06b0d7541de1438f24a0df118c28e906f0a9941d6208849c8fef233c3fb507391aa227a404c80911be2162443c8d7110d41c627b856ca0df14740d8856d09ee417a836c1d9041541ae1ec861d08a141a630f861d0d75419e28e8552a0cb186430b86baa0c7082c15682e8a05706a481550618856128a82fc4630939417600e8450a0b714a40a8505983be095a82bc04304ce029a82ac3d90d75414e30d8450a0a3099c7bd504f88ce0282821c17120860282826c42b0115412e2bb8544a093005c816504780ae3c92822d019039d410e220814ea083118c250503f84ce3d8a425c8bd10951fbe42687eea07b13442a7503b89aa153a81cd029206f00340595035850e40ce30d8f7aa0631b743b1502f80ae02ca816c61b04ad40ae294814ea05311c40c580a08aeb1bdc3798574a04f1bdc379856aa04b0b6c35b85ca9f3b1bcc3848f9c915722ac1f1502389a61c1c287480f917a203a810c1d904f1407e0ec82568e8b1d143a886baa03b1c24288501b84ca076410448938ae6224a80cc3c1078e0ba280bc29f053a008280acf290c69404e237861508a140460d581af05d122d622f802d013a3ca43194573913222d22b7c573088e15ba335c449089e15b2332c66b0cca11427cbc6f3074e3e5a3c3c6f30f0d403e1b3871d0ec540361878244a0170a6407383030575402634384a0a00f04bc0e8500585aa0b440de487b90f610ea801cdf7200302ec68a4fff8176346a7fec2af04853ef634484a091df3ef44774ffb9f320a9a7fcc5831ecd3fde288850d0f7a3fd636b870a862f0a4c09d83169fe70a4c18b4ff191e223ba385c6f1061e1c2a7f7c51b033a04fa7f6c7f310b7238442d4feb827e3fa679787e49fcf02ec68f4fe58fde21344314fe382620222417c8d7105d3f8606a82a6907f23c441f4fdf82c238d27eec21f0b993f6e09780f49fb30df43274fd781a2231646282a69fab1bc43854f918de23e427e9c42b09393f4621582449f9f132435d4fcd825e03ca7e5c13501113f26378830f1f213f1e1d586729f5b1b6c7d64fc5860e0e841e44fc381da153a441cfbd11050ec61c483b0906b05a46c047dd8fba20d2153c291054d3f0637987170f0521fe473887e9f7f0a641b782ff0dbe0aea7dec8f111a13ec617d86e91f61209646188249f7719143b34fb990a6235646b88d49f6f1b6c3b24fb5823e1f6c46d42bf85320afa7d9c7170ec53ec611c87011f5f209446188d89f5b19043b14fab905a234a72ac6db0c8216b435787609c6738cc0b08e549f531b7c3b248558fba21527d3c5830b59200646b88009f4b033c08d4fa380e6047a7d0c6f10db20c1438548c59f3e046a3efc7df118a1a6a7cfc82d0ffd3e7616982d10f0a1abc2e54ce781aa07a46734f9b8b0617327ccc851105b239c4164f978e461e1a41bc7df106e0b32411c85311ae208a454c8f111513cd61668f350ff93e5611386690b9d3e4e40088d710a53e46369870a9183230c4604f8f8d660ba2401c2f90472047c41288c31005201637182bc8fb71f6c4024f8d85361bcc39186ba9f071bb42c08f8285730a6415c42bd85320af27c5cec30e663af27c4c13101190c5614983149f0f23c44414f858e2e1e127c1c3f70b853e0630a8f7a9eff04bc7bec18703a13dee0ec82509eef3ddc06c4f7983ae08aa7bbc85f0ff322f43fc476b8a46053a15bc299056d1d9e3b5869f0ecd3dd636d87691ee71abc2d74f718dba1da27b7c38907720b3479a884e8b6f1bd411185870b9516c62d886a10b6d3db6062814e9ed7062c7b4c04501413d9e37085ac9ecb0c341224f6380863c9a0c1c183008202827b0c4ef08153d7e7a58591115721842fe87d78fae22aa13ac27508e6010c0514f5d91622176467885c9eb70c1c1228f5985be0f22274c6ef09d13d5e23880410322028278bc0451e2d20a6166882911ae20ea206c3d508193d56022846d01453d4e183830d039d0416186829f020a3c6a123c21f0b9d090e12182d3048d3d4611385830b953d3e05980b50116022408883a9061a3c6a7a6c467090612727a5c3cd08ae164401583e29e93115c2c886329e8f1fac7a2c8bd11213d0e1e684570b3200dc1f141ef806e0f341f181ef1e832184410c89910413cfe29484509e7b121c3394f3b80223ce61378f26918f139c34d888511ce231a432c8df10c93cde166882b1e6b23c441b4f2b803e00447954f3388ca1a14798c487093d1fc646f87f0824f049c1744f2f91be2022796c80b11c21fca795c46107dd3ca645a88990fd93c9e23380a29e4b122405a44a58886112424e44a3894610f42524f23858a0b241da4f218a6e1b2439f48a19146228278fc38705260cbc18a4f1d894e139a78dc6f5043e0ba278cc3a70e460ca278bc46d07dd3c561c583b89e27089c2e84f119e2230cc2f58b429e23174c2ec8b449e1f087c2e54c158dda1bbc60a45c18b02170237dc6e90df5286617682f51431) (ReplayFast.packedGroup 6 0xfca7f6c4791fd945ae8a58450a2d3005c10550c387aa430a7c4c03b1f1123960bd88e4a2cf019c174516589d612da8b1c1df0b11458612882550436457e1d1828ca2bb15dc2a0515b84de0292861c60f218545663fb880ca2af0674464515583e600828a9c71d065145460d88493205d453e26a80f6a29b3f941f1514b8c26452630886baa28f1944228872b0a2a151a8a2c6e3057d450e05f8159114545060ef85b2a27f081410485a7057544f62dc8672a277429435d861308a144e62f68a46a26f0a1c12b51358b160f8a87dc47921f544ce3f1807aa26313b425b50b988d642e2897c50703a144b600d8208a17316a477d40fda1720aea07bc0fd001e03da895c5210a46425a894c13703a1449623785a70b424492893c52b0d753c663ac8747214a3c6435d50d5834a4352892d0a50aa6153c3a38fcea2470564878512188e600e413780a2a237115488d484d891e02d2306c84d0c19447e2148088a23b16541f1511b89820f8288cc7170f15445e1d387230f1521ce2c185ca8b37166c43e8872a22b02cc02f82e8a227077c12a5111901e10ea887c3cd00a610543ec886307c1443638e8652a21702f40a15109892615c2883c51b10f6204c09f51058996135c35d51038a32050a093c133024d44061fd90ff07c143ee2ca841321f543fe4328858a1fb165420c83e2a1f70f8c2de885910ca0ff287cc3a3212d43b687690f4a1ef1dec2b550f5817e057409f50f38e4e0ca2085c10b021e0082878c0bf027d43be0c584710149188e260803508b62034797885d111a427431185468c4b130401a845b0c4e18942a38891213943b6404909ca1d7005404450e990b2439e28c881e9e7f124479f50e58dc216ba871c42907d9438602e8020a1bf13bc20450dd8622095286dc25104a6074c18887d3101a050a86cc41507c1435e0218267013d3da62368f68a1ab05bc7b650d390822142868c51710f5433e0eb8020828314640a050c582ce00b404e50c182de23922d5c5a30b561aea84ec4c107cd420602390c4a0e3226432f50218a323fbe05f81429fdb16f41fe4feb8cbe3d8644c886c9ebf11a402484dd07e53d3e7f680ae9e3b146c46448f1824604b417448e7892a02da472c0c501e9238630d902d2042094a46fc48f00c602ca46bc05d07aa43020eac1d510e5233e249907091570f3445548cd80ae3d3a465c6a7213922d604988b4919300b47f548c388323d7a456c4872011229e24890089147025c7f7489589163d822e0c6ed0b81170e37685c287c30f341f043e5879a0f921f3c3cd07cd0f7e1e683de87c70f341f1431985260c62189c2930625139e37784e690eb1bbc78e46ff8dd21bfa381c6e90e051bf637486fc8e031ba438047758dd61dd23bbc6eb0eed1dc637587708ee71bac3b943ff879e0ffa0a2c097028904f604b813c8287025c0a14141812e05021fcc3cf07f10ff61e783fc827f025c09f42a585220a92154c291055102be04a80ae87f70f3c1fd409d8126027242bc4952101211e42b8846900f215c403484d91ae21d2166c8d705991f6642687d890272134409483b91c220ea444c8a311112056451881483ab230c0ea487d9186229a43cc8e711c9210647388408fab23c43ea47d3919e1f4a434c8cf10d112ae46f84aa903f237c40f47d191be1f4243bc8df11291a6e466869a90eb232434d487391961a6a306c8ad0c1912ae43e84aa887721dc21d487190ea10ea41dc873087520e643c843a903f21c421d42cd90760b3240ec8390599075640f81d48fab20740ea400b8faa002a3ecc7d900151f4e3e9800a8fa31f4400550b1879a10642c8802b08ae42c2866c03f07dd3f7637a8fdc9f0b1bcc7c24f958dea3e527cdc6f51f353f163e08fc49ea31bd47a842478dea091a7a5c4191e95103e1ea840e88130f5420447838de61e0a50cc2f714311e2e379878a8f0b1bcc3c244b787ae12da1f6c3d307d91e263798788819b0a7c06642bb85320aea2e6c6f50b993c4e37a8f128ba31bd42e845c98dea1722787c6f51e1d172e37a85ca8b9f1bd42e7440b87aa102a2c4c3d90b110fae1e983ea87e70f4c1f943f187a60fc21f7c3d307dd13d637b84f48513125414450258d5a4092865c489205d3e063e18fc89e2f09a47c04c158dd2305245ec3d31e2d22ee25c854e8cc319842b388bb112f22f444b4feb8126056405f8feb0139432602e812b0076431e2118088a18b0ba409682ad01e5430e2468450a14b148485250c1807a0764010503d88d240f245fc43d088e153a44cc899117d42fe23483d309a20fca85ec76f0cc142ee01f846907a6134421483eca173011c10450b7822a06640e450b580b2016c17450b38b7a17ea858c3e3215f3d743194f6b807202823f1c84d0fc502462348f6a811f023c0068090a15b0f4c23484d100960fb2107c73b0a89081e1078011040d0a260308289016942ae36d8768a1530bfc18480f2a14f12bc29750a58a3e1aea41ec2cd10ae20f2405c8e1101542061439080a0b3187482c50a387a611841f647e791c21f9a78cc3d708a13bee1e9804b07dd3bd677a87331df510ce14d8f18886326f44e48799138910b601a8433086210b4260854707c2224644888bd10bd3a1628e854e9b073a146e281631b053a160af816b1d0942863908786a13f118484cc4250939423e01c9028a0df)) (q (ReplayFast.packedGroup 6 0x4af61358f26a577116401883e0a47b138c91e449b88c6126a95cc1d9063e095295bc46f089e18ec2aa529d89064a7295ac05307f94ace0ec824ea5630f844488540a55f02cc0e7805f00c24062956c8610ae618ba955c6a109c14aa679b8fe0a54f118420d83eca437119c90d52a38d6a1a84951846109c14a9623a849ca5471ad4350858307de1382950c44109394a7e232868909354a7620f849ca53706c446f529990ba0f7a8d6c46f23594a5e28e9012a3bf0bbc8ef4121820621d208cc121058a046294ac2f10dfd3dae2338f6aa2cf01948b3529388da0fb28dfc17f237d4a46241848509e94a3e28e848b0ad54a1620f9284a51b11e41fd528b846a4a267d78700a50f0764106506da0da09e2942c4ef0a154a0e2f68700898f129c2635281a30e0aa293fc5ef1f6149f6031848f0815417682e8152a2d300348b4527b890a127293ccfab055149de00d820a9fd311ec9164e2d817e228a706c489016537be24490409bdb1d7c3ae85ac97eb064c07b4b978d861bfa5a5c3ad0f112d265a48de51bda16446f74b49969216542cc8e2c969338342c98e0a94a3075c225803d00b600821f9c5ab00960fca1a6c347069a0cec5cb4a4d96920cdc526832d14a10cde5a48331066e2d2a590cbf51642176c58e4b51817e00b40a18fe901392d265278b4906862d4293acc6b054631f2939d2531b4149c62198674a4af390c0ad8e6c8c7303b492b46318c6210bc31c526f85020a14174526d831a49ae3ab8550a4d316b413485b2a4cf3f9404e52659b2a0a8c6c4526387c63d067a081f0a4c31bdc378850ea4bf014402a8cd2a4bb0434010525b853a077c85252598dea1bcc33b52578dca0af2922d2451b294956130825f1d11494e75a825b1d29363e6c785991ba11a561d483a520590e5e7f886eb072e1dcc34a8836a4a3134c852469b8fba1a6a1f4cff11139080610083e90b61493e1098f6e97df015423d80ae97db2fbc5f651918d8a464255ec5e31579493641f88e297eb17d42ef8bf48be717742f985f71685492e227844724931bd43798670a48f01540288d12a48b09746c45243808e03ca920c0c301e541c602380f701ea0a648384bef97de49042fb85e9167949065f78b450be230aa5f7c5f30bf217b459d4beda4822fbc5f685ef17f52fbe2f585f517dd490658f8b210bce2c6a91fc4870d0e126a91ec1990ad948ee01c8088a473216c88d523780aa0ff22a8c5510882155a087c10f020e022291ac0890116086c0935233891212722b3c76f0acd48c600780a0a02b117c80a809ca45f05d43b5522d80aa0fea915c465093948a629481a90ad9456e238818b22b5489e81080dd0672151a912c73b0a8d488e212804507d943d628c90f4a443185412a521f80ae00e423390cb014206fc909521d9122151a90dc421093948661e281d0a42f119c0c15215807604ac02b921388560222908c42b011d483e1f088910a8548363b78ab0a4171224904c1a50165481e13580a4a40b069486542ab855603ca901c44308820c7c0a9920180360952125c05307f5029e00680150a4605fc22881530496029a878c51b21e108e61798238a3ff0c7c0a9411d85523e7c08e51fd842a176411b51fb9f42081232ac6c10df5193632684430ca947e633482270b95229608f857d100e22928fbc10105de046c3fe87ff1f0e20b4273868f054d47d6010901704420ba211cc2391047208c1dc471b81fe047a38cc7190e3611423b9c3970ee547ce2ea85c085170a2c0d780b6a3e30f4c2348450a3df11c40c5854ea3db1b1438051eb8736425a426c063109947a6081855d09d13f8636482f5068a3f828f3c7b9075619b47c251e5871a0ed28f1c6650f09478623090cca0170dec80551df81aa046a8eec1470651476e8ed8b21163a175458d51dba3b617bc2f18beaa3b72fd42ec8bee87170e2c8ecc7a705ee1bfc7dc83b4a3af119424d504b8a2e412a8eac51d092211428e9d0a50e8e153285fc04b217d46c61e791b0a3a31f6443751cf8bfa1f5c43651cd8e3a09528e5c3ad0f15472640f85470c021cac32851c7808640a28e2c54f0aae1454395881f115e18d28e1c66b0ad60eb43c25187904a20c27b6d1871ed91a6634c84e6a38305d48dfc5230a9d46f60208191014d46ee2918152a37304dc09482e8a1ef124487b51b79e8a15028dac16f03523db28a4c6550c9e1c648a451b3892606c405951b19fda180c8cd51af8ef615ba8d6c7530a9942fe2d490bea357146441d5107817e441a884c1b122113cfe30d8f3ea32f1b8c8cb51378c3644da838c0c305d120e68388838a35309ec33951a78e3a425a8d2cf4103d9468e87f83e2837306e405951a18a4e187c228519f8a4e14948c1519d806e16641f3519b90d221c28ccc4f3081505de02081770141465e0ff82b8919b123c02e88cca32b01741ea84231129464e01c817f0141464617886fca31f066409f518d88ae0f828c5c5530a9e1b7438c86baa3131f6443183e2874f1c8c1d38784a30f0e940a9511b806a446a8c2c0670b9610228c1c59f0b4a1aea8c0cf45087545fe434880ca2fb1fbc04e517b8db616ba8bcc47d103d233620588cd081945de18182baa29b453404e5175828e095a8b9c4cf229545c60ec8269041141be13f906e83eb07d4010516f80be0184174516d80961104296852b0b56) (ReplayFast.packedGroup 6 0xdc87d46238872188a312c4390c4943f623d922c9f570bc47d54b218d824a0a2f9c5f316411f5601490fc89570a543ea43d187a212aa84ec03521394d962309364a65b0bc4996523788f648da98ac3932629170e2ec85c2a5831b14960532b890a4a7a95cc26525714c2623380a4a33b115c8ce51ed85e247b2145c495051545962929164a18b1174862502182ba4082857c457215e0f8a8dec47123794a4e1b7932a9df7185477d5163808a4a4a805c61d22c518e6181863891771b7c80545578daa1c2a055c0ab08ca02ec45d8031079a025414b8295187a325c3af9393031a01542ab85530fa212e42238859093a104495d4c9d8c2a194a645c46f261122ee9c080bb187a4e4c9c0846f193a00c41ed83cd012a0a5c14a80550fa221646388c8b0a4605d445d92ba81fb03f41035393a71232429c5c25b18f54e060558c96a60b121c82052d388263fb2915c4110945327664e815f190932760558c9700620f3404a8297052a327440687d300aa4b4c6484c9d827202ac14b8293114604f40a181990a2a327464b848524554b4e05d9389187948ae30a846f05260a4494b85710866247c77d898f030e0afc3ac9304a427148c2a951898a4605d42a95103873a0a323fdc27b1e2d02ae055885f0ff24e1463483cd0062025414b8295015621643e88051187a02ac42c83cd0062025414b82950fa2013c90940aba726440c055939719464e2c7f184b900ba4aec2098c90815702ac0b38c68815731a49c99189196612040188459012a446c84e9381001610443fd87f900aa02ac44c87eb218a324424192d30b724e549158caa8acb145c2b253958c0618ac32f5103a72a31c40188161220620343fb938118d14e569c98095272a4e5e2159392a72b00c41e68297052a3f8c02787d3101a4e446385201863e48040a651d1882647429c9c0bb18794e162609384a41b15dc9065189817630f421580951e66328c9c99397231201749ca51899e6632448c48caaa72f013c9cacfe318d14e4e018845902ce4e043fc885f213a1644655539182c2440a9c7c16f034e4d3c1cd81caa71b1b8c2d6489587aa22529c5c03b02564302881c2970526440a645cca30826322a7e3cfc70ce1462622f83cf052e0a540188591082646229c4c4830842417a9c3c5831e1d4e1614b8291005a059c06e538391e20aaa7c4c4231f114b1602392c480170a5c14a83cd27021fe40055381852e0a4426080dca3c3109c8f052d389064b4a9bfc46324654df628e854c863b05cc18e81a702994dee0d4852902e6053a9bcc4632539049e093808c9f97015c7e548ab8b7a22aa9bbc48308154dd646a8842a6e701649b8d2910a214dbe0a7844701654bae20892eaa6db11f441c536b88de153a9b4c0e100414d9e228905587ae41527a6c41f1e994d96241841b093d4d8e2448461093947468e88feca6c30f3c28b8477103d4d7e20b91b0a36b14a48da503d8a4605d481e535d8c2a09428dfc483093d43ce23891be82930524879535ba34a0f8a916c41524594d66277850ca6af12142505355884a127a8bcc51722f14d4e20b8feca6a3180c33d8632a46b015c8659235208d3eae9968fab232140de8278489206d4d3e062814ca19f0f5403390ce9a47059c0b28d22a69b16cc23585aea69713c42b643838f123e5c1d08382a6931c4c39f473d8d8e1cf29a3c55d0241131e06b8539098d45de37280ed22ed4d1636085ef26870bec37e473d8c5a1c4c19e873ca6830bf45cb533f85f617d4381533d80e6046299dc4d505754c461c99310a673235437f53378d7e1bfa99ac11103794cce28380f2a663040408d4e319c6205846b2532f8d960a9a996c6c505494cae17f93298dbe0ae2060c0c10fa14c5e0c69316a64f1ecc94ac6c525294c963898ff2a6470eac3c453218e1e1dd298fc7db0e354c761c691d89f273e4c08c531b8dfe1cfc98cc87911a5476635f91d8a62f1d5c2a953158e2a1dd2989c3010dc607ec15e53118e2a157c3ba482385e6208c11a530f860a0aea986c3050db20ae2425c84b0fd54c2e3aa8650a6131d7c328530788be0272982c6e50a99410e0d281712086028400a843d01654c0e20f84a2a46b0ea491a530189aa14327f1c03b1fc54bfe113828ca5fb1dfc0d98570a42700ec0959212a5f712147e94f2d833a228c7968beea5f31d7435d52f78a3a12142b852f5834a05cc979c31f0299480e031802082fb05f490180a4a59f4b3c81652f1808609c405152ef889a19da885c31122154bb6021826701454bae244846709394ba6233927aa5cf1f1c0e852e586060ada86fc48b21bd4a3e277928ea5c701547f652e18886095296fc44d00414b7612d809ca5b704c40474bc98f422f2283fc00d20fd16de00b85b708194b6623c92b49fd711e47f592b4a42304d490852d78b92173c357905920d60b7c2949096a5ab120c21092d380ba1032968c5830b914b3e7cb8676a59b04540e752cb80723c9a8c9c4712325068e06481a3029d4b2618082b6a58f062404f52c5855e0812961c5a70b421aea330c0b3016a066413d8660a5830bc4154505d8e76180c80a483d85260e4441e45c3842a16042e143238a5a0c8c82e52bf88ca1d7c0c686530aa6169c2d090a49df709a4843460b88c23bea2cdc6030c16166a13bc47304ee029290dc4832435438e01c846d21c5))) (q (q (ReplayFast.packedGroup 6 0x120428d819d0acd513e3af864ca5b710ac96d449b8906126a831c047258a005c02f90628937107c24d544d81f24dbe14c936ea26b217489a544b85360a7412b54498c06164433d90ae90470e34411508182de4202a23c41f08194a2e17d928aa78716649e14fe588b243147f2909ca88b06a42455443983a30b43d98bd2a88311fc40f543f9f42082a06fc85f0ff2037a9c5d38b0fd950f600b8011011150ee21d8f450a8d4446049851b2222450a874d0e9223550e63959434a86f061ca07543588c6154aa19c6030cf618baa18c7350c6150be2cc85911d2550b60c29006a857110424f53c5825e061c26a93c5281d42060629080a85319f43019428a72316649c88f42a8531cd40b29014a84f059404e54258de21bcc3e65423835205cc18f905aa843459c44a541f8c0619ec85845358126218442c88630ae6207c3f786370a6a0272893d12702a950760d493ee9efb04ac7be505d82d64172245c4ef091615b2a0dc445087e1282a0cc54d1f9f134c7e7513d850e44f2a0bc5230302154a91ac03b246905e61578178a123118c848508d84ae4164846537d88c64df2a0ac01720ed499e0b09266a827166c9f8526b832649aa7a4c6030cf63d22455c59111554d6e22c80310b224d6a455c459006219ec20988aa9a0705d468152258982145c912541182e6072aa07c4d50aa1075614a81d4a81b04bc0c3855103964a4c07b540b88ee04f2a04c3d903b60082a03c31f04f1501634d82a4a807089c2e754018db616d29ffc77527fb0fa42bd53fb8262135428953f99c8a056473753f7a06a342a9fac18d0aa1166e304859aa7e706949f7536f85fe0ba2263c519098d4db604b851b26d909c602182709f9700f47e55043a6de410a9f8c47d02794f9630193e4a7df4ae418f8173089e054241cc6031071224e4498630a7db40640e653eb878a14140e8536f801a003c0d2817126dd071e059801501e60bfc0e353e98a3213040ae8542a7cf0ab407b52c79dae3b242de8eda84e309c496353e5827a21629f1c6f70de615ba9f0c287273d4f7e0978185055e03da9eed01903954f6e12b825104f24f661ac836503a14f5e3dd8f84a7ab06ac83753d3a2ee0aec36f8550a7a306149e7c3c303a14f3610d8240a7970e741e453c9a72a4f1e3788510a78b4ca407b53c388ae0f8c9e0cf5d0c6d4efe3019178a77b180c23c881ea777180c23c883a918f12fc25d88c6a7730e843c45165899a45925fac4d517e9063e020818f04d6027a9dbd00b0d7545960639164a76b076c2c450f789d643da9d9c74f0a994ec607d801b04194ebe24a86f30dea4eb6143861b0ced4eae1bb820aa72321849c5c5730c61441e04b9106a70b0e1c19691d8a5eb0d147d540c981920082962c299053a082a95bc5050a990ade0fb830106ee0ada88ec0372239049614c829d0d4a1adc2d6820a818700ec09280c301e94a1e11e823b05d1041e08382e8a3a307648e8525190ca3fb2927c021018641ba8e8c265258944ee0c9854ea25b099481a50ed8ad21f2a83ec265250d2fd61578bf4a0f7124c0db907c90931fdc4244fdb8ae618da0bec26b02f905e606281792485340e2918150827b025c09e4cb3850e213264bcc910a9e1d748524c918aa649442a84c8580ae00f480b41f5840607d263dc00f225931c614c829d041931a67a3809c8373017c0dc464d88de193495b865298c302747f283e0987b146428b8d029013446c40490f49873446c7f290c4881f1bd4207484b88de44ea125c479049504f628d881e8157014c969406d853e0a6c0a9400b801602ac630400b909604f403682591096325c22c8031012632140b5800b013a31c492787e4909709b4036c0ab00da31823e9c09d10960d523b5c489028710ac82f406d80da050c09ec297052a00c41e68093190a1224820905f0d0a328c659828f18e2057c2158c3d027a237c0598c91009e474209ec489051e31c414b8293052a066409e880d0fa6014c9bc8c90851f05d40d2907b0ed507be0ec93a280db050c14b828f052a0a4422c8031079a024c6428c39192e05ac2448465001631c49c8880d101e1fdc3e987eb0c2a4e14027809d18d23c94059938b035e06ac77d81d904fe41bc02388f102920ab42288205120208f40368c3c8017122414b8295034a481446f80b3187a324400a800d009e43b400584b918d205bc7ed4143a5ea06343af846f052e0a3c1498295052211640188c390912417c20885530aa2113c28a85230972194c95f8c7107c2162c63d885903de3cbc04d8142a42706343af846f24254ea62089232a5eb325c97a8c7127222034434848908ca12849198685082210ac20f8ca3196630f464893a78b7a4b6297ac1a5091202cc00a92f4a24f14b489353a580ae3f8a9d1c25521f20942900c61524014a1e02382af250d4e86241841f093d4e7e24981b1016d4e76009801f04094e6e21e84490ca54e6637182b8a72f1a7c35785b2a22b404488a53958dee044417451418c2a095477d9140a7270d7412a538188de1d7c0c69066a17b11f485e535b88260f8a61bc5bd0cfe1dbc61b52838db616ca927cf2f272148b601b935aa0bb098482e510f85e6493a08ec2ef023943b6015910e898f00d487643839f820e0a1a6c6d1098d029e23880a6866f0d3419b51578a36455a5a8c15916a10e2e35f838aa1f7) (ReplayFast.packedGroup 6 0x23c7e5823d061e144c28882d5095a4a4424e846108ca086c2c2828d0cd24b545a480551d9e50bc76085931d39001e09a842b011e3f2c18381d1047a128c187851105aa144c2569291093a119c232827b287a129411683011ea6066425c905f08c2086c2c2828d0d0e19b433492d509ea15640d48b4f04f206141be825908a6055c0038033171e3b0c77385951d292e3e13d81350856023c11684a31f960c1c0e88157061e144416a8513095a4a4424e8453287a129411e83011ea6066425c905f08ce1184232821b0b0a0a34343866d0cd24b5427a855903522d3c12c827906fa06140038033285e3a9476040338cf22e1c0198ec2970f00c498e4033806602743f687e50ae61fc47978633086a02bc6eb8e0721ea3782003c5b108a619e49e494cd000e3b0c6d88e3f1b71001e6bb803707ce218442c857310421fc479781ed000e2e1c3198dc117de357a5c3c435087202bc09f8d56969f16c40ab8255171e1d9c6c68d9716ba2d3c6ca8b8717a60d045d24b8786920d3c5ce4b5d9b22363a5a7cb87169e2d745c683451b5936362d88d8d1d863b045368ea69b1b114c0188d8d24aa50bc98ed475013936360189253013a1f943f487f110ba0f9c5a48bef1d9d2e3e2d8845302ae0cac0c28369299e36347498ec11dce50bc12f8b5d171e2e2c98e8b8c9b1b16c46c68ec31cd23a9e5c38ea58b263a2a734c25f1d1536366c68591170e097c74c8e8f1c7f1ccca214d8da9a216547538e691d4a363471f54d19c9a39dc2638ed8a99f114c9e494cd1b2e533c6bb4d8d882620226bbcd771ac6131c6c654cf806e366c6cc8d651af2104c96654cd9b22362e76185931b1536462c885951b212e1e5c38b650bc22e2a9e4c4531b6a37446e38d851ae250bc2634fcb826a10ac04784a304361294a1e858527924f3401e8fcb01120a3402c84870d0e12749e5844104ca4ae412a949106b60ba40e4902703794f2609a842b011e086c9e4808928cb00f412053c9826a422c215808f0946086c2c2805700b20a347c784871e661a1c9e6905f093a1184a3293c905d1519635286b729221d842d6870b04ca329465d8c8d193232b464385910e76510a2c2c39d0752422a26cc42509b2428a053c3d502fe148ca328451014e462c2c2840ca99713540bd548b816602dc006822511e2071c88a417b8a4605ec2a7466f8cde089ca4554c98ea6154aa60c4f50a1d503e7bf8187229e4a4ca0750cd807e43341f686e129814e1e02e840d270e022aa63c42724f5531626e9458a9870034033887307dd530630e85aea97f06a491754bd836e15c2810c311204152ee0518011274552e60979358a5eb1a1425045878446161c2e6524f83b2493a8c3c7c91fa936ae3d392f494e70a948c3823694df0bbc06a82a894db3aac12d8e8a949b16a48f04337949a0cdc5398a6d065e29ba539c341066a29ca6bdc047055e08326b3cdab1ace05746bd54b78c221622a5ac0b5075202caa59c7150629032601e820906024a1c85a80c8a963119c9ab410d896a043406654af89121282a56c441094152ae14d8efa891f018c247840ca29f061c097914ea95311b40c154a785360a7c0d2816f029952963af93f4a94732d4a4c8c62a94308c461f4277831209da901c29d053e0f549014ba982ea2ea2a4fc59518f9527616d82cf048a0a7414c85a90415526e30a944aa9330a7414d9136a92f09b4910c29d05364882a4ac2672921524e1358f54a9230b6c16c829d0536093c12a861b0519523e30a829d053609bc12a501787a6011480b50e180720a7414f83d521c152360bf8ba8a0f714a483d547d80ae51f25d4c52300d92e6614d829917522e645df832d17452e6614d829906660d145cc4ba985360a645cd8ba906722f3aa45c5850b9551962769464a4a351247a4800124a222baa37d46f10d9522606f83e0a8cb032ca3253d386064f4a8e1c44909d6470aa3ad4750fd14d4e025846907dd225e029935290d721ac44b8562a39f10542ca85bd0462473c055548789c6092a9afc05308f24d7a8bed17d116d52167a590ff0155520e2de867b082e08c42c992d9a39e4b62a40c2fb046951fe28b8ea0857f1b7c15f514ba2965142a3ec3d3007e405aa3dc15f25bb00bc96e4811913220428bfc51b22fe448aa3cc55b0cb9226e409889aa8e7164ca39547792d207a44ba546d8b2651b2019d4771ad200cc6c55477805e00b471e41b9892606e2941c3d9087e113432892830c9d51d642e83e6a8e72e1c58085e317153d0688e85951e8151c60ac8e7ca46b10ac91a5411834a5042719ce3302be05ac71b546f91321972a36c25f0c0619ec45a52f98eae505a3a5c74b25f151ae1ae81529f1f1a9c7c74a5794b2288c2ae8a56a76305540cb4bfb855e4ec258fc5f317f62fcc2f18b1ea763011c9d85469830a1d7ca074f8980ba3e22a33c37701f1519626484b6a7630f8c1f0858b09724ec2935c4d524d54b3688d885f0ff2130440480bf03324b3406c537780ba10849bb464d87c60f842c584b90c99518e0658152a8c347d411282e8811b0174211808d28bf1c2c289545da39a4e8aa2dc7170da61d92061c03b018603ec14f82e8a8b314740c3854ea8af11640188c6982d631a4a295455900e046aa29c73720953aa60ee82569d4b3aa48ca8ea49dfb11ec23f8efca8a31d7c23786528acf)) (q (ReplayFast.packedGroup 6 0x3dea0bbc075211e3b7203ac03508aa13040bb8ee500ea1cb46d283fb00723dac0ab94d5031239ec75c80bf1b22203479787f7111a037491282a31dde09d474c4d91817e43d432cc8a30332432c70043fb82ee3b9403a872d1b4a119c68f85170982115401a83cd16a2446c42c885f1e8a0fec9f48d91241d0fee43287f1246612747008475090e120c04a9247103e3bc476983fb07fa19642ae80ae96a3105494e8ed282ef3a746d2817716a21cb274ece9d204310ac9744e9d96a24ba20bbcda508561cb203ac0750856347a03ac07502ee05746c8c1691cf605f475c417780ea145c208911b10b221942608455006a483c20f8eeb1da605dc029847707f639ec2ae880896a32d4468f8075119252c25a8cd1f00ea119c208911b10b2219497a8ef11dd6225c20f8ed280eb104488d885910ca369405d8e01091236447728b5100ea4a6c0d8939f09424bd476994e5290e3bc26c8c4112236059c61c809310b2219422a841f1dd63b4c44b93611de218947778cbd88ca4bd2396c72d1a3e02ec7008cb9894648cc23288c88e5b02643964b519b4a2d4470080bb1a3e01d497d4b519b4a45442498d1f00ea1284464c06f1dd51cb609a8da502ce1304a1e8eeb119230e412c872d29ae3a62464c13508263b4c94e805d08ca0224777803d0b223a643f5c25f170d1cb66d2825904be3bbc000935c8b1f10aca7043d19d72096412d8e9d1d321d1c0f7c61503dd01d60b3844108c2119476384c100ea39ec0d490211b22347c61c841509163b4a03ac4611d8e13042328eef02ce00b42218cbd1972146405f83d104b23a7412f8eb91d323a9c7bd831100023fbc68f880d0fee217406c807522350f4605f85190982059c0168441087a11748628b8716a223243f287e90fd6165c2cc858f03321fdc7a2856d01b203742a384e306720bbc39683d1280940868a88e01090a06a4294856d09c6208493d84651dde36445c385911dd536467778e9d04be3ae4a0e8e989043104421092bb1b223b4a257c03f2146132c09a909f011e43ac2ab9372886b12c4257815283e33a748e88eb882ef53a4233817725da3a620bbc1771ca200ac20c8171014a09ac12c8eb905463d0422b826f1ddd01be3458eef090e20840f8806f29d23692037c6792162180421a8f4b10b2219420c80bb29d601bc70085b90cd20ff44268ed290433bbc34582591042369412f8e99206a230e05d8e00904309647778f4b10b23cbc34584671ec6028c0528e990022010412e8e511d7205f40ca861b04aa39ec8108edc83e3106433c8eef0b223d2c43087d70bfe1be44108573118616e4345848700560f6c03590b10c621804a758da503e240fc77782430b6251cc74c54eb817638041439077273e19dc00b8f97205907c6777826704d63a6475c81f10e760a8c76e8f571ca153a6118903f1d315396a72856ca9cf06c49cf84f7119e53962b785271abd538e37084e10d6a3d9a926d24d1fe54cee180932883db086c0f65119860a4cea846c29906020ba27fdc3ab22310eee3db8fc0876f0eec16083b6970b1ef46af4b7d85da3fec8f24ae1864e423256ccad916ee2b6c2b08b8495b32df456c855b15c12df62ae855f16f953166ab8d9488d311a4a6252cd807e4b328d2c461234900ce3cd8032970f11645c354c988de5322a4ec04b29394bd624392f4a4a3104c928528387a64a0aa05c3cf28154fa622a93e8a81b1354a06520184da4802466d2031199131e22a84c6a887121ca2151878616461a7b6c0c51ed929be3688a6ea9670e4ca5954e188c649eaa6fc4852081427622a909c8cc311f433050db812e436a95fc273257d46c623c91b0a317113c8c554dd8e3e1142a6dc4252159536698186670ad5535e00084a51ef553560b8904e8fc31f5c3f054d38e4e1aeaa68c51d23dd533e2ae8eb0a99b11042b654c783ee03caa3ac49505120a2c88a5129878e44a29dec3cf2779510e1e9846120a54f2623094c6a75751743295099891242629c3c6b50b5d4c760009046a59b109c8f0848326ca1a1c9c352678946190c45e52558b46441226cc85910ca4b4a024c04909b1494e1888efaa47b118c8fcc48920ee186c14380170032114405b814920594696213849c9ea319a47a8517b8c8245ea147c489051d447e27a8f810a2143ae01f911e9b871ccc39d8eb89b8337046b58dbf1b8600d4a245087806a4b327e5c00f21d53a9e13290869d3b09847774e6785320c048084e3f9d863b043408ec69c0f05ac96e4de1888210f45f7923d1fd1364642c88651fd1363e933935a9b1b0dc41ad82549aef4eac1044d5f8cda0eac3c24385870a09241c04d5d801e00540454d57a4aa494a5cece691d852e3e1ce83a9039d2d3e1d182548b0b0ea414641ed87524e52019c78f0f322f3a003c3072795000609a842b011e128c7e582d5061e144c28884ad2522417c24e84610002454402b8fe309ea103427086a123f100062158135011e3f2c187851105aa144c2569291093a1194230846708a6417c25c830703a2055c7a98199060208f42518679043608b4252943d0b0a09ec14686870cda19a496a84f50ab206a45a7825904f206140038005000200cc5c781ed1d852e3e5c383e7234a35da0f6c001000a2e3c04e87ed0ae6208431981ed087238f44648e66971f36bc02a8d5c8067001c21581350946) (ReplayFast.packedGroup 6 0x3a2444c87fb0cc504ae2328489094248cc20892f51d6e04ac7bed09f1d5504ae759889710ce216c3448eb90cf211946448c87239e4aec74484b90cba3ac428e812a9b87343c20a92171c82370c827886710b6446c8ad8eae9b87343c75a8f7d1d623acca588679090a105490b8e411d6a421c42c886510c215cc22b8467112e164475b88a71fce3abc6e186310c5e422612c862502ae02927f3d0290a3a004c8294f7d9a1e105490b8e41210e21644328f7d1fcd421e88d8f431d5e471c7444f7d88ae485c72084671a1e22b47598eb91efa3d2c757885f0982145c6e18577236d413e23392f51fcf3adc44b8eb29efb3df4687915b1d6a105c1ed8591290a3d2c75b8861207e121c2b987d71d12090c2d89041046219e434385ff1d722cc43d290ef04b218c27bec0911d553dde22c83e29ee718541348efb03b2193c32885a70b42517438e90550d7614ac228465d912e21b444c85bd08ee1dbc33f86630cba09ec3018f171d69233675888cd26f23aba466c51708b2024c1e684212192390426081670fd63a2401e8eb3119a16447b98df11fca216423f8625103d3dce2c8935b213a3ab48648e409ebf21649ad8f431b2a40fc744412b82564df27a4c1f726753bc60428f649ddf086401043b39e3e434c1d94eeb84ce422422180a29dcb1a1c2514edd8e3e1e0a769c193289d3b1e34493a08fd716643f54e9d8d0a475a74cc03102d6453273dc21b051920a614a82970fb109f6414827c9ca300c422f917d1e9138060ae90869a3f18541294cbf8e4e4e8a65dce8f1dae08c468a4cb98b32164c7814c278d3e3dca5a8c2fd2661232601b93c29187177c59e47f787aa1fda410c82111862cec2ea8b40918717bc2f18c26904317d42ed85e716711fde24184508e5b17c4266c1e91d250fd616f82d1047d07c61e9919f22d501d603a8e51242e01ba095c7470c761d649b3406f825607c476e846300de3b9403a8e5129c2537ca739458825738040f88edd08c601bc772851d090a0fd47638da500ea394465d8cbf030e516483384b909be2d4468f812b29c241047be81c910420e7c271856b0e2e41548f141f180de3b946d281f11da6465494d88c283e307c47008da5119201bc77284851b4a0fd47638031099a01d47288cbb197e48d468f8415036204bc8d9939f039236440e7800d002e061425c80ef000e3ae495d88630fde027496e8259040a3a620f8c3f51d8e36940f887e910ba1f943fb886500aa119477592d30e5907c66d2806f1dca02ec68f81f11dde119497d41f180ea39446d283f51d8e232405d8d1f02561334018809d00de3b9465d8cbf0c4232e41308e991d7207c40c281c9035a06cc94348c980de3b9403a88c91ca132e66d283f51d8e00c4266806f1dca01d4728825f013a23260b091b51cf5137633a8671044e1732266c06f1dca01d4728845908be11747638eef1dba13747af851d090a4df431e91f087eb01d40248e5080df01bc76980751ca20fd420f80491d8e432468f88c909450fd60378ed307ea380423283fd883e48ca1fac06f1da601d472883f52192347a1fac0751ca202ec1fa406f80ea394403783f5a42e3692037c3f51a3e02ec700848900a6024c23b80751ca2012476384591d3a3bac03784a12082110c2328edd1dde145c7a5935f10b23bc4432913d07f901be2668eeb07ea347c05d8e0100ea39440248ec71d3a11640978489004a024c23b83cf197e19e424c806f0d0a3bc444b91cf10ce3a6442d804707c64aec2c584b91b22430473d851b1076180483e8efb04d2443419444cd87ea347c05d8e0100ea39440248cb91d8d0fd61fa855900ea394401d812b08564b6c7e58fe300b2133407c8fa10a25133626684db09ea1c2c2884e9d80ea39442088415274a347a6c8c1cf016602dc00a800d044a017c5c7944c87a30e7c1e4407587a201d476384af884e12bc8f048c39fce38021e8cd1f00ea3b1c23083d1246638044618b5181763692461c0751d8e118402280a3093a128c93384870d15196629494448acb43d444d856487a301d42128ec682ef109493d407580ea3b740bb8d1f07a236942388b5100ea3b741e88da508e205dc68f80350316413c0218e9926f23b4c32c86791dd601bc8e7872da5ea3bc232cd3791da6410424388bf1dd63bc425c85950c9b225c87f83e487a305dc68f83d11185163e05f815b01b10fee05f803502b23ddc95d43d182ee347c03a8edd006a118c244828f26f22d448208e7b1dd63b4c33c806f25ea3bc444b91cf10ce3a643f3885b04ea369422c81592576027425c83fb0a2a153c2a6818d07a10fee0bb8d1f112e219c40592531fdd05de1fd81771dca01d42c78edc87f701d49c48edc82ef0fec0bb8f2f0ab201d476e876b1c0219347168e7a8c9b01d476e842b08c6148c0ba81352382128c2a981a3011e132488f43fb80ea3b7423181571ed636940b281591d7239eca0b8523085604d40e88fcb28d505de03a8edd10b205dc0ab8f6b1b4a05940ac93891d7239ec76992130fed05de42c80751dba118c0bb8e7b232636949c491c11da612e439692ba82ef02fc28d81770cb204fa0bbc51b012e21643f280751dba00d41e6880f02ee369422c809d271209647698477087618041fd8eb9031a19343fbceef26b63baa326c75f0c9a1cb62098eea87f70964a3d8e990002)))) (q (q (q (ReplayFast.packedGroup 6 0x2944294916d0ca63dec0f1822720de08940fa8219047b00fc11e8da11b3635946cb873b02d2130454e423d84c23ffc6fe421995b23ac410c821d02d605a46b7421d94b2298c29b8a54843334f470d80bb1b8907d627f840d09e9078e1cd82ff05321bcc88b936f03ba49bc84941a783ea4e62099c0eb26d104ae10e8eee81bb20fca59405987120eca01fc03f1d5600e4a548e411ed205c473580bf012e016475880911d5e145c0ab8f5508da109484f923308ea120c2438df124ce3ab475b88a31d6a0f3c301881308b621ea01ccd95007e3aac01c8d0f08c2109491981a68103120c84f403f8072343c01f84191d6500fe01c803f1b86119c095403f81023abc22a80391a1e00ac6ca8133017637c4244803f1d12037475c8eb3223a218c3f7809d298a11947de40dd807e3a246ca813301023abc22a80591d6200e468785771d66090c118911d047a2c6442c8eb5083e219423292f5043100fe01c8d0f1b2a04cc05d8df1007e078c720816f1cd6037475c8eb301023abc02c8eb10072343c11e8eb508ca4bd494e8eb70cba3ab211ec4551e96224489040dd8912020475780591d6200e46878eb301ba128498184651d5a3ad46c79485206a3ada06ec0811d5e115402c8eb10072343c34486871d6a037475b41e3807e00e468780591d6202047578d95026602ec6f884890126115428b802b1912321c0678c390982446c0cb8259241e216490481a50aee003400b806100c6017c75c8ead208a4d8409b8f650c4a44fc75a403f8072343c02c8eb101023abc6ca8133017637c424484550a2e00ac6448c8703c63904260920f007e15dc7358eb924120694030805f27d9078e01c8d0f00b23ac40408eaf026602ec6f884550a2e00ac6448c87025e401c02381c9033206940d58e6b03c612e495d920f10b215dc79788651d7204fc80c80bd1d660a2486782199d6e225c75641e3808e322464380f701ea0ab400a906f1e4904ce0408eaf0072343c0ab816102ce39ac720812f039206940d34081807202046ca8dc308e204ae94e8eac810300e468781a708c648cc20f808081bb11f41e693e51e95020623180391a1e3ab40958eb5210e3aca02cc0590072343c90b84851b2a02ec6f880810aea3aba040d1b3002e00349cf822525363ab40dc81b101ba3aac02c92171b2a116404084850072343c01591b51cd63224643851902c204bc5c781cf1b2241149b7800709723ae41f0920f10be218c7a287ef0a8e02743d4873304b23ad4102846525ea3a2475991cf1d6d037602480599c8212147be80391a1e01647568dc31b2a04cc06e81a7817637c2099c4b90982413c75740dda366005c006939f044a06e40d8803900b23ab46e18d9508b2024c687805301020f340138c89190e4aec42c885f10c621943fc87ef026639ac1fd80bf02b204543ec80dd013a073c82282a103c6096400382051d1104ce9cf84850072343c91484e304960a1c75b40818072343c20a8ead00b34a6c87f403f806211641f088591e5e04e428c83fb2246065c85b403980724f2401c91951d5a04d48a88df11d5610ac24292fb09463fb404784411d6a00fc271805908263aca02cc03922a237c47f488651ebe3aca01fcff70ad500e69088eb1007236546448c87007e00f411e823b1d6610ac02c8199021e40449438df1034e11fc73581330946020434486871d5a3ad475b83cf08be22643018eab22220124720413388fe3ae40998ead2712017486484831d5e3904205857709c6159202cc42b007e00f475890cb1be20164099805b1d5904ce75c8eb31fda3ad40998eb7090e417c75787670aee1ccc84f8be708263aaa099ceb30072365444c84af1d550166215803f1d6608ec11680391b2a322464384a30d121a1c75a8eb701023ab44558eab026a43ac02c9044810310ac25186891d6a00e46ca92cd119a3aaa02dc05d026a431a01fc42b007200fc10d821f0432411c96a8df11d5a3fb4040827908c24334128403f9d6610ac02d8fe31c823a2412082d102660224a1e803f1d5616542148df1240a432c2448e6b0332417c2638eae88533a247598eab0b2a10ac01c8d95015202047569389119a3abc75a8fe51e660964146935c81033a247598eab0b2a00e47f6841304f253142d88b6480b7017402c805b00fa020421484f5095a10ec28944298876144201cc0391d56427c01c8eab085204d404788bd21d6016c7aa81f90876016487184cb26e110ee1878240807300e490f8df08073423c7578455079a00e404a84671ed6485ca6a81571c8239ac05f8519243610ac97d8ead1dfa3fb47588eb51146203c311843a9fdb3fb488651218e66412a88fc595046248b2886cf331d6d43fe20f927b232a343c6f88467017636527f6cfed224236527f6ceb31fda3aac87f88989fdb109c2518689095d226622c805508263fb4433885b26b63ad4232927b1d62226425150ff885602ec6874d8f8826365412c8c391c82145c22c803121fe110423290d51d6a363c73550ffa1fe485468750ff8912104c6ca84590126014c87f8eb9221a447c97a8eb6a23f014c87d865d1d11443675a9087a90a421a87fc8ad1d6e12848d886891d69421e8fc8eb6a09f53449be8d9529c210ac68780bb1be206c497b939f23ce537a7f3c4d528b1226602a84790cf21a247598eb925c616f487d876f10da) (ReplayFast.packedGroup 6 0x3740708c89106a0e7c1718c2f146602f4181919710e6101451c807f092e02dc034840314a237c41a985e314fa2b0419e8a5c94730c0c3719399040645dc14c81a72812112c22684ff147129ee22292ee880b3e6c1ea8405034d21ce18186e32732080c52780dd038a32248bb83ed10923e9c3428872949f32240e280dd151a0c0c09782bb0d424e842e6443ba0b2172c21d85cc915728cc14c81fb151a3e6c2c1843b0b95037606e85e9825e3efa06ec1c5191220d41cf8a33017a45dc18180dd232e20842f488aa9447157c52748ab94f628b455d8a97156e2aa42af8dc3158917a641081c5191220d41cf8a33017a45dc5458a230bd222ac6168c1b15592ad654a87a515352a2e36086cd1535293e37d8ac511a22a0c7f893209497292c2af8a20944720d41e0807491572b2c55a8aaf158a2b1a410c30306ab1b64410419b83360c6206ecd91038a322441a839f185e28cc05e835501ba45dc58c86cd0aa22a2c6b385371c16288c5328a4f0abe2b144558a609c1718b468f8ed89acf2a0c5658ab5158a22ac5634ac58f32359a53fcac5067a29fa06ed1771156382c5318a5514ca293c53087130f1e03744718f2114b1382e68f92b329890d561aa803e91574acc9864355838a322405e830311560d526f8ca81158e0cf45304dc38d861b245634dc185f62e5a6cac5f5268536460e2812f21ae4b92616c7a50f262b2255acaaf1462157c5654a8b94f230b45574a3b94822a2c2fb8ab4909328ec4244d8f945e02b45344d839b0617c489c4d83956e17e45204d5b906a0e7c05e8d5b089e07140a84d5b838a356a6b7c4c1180d359e37d88ef26291f4e3e98a8a9ac32ab455485ef147d356e61780bd106a0e7c9a7901f25c93556021809e980b301429c853d18113016602853f18393226097815725ca435c6444d3d807e391c0ad8e709913055c9e98c889a1f35540b48d5a991331ec644803f02d23592644c16b007d31ee01f8e4702ca366a619c03f02d6058c6bc4b25964a14fc59a4c31887a11042b84835860620d2617c303073a20d641a936e8cbb0e74112936e81c30c0c070865c985b0cf452c4c2b8f322b2a614caad155e306e3c78ab097e7055c9e9880e83af075c1044beb887e112c2a74b45825e203e4078b451c66059ca384b45901e359a5a1c44729592d06109928a967b084ca4082fb0d864a2259cc7c91f412a46524807715212c7e5448a8f0f4a2a4258cca5514ee0cf454e41218ac20482561cb5d1b692afe55e8ef51d692af639b87351e092a1e5438a910a6e2a22203c40714712a9e0308f2494eb3ebca404899952229d419e8a528be7226458f85f30bc217e45a04a8d951a2a9c52185db14892a9e2fa8abc951b291c56185df157d29462b780db1d6128ee51d85e10bf2290a51dca3b0bc62a3251cc4b7146b1ca435d4a338de60e849b74a298f321e9461848e780fe101403488e70b9d23361ce86f5044e4dba461c30311571b8c4104899963e17cc61985e5168921265478a470bca2afa41ac69d104304bc15d443b891a19d4227913120c910a62c5843b0851203e40788211ac2058c6b6482182b620d2407c1651c650d4e1a98a3914920cf451a43538ade360c56c835306762c4a3e9ca3b0bde2a3a311c62323b5197615d86a30199188e31185d70be217b45a146238c4617842f28b3c8c472ce42fc8c288bd72afc2ec8a468bd329e45408799150917766178c2d0f26306a1aacab914f60cf452d422384460d522b2c44d003e095a21dc5ef0bce2582214c963141a17ac4ff43fb90423c4461588c318510fce29f853d13a902f605e83b3825e4b921aac2290265092e69680bb1c150416a4086bf020908f62ec85f117e5078e0f1823d0bbe17dc5f5423d83c62c6c2ee8b3883c7174c2f585e9163904167d786fa817b04bc05e40db81b604145508561156104162af855d154d036e5158a290ab628ca064c0611c1902f60e281c306060e6c18882bb0d3a1a7c9b791eb21ae032412c826904920414220814f08c202f40e293d3075e0454150823d03c6359401a8d9b0982092c06d8eb50ff2217c84e85911b59092e01a84c102d2036c424835483c7114c01881e3007e1f4c0b58e4683c700c40f1803e847b070c10c81351b2e34440a5c0bb1be504160e1839b06060aec34e936f0d3e032412481c5210a09a40fb90d723d61a84351917705320fcc082814a8433018405841e382ca1f4a0a5c8ad02963de400a8067029e111c28a8ec3093a013c2088d971d823b1475d809308be46c2082d17706060aec34f869d0d460e6c0e280c9049209a40fb825921ae47ac9b786d90d424f4c09a839b038607148428105029722b494e85c8820b3de400a8067029e14a427a850b115a104401f81051b4237046688da3290a367a082c031020a3b6476d94491dad041622c8c391d3239342c88e4a819307141cd830305761a7c86b869d26de47ac37186a31f7e4f4c0e181d922ee0a6410c8015003a31ec082814b0192086c7bd8f170892110c1f9823d03c612847e28571094a07d42088ad91c92367461c8ed483c7186c2218449038a4f4c0e1849d09fe19ac0f184a115b219e47618eb11cb234ac7838db31e02009c82e423d838602c40e2823c8433070c0e2830305761b8c1cd869d26de1a7c8f590d70d463efc9e991770532053c2238441089e)) (q (ReplayFast.packedGroup 6 0x26c54387d301361cf41ee83f10d0620d239eca9d14ee2a6c55a85ed0e7a4c6432a4683991e3a9c9598683203520d641a809b108e0f747348ea2908f2a6c2f68e92906b097c76185951dcd1f4e03f802706d60d5c00884a504a91a5e314802704760d4c03f86970fa63a3c01e850b03860ef437b88218af64dba34bc23b06a61a5c3e9c25f1db11a5e11d835300fe0dac1ab830305323a3c21dcc9b08763a9c95986838c360e7410d906f0519131646c88d310fa21fc2ce8697098918a60138b39094515ee2bd8d14804f142401345e996ba362c56140c98b263b02013c23b06a601fc08a81c3026a04bc1e2807508220dac1b6836f0542109420f85e90c5202c40648e4d1dce346c7618027098211542ca94891d2a026c1388da081930f1403a836d06de1ccc0648ec11c9650bc2608271153a026c6cf40c9877a164c2c88d11191e3a2c9b782710192052c6cb4629877a326c76c8d151c8e3b5c75e8ec926de009c7a580530192218c6fb87e300f602ec65d82711b3517a610e8ed91dae3af42c88b8d17161e945bf457b817603246fb443b9db2097c80d8e8e81633014058424f8af60774112824e843b08742f4843b170517a629f853d16dd10f62f4843d0a7a14dc51e45e996522cd429c8a488af7077496f8254887b2c9451f443b8a722dd2066c5230a3e033211dc07f06da0dbc2a8850506da0dbca1a844720bd075e11d81d680fb10fc01e807d22a9101e08680cd0962142a202c03d20fe022a201c4651fa50d4e03f836f06d60d4a06ec06101b90ece66883559b3e08c46c4435388ca327211ec7a500e9086610c816102ba35d210ccdcb02b2398206ec2df05ce47d405a40bd80c202ca058cab9152e14dc554407f817a01fc058821b025e4b940fb92b2816317a41818355060601fc16f81c522ee154405883c90f1a02f406e8219047a2efc5e28b130a720d4a11ec23d01610cee387855f07324ffa11ec53f038a070c05e823d027204bc69e42198162086419d431787220c5a19dc293060601fc16f83c90f1a070c108833b18422cd45798391025e0bec374830325ca0aec0f086e3183a17bc9a288d111b220dc4128103046e304403b84ff17cd0cee05880dd0a720c0c03f82df07921e340e1833b15f22b541a9c0e11b810cee05880dd025e02f4181807f05be070c0e291770aa20f24972833b21ae2fca19dc53902a2416c22384411daa157c2ae849d094213fc3e08c18847b39c49a7814d02a231ec007844101410376058830300fe0b7c1e4878d0386084405e917701ba301c6068bbb15de2ca417d803f06762dd48cb8c090bde4d1446888d91fe220944609311181e1f0460582350d06078431092e50447485c13c40dd838a45dc2a880b1017a03745d98219867e00fa06ec0b1060601fc16f83c90f1a07140e180bd22ee14f406e8aed17720e4409d833f0e263fcc73e8847269e23b415d86bd03350376058853d060601fc16f83c90f1a070c05e91770d7e037417d82190bde178c111819b267223a2111d1770606269c5da8bb70dc6088c15d42218abe0e6499042198a7a3b5a0cdc33f269103765678b0b072204ec19f8713249a4d22058c30300fe0b7c1e4878d038a070c05e91770162208406e872b033629dc5138a95153628f435f934311a223647f888c126222a7c3e08a99007e1a0c58c8629232e2a5a0cdc30300fe0b7c0e2917701ba1cac2a8882101620f243c681c3042202f46e1819b0f82086429b8ed6843308445568aab147e365446c8825290207841d941f38df6069e839857a83371cac6e1878d033628945428a7915020e64511419b8e56370c1498713034e28ac5568ab1147e0e4437482fb2686234441f8ff1106e066c3ba41a78a6e069c5178ac90abe4ff498841a78a6e1cac6e186fb01c3236c450857e81bb2084058807f038a03742f4821122ee24cc5358a9d158e292411282211b8604cc97281e1251503760e281c304f608642f48a31015a37ea058c30306aa230c181807f05be07140e183c922ee0cf446682190bd2360c3e98d610aa2100c2028a37148229245108a3d0bce14dc0568a450f8213fc525856f1c35020e839857c80ff02f48bb8303053228cc617883505c60e7c6448d5b01c236440e280dd00fe1b647d0850116720aec3e28509026229442a882450106465c0f983530bee29fc52f4083848a10ec51d81e3047a291203fc0dd1ab607140708c89106a0e7c6178a3322ee0c0c2f4808300fe10f421f80b1034e02e42a88d611862100c2028a371492288451e8a4b0a6e02b470d40b1860645dc05e8a33106a0b8c6448d5b01c2071406e85e9010601fc21f8441088602c41cf8c2f080e0cf447387d2880f0c0c8bb80bd146620d41718c891ab603840e280dd0bd2020c03f843f0882110c0588c2f0dc64e648cb81f3093222aa0f9c899007d02c614c84111b06212437181a71f36160c2034083860609047b2808300fa02140fd81f3016217ac2f68931004117ae49580208163248c010407f8bd203740e28c89106a0e7c1718c2f22ee0a642a8807f1b0635843e9833d11ce02c42018405146e29245108a3d0f4a14dc05690191c4510162f78ab914ce28b454b8537015a37da201ca9b158e363c29b8df6867b0cf42f58ab6867b0cf452085d514850cf62f185ef156501fe6ad8d91038a17a48bb8a4f0aa2) (ReplayFast.packedGroup 6 0x121c34280bb195a313490b8c6b01d6427c2d640eb82a231f42c980ea82a3010c96240eb853252845838b01054609ac01f40df8b2608c459f40b182ba151a04fc569075a04443c386b109e9020e2d281f080ff19cc3c24027804e01fc1b5836d0606020c138809f01d62012041c07f077a08ec09a802706da0dbc097931301061bdc27d84ff26de075c06f8d9b034202c206fc07f077a4dbc0139313060620141e281c3047604d40cf858b06da0d5c1b7811505420a641c1857b06a610f403b8cfd19d2054406f916d1a21075e0138303025e2014101807f033e0dac1ab8139080e093a0d0cd9b087a01dc66840838106009c09793130606201403f83c5077a070c11d8135033e0dac1b6835706de0cac08a81a103ae28fc523823d1491075e28581e105420efc0eb821d14b22984531857b0f4a33249b741d789d201d41f88ab503ae1ccc29b8aa1155a29e4377810305f61e3c1498391156228cc10882cd104e098a1f8caaf158e2a0c54e8aa50f321ba417d8103268e2b2c4458a33042220f21dfc58b1aca366c06f84251b2d068640283c506da0d5c1b78383034201d21c1c3bd06d60db41b7809b043a075e2bd8c9b26dd068614c8c511aca366c0ae8d79029a416c0a880cb1b3a14b48b685772586365c21d8d6e8107009c181812f100a4c4c03f83c5077a070c11d8135033e1b8c1b5836d06ae0dbc19582990a0a020c25883f1077e026c0eb813b034211040a88d7883af2b4456a85ed15a5068619583bf01360e440eb8b2b12b62cd40818713062e211440d81a10ab2101485083830cca3cc20ebc39103ae2cbc2f68b2c877f2bfc57e83bf15990fc603a862905f610d432a85f90cd62b7c09d83f08cd71c4c3d286bf15b61c049ba83168cab2b5c5b183bf16c110d604d8c511aca366c0ae8d79086a0544270852d24a918a6314809b0b86366c03b8be50a7a2ffa314cb8116f20efc56e43f197062dec1f88ade8bdb1e9429e8dca896301d425885c300ee2c3458887a51625170e68a8cd102ce33a2258cbab175a1e945d7408389d212c40418a79047a2a02274ca31145e08f4515408385260d4c1c8808286a72c7c03a40838962020c5238aa3155a01dc1a944b1955e2a4455283538aba13a2041c353010608f45504353847a0d4a041c1030d7e12c451f87a50aba020c37d44b18dd201dc17d870111a220dc1088a3326de15bc06d8c4487e30e440eb4353955a28fc2fc8a8886270f5c1e9843f0aa61382162c72920a90b061d0878681bf00d484e84c101bd067e01385090dc6461c251407d9afa36c40ae8d68804f009c28380270c7203b411d835300fe0dac1b6835706de0cac18183f100fa141427d81c3077a0f140cf82c1058a01d42588aa9155e18b41898ee089632c7c2748077096209ec95944e99a2e49ec24294cc896312c43d28c2d148e29a410d8a3289632b1c5248a6b0f32086c5198aca862719ac75342c586da1b942ac80db0f0e1ac416242c194ae296452d8a6314a629843d285ed010619520cfcd55058214f4189821109622b6c5ab8b77170204ec1c882930e261bbc081831710862114166881b05f6067c57f80ad04362d1a258c09b087736943998da0880b2b445958561166d0c4e372936f0d560b1630584e0858335541608b83183a2f9c610809b0bda367a160c2c1058a05840ae8d6485830b04189839107320e545d78bc5177a2f045e38b93164228cc46688d104362f0c4548b1307ee170a189c2c705822bd457c8ae915ca2bc459085ed071e234457188a9119a3e0c57b42c58532101457a8af915d22b9457882c510860c4a162c5ed11aa221c5908655058a0bec2bb8ad509d23c6c1fb8af6880b0a642028baf178a2ef45e081030aba068440c88d5110e2c848f482fb07ee2c4c78d8bc2880b075c60b8c1317be17b41898843108a235440d8b210caa0b142bb81a083af040c2ae81d6877f157409d83910206075e0d08819102e221c42084e70d260c5a03ec07f06d6009c31c81d701da1b9411d83530a0a101421d936f077e03b4372863923c2128c270868b0962121c03e849c88771aac8f084e087e301fc1b6836b004e18e46aa843b026a0fc4013823b00fe0dac27d81c3077a15ec519936f15b215bc650443b80fe0db41b580270c72355411d8d9a83af00f40eb43f18476366c013863904760d4c03f836b06ae0c0c14c843b193600f40e183bd104102c61f88a86804f04bc341802700fe0dac1b6835706de070c364821d016218b4314873d1b2e35942cc84c11b122a749f7873f82ba35e2364c07f004e08ec1b5836d2612366a341c02706a601fc1b5836d06ae3684314c09f014a004497043f187e214fc29c8be687e32f6429e8bd48337059c3f5402780fe0db41b5836f07e208743148357004e2e345b88b5917162dfc52d87a50d92066c2bf88a111d5009e03f836d06d60dbc1f8821d0c52009c1ab832b06060a643418b6314a62d4c5af8b6b16d21c4c36687a50e7e23a447188d5107e1bec6e083170baa2bec56b8b67073e3c6a341c07f06da0dac1b783f1043a18a41ab830305321a0c3e983dd04761cf475e483581c219523e9c21d16de2dd45aa8b730f4a1b1c32a88d514aa23a40cd473d804e1a5e23083ea8d07175c2f685f117222c0c1de8f1a87e318a4013835300fe0dac1b6835706de0c0c14c86970162))) (q (q (ReplayFast.packedGroup 6 0x17de0ee827f26b917b636f82ba8bbb02fc28c84c12236216442f8f2f0ff23d1491345d18e3240c22e3c2df05a209122d7c2170cb617022bdc6c124fd07d607392e4821304240fa4235842608d2296c38923b113a60b99200899f147498b43f18a2e0fc2266c45b0e66224c89044b1a8ba194224fc7bf0f090c5e3898316847f086c11f425384a2094c0ef83212209123e30f83211d4d031e063804703260abc26780fa889312142928450887b109485c44358d0e4102213c2d10519108603385c70819101e13d8256880b014c87d43fb88b243ea1f8c09528810efe023924e87530bf435f931a82431b0c09088830dfd0e661858fd4820f0ea408343538d960d14152434d94de3e7c8ef42cd85da1b441a6834311021f7415342a18202047a14ec56107320484990829b911223d208bc079022d09ae36c930e847b1b6418282bc8227044c92e42378d9e07a4940823684770da48d342239dba3f04328421d882a4ad20f8c603090221ea0ebc5030f9d067e0cf8c3f00d241820cfc19f18fa075c6568275189a119403480bb295e318a0ebc1d7189a01a40f8821d193107c60cf8c7d03e2011c635800d03ae31340758c8d04461064652422382ce115c1e6819f18fa30e488d82610c4a216405d803f18c64fcca5191b318e64fc464f421d9bde0d4a0f8c0eb033e31f40358621024b0b6c16782450249075e0cf82a081d7067c63e82db059e32940eb8c3f293a091465681f101d6096411d8223043908ee243846100d24d52111c19f18fa32d4301867b01760b3463141d7833e31f4652846100960f4c03486b70d661a9416d82cf053e321452691e1084e32b4851949111ae09940fc85cd190e17cc7ea90ad247e32647b88cb5047a1cec33d8c34833f0a6c0cf81d7204a4b520ebc2230536067c0eb825903c20a74244823b085609aa14ec29b05b60b6414681d704460a6c12c949b0475088e14d819f00d20b6c16c947d051a1184213822284d701a435b86a505b60b3c65282410b6609ac5f6429b833e0a7414d80012059067e0cf8ca48447512c224849e833f078435b86a52942067c2d984250d4a1adc9a682db059e08fc61f8069237e088a135c6a5059e4a7c7ea422380d21adc35282db059e173464985f3082e3f5458e923f0479067e034819f0b2a32340f1c4250945067ea5082db03c20b3c11f806905b20a6c14c8b0f160e067c65684650c2a525c3258c87065a2c5c1e487c507f64bd4812419f85b60784167823f294218840348b3b03c600fc33d8c3f03ae528c135819e83c70a6458381d703c20cac111927483af078403486b70d4a0b6c1678ca50482488465685af0b26078ca508b3b0cf6075c65a41e3994a4884656859303c21a9435b85af059e0b6c12080692596078c62685cd04be10845c48b010bee2d920f1c6a5059e078416d82410d6e48842d78ca500d232b42c992cb085631340f1825f17110b76399807480df0964037406980d2096491082dc86a702ec63142dd85ba01a412c86b70d4a0b6c1678cad04be31f40f88245007a31c4a48947d0b590b7616e829b189a31f40218eea85bb01a412c9221195a01a412c829d0536097401f8c4d04aa110c03741f18d6e1a9414e8299040a081c02585ac8343176426640c380625122037c189014901a6034806f0342030c62681f128fa4384a47823a83e301bc0d080c3189a523c03781a1018631340f88c3f0cf232b481f8c7d00520b7464690af082a3d3464942dd80de01a40d080c3189a40fc63e8cad196a19e435b82db202e018c2e882dd194907c60f880eb19590a8681f8c7c83e31a9416d82cf0d1209d48128ca5048a3f541508c7c834332d435986a505b60b64167829b0c0632b43448efb2442525c8128ca50f0a01d47ea824118fa190c3228c8707922e641508a290bb9030e034806f0cf21adc35282db059e0a6c0d0835328fa323422c80c30c6632b43448efb204a32947ea82410b6607c2061d47d191a00c422c82db05b20b3c3568299116222dc42e87ef07ce027425c8157018631ac0ac920518e50d4e61f81a100de01a433c9025194a0b3463e94a106a60e0e20f848e86a732d4649823d082e4b6216ed0b129063234649841b091d0b3665a94ab195a117c8588633191a22bc02588652406225c64941a180d201bc35282db059e0a6c0758cad0d1240946528fd5034209141508efb18f90a862c586230b2a109464641a1a8fa52aca4f8c8c81d7162c16d82cf194a164c2c88c7d191a478412280ea833f02ec62640698cf2318c1508cad00de32d430181a1187e02ec6269495187e32b435b86a505b60b7465290b1191a405c03485af033d0a8603782db05b20a34a4d42718312481a131c3c50d15093e10a8a72847b32d42de8c92834310ac0d0423b847632920d0c06f034108ee65a8c8d195a4944649421da07e31320d0c2db05b20a3414e829b094a095a0cfc41b117903ae02592c480df1a146568685034203ac10e8ca50d4a1a1c24386b703ae31f4132806f234a16b2037d1e100de32340cf8038843b0b3c35286871faa1a1407586b705b60a7414d81e1048216bc8168669194a07c6215862283af5264a4841a181d6121c2338fd2833f164435986a505b20b3c14d829906561cd41e4876317a62e941968bc082a3121c84f40eb8d6e1a9416d82cf187e5264652824518c6) (ReplayFast.packedGroup 6 0x12cc861437985ea3e4c1dc436381f21ab4986435f85be1df42e5434788b6458c45e84b90b16224c2a3431b850a186c12b8251063609e2198c6450f861d9a181c82f11aa1bf42c982a4820f0c3408343018e2e1b4c3db87628597013439f8d9a85931c743b442b98daa16b215bc7b91f090aa62948493297908de94c8870822f0bbc36781e90be20aa411b883305961f6c08b423f85f21b042f78700846b1afc3d286fe82570bbc06886cb06a22312078c07323f903b608084ae81cf1924855405998022f2c17b887b173e016446c882501da0c0c0788b6d02560cac8cb8bf1047e300c1a5833315262ec407382b703ea2c8c0f085ef046a205211fc3030656465c5f882f71176209c9948a931646078419885ef102d04ae0788b6d10f62e7c076830318022f2c5f487b3025622ec413837915262c8c8bb919717b62fc429c85ef106904ae0788b6d180221ec5cf805911a621e45e58be90f66300c3e586bf1d720d7c1bb8bb1152614f49a440f181da300443d8b9f00b2237442a8bcb17d21ecc1db8349068e300c45d8a9281db03b45918be917962874600887b173e016446e885511b61f6c3d982f707720b247d140ed97d22f2c50e8c0110f62e7c02c88dd10aa236c3ed87b3060203b40fb8b6d076e0bdc1958349108a300c57586df01fe3e9415d40ed90f62e7c1808be917962874600805911ba215446d87db0f660bdc076832b05721b9428940ed876a3c8c1c4811f172a01ac11f405997962fa43d982f713a62e5c5ed8059143a1bfc3608bf101da2c8c989830103f60394078812b048103b617b86ff0d822fc435f8c030e061a4434686e505321ba499f85e317fa2fe437a8f510b062e548bd8389221e07fc1dc810116da213c5f0883f095a3c7c42386ba80b32f2c17b8be90f662e5c5ed917701da2c8c31c8b6d268a2fc419582f70dfe1c0c99f868d0d7e178c5fe8c0317f20d8c7a88bb100b22e52076cbcb05ee1ecc5cb8bdb01da4c4c5f886c10dfd21ee6008be917961ecc94a8bcb17d2237442a8c0110f61ecc1db487b8f660bdc1a0832d16da2ec41248b95252a237442a881890e7152c7b84639972e4d145ed8bf103fe18e2422c349108a300a424c1010699211e38e8bb0908b0cbc1a38bb11526210e0a383a50475209e1bc8f4890330e241dc42c7860e0f22161c2c3058e0ee47dc9344902f08d45d8881584922e520b6d32502da205442247298aee38e40268d868ceb38dc0268d808c9f3ed438040b9a2de02e2127c1e900f2093a2c3c2ef265d15a606b80d31201069e0d386fe895f1b147eb44a585fe0dac1e440278246009a113c6f5044e0ba2201c671044e19d2123d1a120f1087e2c385cd07b20082087c42526c5023e231903a81131a24327405b9e0a32e474f4001826a10ac40b808f021e3d4c251806900b6209c85a8089007a48ec252943d00024f6c09a842b011e043c7a984a3039e205c034805b104e42d4044803d04820b9487581c908ca100c344927b10360f2427a837106ea1a8c35a85b32735016e2158135011e043c7a992d500b6087ca32410f885604d404782470d6e128c40d810f0d1201a4252943d102e000439484ae821f0b94a32810e895f50f40479287216a48ec9ed42478856128c03484a5026a50f404788170002044412386a325221274201846727b6044401e928700b606cc27a4247885612bc2b484a3048e1f2408888189083118c2a64819826a074421584a5287a00048ba842b094a04d4a1e8001263a06f4394c81904ad091e09a84af0856128c2b487c903a21ef43e187090d121a1c0888069094a2014a1e808f102e4f2424292e9232a53840d492fd09d6091c94390b50b623f8c2c481970d760c84394483d8a6e4b1a2b4c42b095e128c0888069094a201409a943d011e3f2c40b80010a2612b4948909f20be127441e84e1087e13d401d8fe303524bf42b4812b216a406489487cb0476095a257c1110856128c2528135287a023c7e58817000212bc3858513095a4a44201883d20be127404f84f509c210fc0d481b3007604ac345908d119603cc0c2832904ad20f69c490c909c1209e40282df05b20b8c17081cf208a0e8440d88210d4612b4a2f482189ea4a442b8481b8a1a3fd4288481987360e9484548178dee4f1a402c4472541041e10d810684e709cc8a5475b8a421c642aa415989a24fd2026c15902ce0134738414385121efa026c1430c42118c0ac804d02ca055c67e875b007d050e0ac804d02ca055c67e846302863ad43adc13508563f4c0e884a3090e098a0a1d38908c64bd40a18447117e50d436e875f0e8e31e463b81350856132404784a3287a1aec1238641296d03762e78f9504523c92026c15902ca033c0ab875b017639ac0268ddf09124dfc6f7806901ba0a2c1448c750f7f44548dc93ce81bb1efc34593eb27e903362de946f112d01366ef875f27ea1344a1a8447089e112c035809926fe14140e481d103560f0c0668c75035637bc03492bf2022013406e47dd9922325c264874a8fa7099481947cf8dee1bd420447bf8ebe1d5c345475b82b2059c738473d984630943d38bd08d93035c15346b7861a0c3c28846ada8ce03d2341c39b073a095a335c689208119563a4875b20a918a634286508c47217c7a288610ae605a439d8547087218ba2fcc5170e6645720cac195240d)) (q (ReplayFast.packedGroup 6 0x1e8c4f94729889600740df93b08d731ae450787af14251ae63d487a514191a3609780f88c8f265c3d089a28c7b18f43cf87b1142918f64e48797138918e603c89128c5318a44e387a3138918a63d887ab142517d69418717258517ce226843f0caa18a22eec5db0bbe258a2d4c5f512bd12ce33c941a88eb1b7c1054335880225b419a899088030cbc19689688777241419788fc86bf10fc00980a306e20282125c55909e9041e21f8445094201a41eb801907aa3c9405991b3035609fc083900d2981089e301942f215d088e0ad8455006a177210cc6db0b59020e235808283fb41bc05c414b82ca4b720a4c4650d1252ba065c55723f502ae14f80cb258500e601c86410c921a3491080ab0e82088c00787cd0292509428184fd0c7100e601c82190d1a10441af8047007a010c00980230b5218f432386410e56162c0a483bb0296055c20f8d9b26ae368c6cb845507c6216442f88651e8a07f428b85470982333c44b8d6a83fb335c44b8dbc82971684346863d0026191c055814908a216a401e83bb0296122423a87c50c8219241af8411007208643aa804703fa010c0078a8d101e053c0cc8f7b04f6107c6cd8d0f044e1fcc3fa885b10d2092c9718db7223635ca125cd6b223636ba113cbef015e0144669414b880217220a4c6410c8e1fda01cc21901561d043aa835f0406011c0fe8043002600342d4863d0c8e1924320824b0296122422880b5016652d40a491b3034a06ac2978847032e1ae401c87c5078e089c546414b849616a40a5824b007a16a4688424b896600f432386410e56162c125816709821c0428b85f326ae345a2f9c68d0c7a12cc22e80130c8e092c0b386490c82162c01184111eee217c7a284c1228e122439587010a2e488405d8c650f6e37e2125c0ab0eaa011c01e8013001a16a431e86470c921b6c1258ce90be302ec6ea44b386be00f480180ab0eaa1b6c324863d0b52004c00686470497122405984510292450210cc35f007a191c32085f10496086469f424b8be2011c01e80130c7a191c320824b096633d2125c5f1007a004c2d4863d0c8e1904395858b0e5217cca57824a8be7059c26087010966145c6a245f181561d043aa835f008e010c00985a90c7a191c395858b18b2371c62d8d711b6a36b496184c102d21c0428b84491b9902ae346841106be011c02180230b521cac05585f118b2371c62d8d711b6a374c260842d0f6e37322f8c5f101561a34208835f008e00f400980230b5218f432386490c821cac2c58d3f1a5a33d46a8845d1eee059c260885f085a3d146a28485228d17c605580130c7a191c32084b3817637ec24494ad08a1086605d94af1c3902ae346841106be011c01e80230c8e1904395858b043212cc39485f11eee216442f88651e8a128497a8489090617cc055877d02ce02ec39f477d8efa225c05d8e208efb02ec70940ab88b202ec3be904b1c2602ac710477d9c2a02ac71445f388b21df42f981672096339469b8d49102b015496945f39a82338c9718d348be308642598729044600f42d486470c821284244848709064b4440a85f3017617c22f9c5f31c0920566958d31186e34a2394c6470c824d5a259c35f008e010c00985a90c7a191c324858b244212cc24287b708a24f8c62a8c4718a614a40cc84c7189112ce32085a90432088c02187291b6612cc243848325a236dc61b8dae8e53190432387290fef111c250472984321a34208835f0446010c00980230c7a191c320858b07761fdc968881508aa1ca240acdc51b9230dc6dd4729a346088c023803d008618f432386410e52333c9d08815102e35aa394c2190d1a104402180230e5613046ce842d88aa145c2bb92b084331a34208835f008e010c01185a90c7a1cac2c5842d18ba36e462f8d751b96130422a87b71b9e145c38092b1043205a439492b91d711ede009863d0c8e1eda216c6470c824d5c049868d08220d7c023803d004616a432386490c821cac2c58879079a11647bb885910be21947a2887b1a8633ec6a581670982145c21691c890f7104405d84a125ea12242418e2f274e386243ccd33017612842448e10908f01347ef8e56908b11549584817912e35ca40ac4870807100c7cd86708f6f1124242871925851df66778cdd25c633e239fcdd9112e3772380c455243a427225bc00d001e13b425b844708151ab63e283988d1b19042514639896e4b0a285c6f10a1517ce05d8d288be338247088c371c1d12ce320864709410d7e323863d00260d7c291845109123c5c2f886470c7a004c1af85230776192491087470b420a3417384b28be3191c1af864924421d1c2d082e309673f3c8e0435f8c9218f43af801128b9088e324922104461c5c3798203008e010c009863d0c8e192432092c308920d7c1dd84470a5612cc8508fc705be107c7cd44b38eaa1d4c3dd8197086600e619b80388777121c22842238776088c1afcffb1e2d088e1118647247d088e1dd87170de6080c0fe85a10c7a191c32486db0c821e1c16c92c304460d7a1ddc3bb09223a721ddc63d0c8e004c38b86f326563e1416c844925850d7e38b86f3008e010c00781e11e660eec7e091cb0f16445c3c687550ea61eec893835f032e203c2f98a8f066e3eac53843b785be17347e3422387560b7c00984110892088c1db85cd1e790ede006848d0816) (ReplayFast.packedGroup 6 0x1ed43d0892f126a174e034874b060111d6225843f0aa50c4e22586d706250ede0398d2086d7007c00986db08e90d7e226801f0c790d7621f84450939016e2198256800f01d4225801d000e0d7c02d87f706ba0dac1ac837302a6112ca1a83d3002600741db8fcd00f90ede49989310f4a24a21aec5d300fe001c34583d300b60d7c03a844d003e19dc1db82511d4e19b41ae88c08cef01d4003835f00b601fc1e985d30fee01a422583d907ae007448c881706ba054c33b8cc31b6a39fc3a581611e0519de4bd83d907aa20847ee82b10ced20861ec83d312ee22246f68e548fef113400f8d8c8cef253c2f789748ba7001c226801f0ba64e4c03a805b0d7117ce226801f04a9174e02d800700ea0dcc35c405b86163e44003805b06e20f4c1cc86d7087e112c2aa835f003a0d640a980131f4203ec03e893300fe3e2c03a405b87321b547d0800706be01fc1e9801f0026083402d83b7973a365a02dcfa107321b5400f8013041a0c2c7c8897d12ea0e6436b830b1f22001c03f807507a63b0c39993f500b50b1e1ec83d50be5001e03f82c70d160edc33693cb0616174c003830905fe0b5c16a806900ea23043b385dd08960f5c1ea850f17d6070441045dd889a0f641e9801f00263d9c7e7906d2399174e03a801320521d9c46043b787b20f542ef85cd058e01fc345800707a63b0c03a844d087e004c00c8445016a19dc1d083c90612021c2e98eab1be61cd405d83b68ba70f4c68843b79b2e028481481c10ece252c056898a800f0f641ea8fdd000e1a2a163c07f07a638fc03a8445058e0edc50790410ecd0ede1e9844520822af2163c07f07a638fc1ec83d50bbe17345028ef70ba61fdc1db82c68ba7174c2ee89fd0daa0e62396c96513a2280439689a085630f641e9801f002616c42d682b1040901f6423807c9183230446189f90f1e27da461c7990f4a285a460ca13142a1e4c4fa48bd86ae095245bc6dd09c1220e1ec83d50cd23c4a43fd47703ca079c4cc487b93861ea44de46398c7227423dbc7b70feb285c3d089f68f6f1eb43ca89f88f2f127c3beca130f6627da383ca110f4227ca352c9c90f3226f2338ca150f2a284a32ac655116e283232ac7b10f6a27d2325c3ad1f09192605d8d108c7b0d741b982548beb155c3fa45e1938a176e3d289bc893f1e9c3d689f4885324443d3890485bf270c4e287af13790826226801f279608241e442db9392271c3c989bc84130e6c12b407f80fe0f4c760407f80fe0b6c214849f0c8a190416f83d907a6007c00983d5140e27fc4bd8fdd12c608240f38e8a85bf0b6c24f86410c8a01a403f844d087e0f6400f8013088a0f5416f85ef0bb61bcc38b8f190caa3ea410685e10be7199c2e445e1887e0f4c009887b12ed176e03480750bb61e6c3cc85a90bc227c22f3c20d279917861ec83d50dea173432a85df85a63d622edc3d907aa282c7ee89668b530f641ea89c11fba255216fc64100d201d41ec83d513f61bd42e485cd0cce195416982df14060f243cd89be893f10a416d807f07b20f5424f8075140e28243d289f088530b6c1ec83d50852127e34285c888533e8437882db00d201fc1e9801f0026266c21486450c823f243698655041225dc4af86ad03ca220c4e0442980fe01d4504842914161e4c4f8442980fe282416d842913820e641d0869f0d0a127a214c0750f5a27c216dc07f00ea11341ec83d3088a0f543cb82db0cfe323476284290c960b4c18587070b9a415433889c10e2e1eac504442987a601d416d8c8d0f2e01fc1ec83d50b5218a431e86550efa176c7ee84290bea26fa2edca070bce27ea2d4c3d300ea0b6c33f8ec5076e1e5c03f83d907aa176c16983070b9a16a450343b7889a0f6422283d5076d176e1e98c8d0bb601d216dc0750f2e01fc1ec83d5140a3f742e682db05a60b7c32584290bea270c2edc3c90caa1ae203fc87f0d4a177c45e807510fe1e5c35285df0bba16e422683d3088a01fc2ed8c8d10f227144ff8fc70ce60c1c1e4821b0be607e4120407f80ea21fc3cb86a50bbe17742dc89fd141a270c2f08307139e01fc32482db1fa101fe03a844d087e0f4c2228651141e07e43c793970482284416f821b00fd1e5e226844524921eda324c649250610fc22286551ee517762ee87971419177e32588c10616270c2ef89548d4b21fc03a88c30de23e84167864b11821c1c35285d3118a177c3d5895d0c922592462c5d313fa192450787ad13e5174e2e985d912c1230e43f85f5117b17542e98a0c8beb0ebc03a88bd0be92306187864a8beb0f4c1eb8a0d0c5227fc31e8649191a323c2fa48bd80ea1ec445bc7b313e522c6379871720a922ae4e285d5137d0d4e1768352800f001c7e28a7a913300047ad48939402175c4e8488992f617544ba488386823a6a440c0d51c7921fe342887890f7028c5368d9690f30f4c1ea8ec50b7a3aea40bc97d12f61e944b947f787a60f5477985bd1df11fd61ec83d3003e004c8fd86d50b651f1628480868f6f0f541ec85c907a633046618cc50b7a19fc50240cb803e004c06547a38aae08123cbc5e312c11a9621f83d907a60f5c9ce85b32291192e226843f1f223f5436a864a859f0b3c3528fd48efb113421f83d9088a3c6438b8fb68e7f25543d3896287ef0fdc77f46298c52283c50687a713851ae635c89f513ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f611e819300fe0f641e9801f00260ac415c820a85630ac40658677030e09aa11ec075056e099411685d3047a064a15bc0cb089610fc7c085d685630ac433b819300fe0f641e9801f00260ae46bb42b18b820ada11ec49f0c5507d600f80130f4608320c9c0cb0cee0ac40fa930d032608f20fac2b104ca19dc03f807503ea1e9c3be824180ea0dec1db41f58562099433b807f00ea09040fa83b78dbe3ecc2624241889a007c12041f580ea01fc1e980071d86284c39a82b1019619dc0fa842907ea1cfc1e980130032021c1db43f5830e4b22158c26500ea0fd43cb83f504ca01d415886548c731ed43d98a0c856301d413283f50cee032c26286f30a960ac403f83d907ae01a43a586390f66267c33881eb12f6062c13c4671898a10fc1e98e9b065a26c48e084328c7301a403a84c50de61c5c82a86bd23ce265c4fa89870c72256c0f485ef168118e61e983d907aa3f742f0c9f10baa3b02262c4c513f21e6c4fa44c58f661e8450a43f584ca01fc03a83f50da613142e083010e16256c3d089668ba7099403a8fc912c21ed44ad45c18de2032c1ec83d709f30b3c3a544c587ea1b4c33b80cb0562162c132807f00ea0f4c26286b319021d8c1be887e898b1b4c37883d907a60f5c3a5905506021c7432381e91d360cb44d587a113690fd6158858b07ea131439682b7856e032a262c0cb089610fc281854c87eb0ac413280cb0cee01fc03a83d30f5a0fd47618735132e0f4c0f4818d1d35127e3d687ab13e50fd613280750f5a032c4ad82b7889610fc2eb42b184ca032c03f8075056e0fd436a82b087eb0f4c2d88a010f4e27fa15bc3d907a60adca00837793de1ecc4ff42b787b20f5c37886d513de1ed43d089fd0ba6280a158ca010f5a27ba132c07f07a60ac42d882b1019614c433b800700fe01d41ec83d707aa26fc132806909f2271c2a589bd13721b341bb89551fba3e044e089c511561e644e486f323ce1d2c4c085e1042e26448f688d1098a22a40f585c112da195c15b8fc104f240841fa4377800e26fc27c89c700fe0f4c1328ec300d20ac4065867707b20f5c24f837d06ee1d2c43f8c82893f001c33b80cb09f2271c2a589b90d9a26f415885310bc226440f48639138a17bc24f46398562001c27c89c7137a17844c881e904ca01fc226801f0da61d8c38e8257110627042ec8e928bc3001c03f80750dbe4c343b189c50e2e1e644e444f9800e01d427c85e08c530eac3368e7a89f3001c03f83d31d8601d439a82b1019619dc21f844509f225547e9824289f306341e98e9b261a07a44c842658cee001c03f8075138613e413289c689f311341ec801f07ae26f43ce87af1392271436983011f1a205a158c677003e0ac400984f91aee0cac00389bf019601fc225843f07a63b0c1bb8991041a1b3c1be8629138a175e38586d70a990dde1bd8377138e18b44b644f9800e01d427c89c70bae1782314c9bf03c20f6400f801307aa2644105932d1fba20c44e0887d0baa16042ce45d789f20ac4065844b087e007c009854d0dae4464385820a89f30ac406585310cee001c03f80750a9626f44dc84f913861e743d789c90602271227cc007137e078400f801309f227147e4943e89f31b34003807f00ea1e644e48717058e1d8c4e086df0baa264424fc4c523d90ac6065807f07b20f4c10c807f07a6112c21f83d91ece1532065c6770196113400382b109f2271a1b1c01f102d0ac603a807f07a63e2a132c075000e21ea120c3770fe9032e33b83d300ea01fc0658abf05620ddc1b2836304ca09021b1c49f00e9090603f86d500ea1eb41e98ec30e663a7c12089ef132e07a44ad4241889a0c3c12093cd1d510ac603a87ad089a007c15883630bae0c3c9e682508baf01fc36a807507a63b0c3998e9f12e6211c316887f12b90ac61e9807500fe2afc00f80130bae0ac46bb45d787a601d403f8abf089a007c00983630aae1fd4106436380ea1e9c3958007089a007c31483630ce1032e22680cb0cee13e603f876706fa007c08ec36904a9032e065811c86c70d8c12841e787b20f4c0f281e7134228041fbc6e30b690d8e226801f1abe1c8c12a411d8efa01d2065c6771042032c315811d06ee4c3208ec62b13420474385807f0daa28041e98013003a1b5c4ef83f7122622041b180d51cba164c72d43f787b20f4c1ea85090a023f744e889eb1412175c1fb411d934201fc36a8a010d9e0f4c4b281e91d3e047403a844b07a611144fb85010aee3a840df856c823b0f4c1eb8913110213e436b84e113d6033c08085030c720472440c91307a6004c00e89df06c6220236ac3d907a61b52315c07f07b20f4c15c801f00263e8410583d907a60f543858fdd0dae282431585090a02274444983f713d518ae4ef89a107a6004c00e891301f2035472140cb803e004c31580cb1f420832444ca0f0f6a27da315c67700fe0f641e988470c561b5636a85b4908f113400f930d0feb0d8412a462b904228044be800700fe01d422683d3003e26841a081eb1d463a6c315837f141e09441908b850fe9208633b807f089a007c3b386d30ec21c7440bc37d04a919de003807f00ea248433b8817126224a43d687a1126624d436987170ec1205e0038921102e01d233bc007124201d433b8931102f1ecc4944677800e248423a807f00ea0f641eb86f11252) (ReplayFast.packedGroup 6 0x3b603a812b0f4a113400f8019088a03b409d88c10d7224a41d081c101661594336828d04aa0dc42ef413b82da1ba403a88c10d72265c4948723074e0a4417881c50382357c333890b128a261c4f880ff015a0e5410b827c81db01d409587a502ae04ec1cd816d11821ae44cb835101da0b14842416d87360bfc1ab83c8827701d409587a51356055c21f807502561e94226801f088a0cfc2f98257073a129446086b9132e19b407693b90392539427f927a81db0bc41ea81c3013e242c07689e2825701fc0d0844d003e271450a83a102560bfc25288bd079104ae4cf81a1138a01fc50a83a100ea004c00c86b902560cac39b835106723f141e489311362258c18484331222021c0ba80731a2904ae0d089c5133e04ac09d89110b0e034449887f7007d04ee03a86b913ea06844e2807f142a0e84225843f0026007418481c3038a0f244a4814f1262154c050853d058a26c41c8813b0cea033c0b642c5889a007c162412b80ea06844e2807f142a1ae41d0844d003e20ac41f812b12220c240e181c507922524498831713620b1639183591abe0942095c07f142a0f5409580ff0202252404f89e8825720cc3ed882d00ea06844e2807f142a267c35c812b05de047a095c2ef05220f641ea806b00e6258c1838fc51fba281c12286ed0422086c40e898902560e3c498835b136101fe03a876d00fe230211ec44d08960b8c1cd82c480ff01d403f823d0f221e4c4f9423d941e1e744fb407f80fe08f42848503122613f44fb8fa113be27ac4d0855b02020354177887528aa222a11ec2cf00fe0c8c4e8407f859e01d43c989ef0e1e01d43c9807f0eda1bac003844b087e004c222801d0d8e0b6c2848503121613f47d089d50a9a278c2b5899701f2129c06a823d1cc6397c2b083f3128a070449442db80ea1e4c03f82db13aa1b5c1cc42db80ea1e4c00383dd139508f614885950b1a1a6c537407f8eda01fc03a41a180ea0ebc0d0876d00fd068603a879700ea0684167823c834301d411e82db142e0b1c50486ed1f42268414882ed0646274428189df03421c2c27e85090d3e27ac4898b850202262c8ef8389042e3cd20d0c9a11402007c009896504160682191cfa11402001c00f801308220f744ef86d70e16082c39642db80ea1eb41fa82db0f6e08f46af869f0e160c8a16dc3f505b601d43d6800707b20f543db8987013e0e244f186ef06ee155c7d0870b1fba27bc4cb86d713e20a4417689d5042e0f744e5850912160404954437780ea08f419187b685b70fd403a87ad0f6e08f44c3894505b60c8e19189ef059f0b3c2fa43238b16256c00f80131f420b1c1058997034227c216dc38900ea1eb400383d907aa155c7d0870b1fba27bc4cb86d713e20a4417689d50dda085c1ee89cb0a12242c7f080ff1e6d0b3e32182b683270f4c1eb86e509c1032e4cb80d713a9016e2b4899301a2241a003c075000e032c02d807f8f6e0b6a03ec2b113921e744e1405b80fa064c37883d907ae13e40c986d3059e016c0ab807f089610fc1e98013003a1d8c38e815301420c8c0268da702b635f2191ce531c6a057c6b4407d83261b4c167805b02ae01fc226843f07a6004c22287670ec20c8c03e42cf86ee064c02d81570026007413240cb83263e840c9805b02ae004c00e80cb04cb4ccc07d40cb800e0b3c1328991138e064c02d815700fe01d41ec83d307ae11d455f83811f1a1b5c4dc853f01950b3e0c986d3059e22c2132c19300b6055c03f844b087e0f4c009801d06ee0994283855501f610a402d815700260ddc00e819304ca141c07d843f089615541e989a113be035c72b853913ed0996132805b02ae0ddc009801d01e611d403f83d308533b0c02d834b07a610a477a426580b6055c1bb8013003a03cc003843f07a6244c4d080d10686394c1c08f9726f6419c13243779f42064a11ec49f1111064e03a83770f2e0ddc02d823d032601d211ec377098a170411e44c587ea0dde0038075138a176c00389c5098a067c45886db0dbe26fc1bb85ef0baa16a22e0c05b02ae004c00e85d70b81131603a80070863131421845db8bb6271a2ebc00700ea0a6436f88b10d4a0a6436f88b109890dde02d8157002600741bb85c181f613542e045d38de61c5c03490548b83016c0ab8013003a03ec36e800700fe01d43b08717098a1a921bbc05b000e01fc1e983d7047a264417886c506ee1d9c19591ed11a620b436488b713710dde03a800700b6067c35287170de6055c225843f20aa1b742a7423d80ea0f641e983d70f661ec411e86dd09c213144f986f30e2e01a47e7423d847a0dda214c05b02ae112c00e826502a64dec7cb437780b6055c21f83d3002601f403f876700b6055c15cc44b003a47fa132c3d302ae10fc009807c847b016c0ab8bea80fb028403e419382ae112c21f83d30026007426289f50de61c5c31c806920aa1b7436f854f01f627744cf85390197035c72b405b847a099403f807507b20f4c02d85ad0db61e5a02dc2b9047a064c1328075003e004c105805b0f660f641ea8fdd07a617841bb405b8572064c00f8013041a08f413280cb0cee01d4226843f0852152c1be84c513ea1c5c31c8d5f2382016a214c23d04ca0fd63cb8074876f0f641e9938c857301fc03a823d0cee09941208796856f0f641e982b885631c1c3da879f13f1)) (q (ReplayFast.packedGroup 6 0x3f4208dc05b0d12041c3e481ed078a0f043e08307087e111424e86870f1a0f641ea8fdd00d2113400f801302360bac0f9909729aa09449ed81f903ee10844f389ed121227a44c2870f028e23bc24f442187b20f5c37b86bb09ee1b9a0f9c05b0d0e041c18383c1078a0bac34483d900d20f4c00f83d70d4e1a7c2d68ae103e50fa62258445035215c20f9c05b0d12041c3e481ed078a1f0421f8445093a1e341ec83d51fba112c00f8013003200741f485590ad615c40e084f70142154c07a880f125224b449889250bd614dc2ea81f287d3016c08383c1078a1a1c18382eb02361f043e4843f088a127434483d907aa3f741eb83e9084213d41728fd08843279c4f689e313d226144f289430cb617542af8f0c87d3113400f8251088a006405a844b087e004c00e81c1266a02842a9892727b6531c40742eb889a007c00c84451cf60924059920b23660baa08dc05b0d12041c3e481ed078a0f043e083070d0e1134225801f00321114271856b023639ec12480b324160bae0d584a7274507b61ec83d30d7a1afc36385ad13fd046e2228019016a016c08387c1078a1f2418383d907aa3f74034842105d647ac386805b0f1a07b408d8a07142a27d44c4857d07d2127a175c05b020e1f041ec83d51fba1f241758421884224542ad890a88430ccc02d878d028e234446d8ff1114210844f889f9130e1c3c24f442180b61e342ad855d0afe253429e81c112690cce50a855b13e90bae222844b00b6041c3e084e30ad60f143448eb105d605d4770873b1da907b64878915121607b448842eb888a006405a844b00b6041c3e084e30ad61f24183878d07b20f547ee8069087e154c175811b121e24540f6890a8237040408d814685d727d4498853d1da9051e17e86fe8237234446d8ff11f0e2284273857d0d2627c44fc849f130d041e02d868707b20f547ee8069089a007c1eb801903a2073c0a387cb07ba1bcc1d68c150842041c2ac91b30ef239ec35d86bd023647749ec82508237016c3c6811b02020ccc17586ff11b6237445088550afa26f4214c819130d041e02d8687028e1f2c0e783dd0842445c083856486670bf417a89c485d7281c4e289b113120a4c10b8f6e82372414488890311fe0ccc296410780b61a241ec83d30d0e073c8e5869f0b5a445c37983d51fba01a410d86292022399c175811b020e24144888901270a240a08dc6cb0d7e267a083c1010892046c06783d307ae0a84035810709c214c402d878d085211d42bf89bc88eb040402d878d07a60f5c22482a1023601ac0678243020e07842708531085215fc4f889f513de265c2ea8daa8853016c3c6889f113a235441f86ff0851108602d878d1212278c4f489bb05ea1afc37f88d111b620fc450857d0ab2445c21089a8828f016c3448069089a112c1ec83d70de21ef415b814708e913162ad88a4828f0c3c37881cf03a201a422683d9003e004c1eb83a5028e131435d91dd0db24f642f38250898b0c3c21f8445093a112c21584fd048a15ac17284a7803211147c781bd043602d21fac3a31df5088621f8013038a02820f6c6bf00b61e341ec83d303da23cc46a86fb252a1754480890d03f61b8c2d941ed8e1e016c3c6822111f2127c47f83f503da195c484855b0ee1127e32d877288eb1c1451a444980b61e343fe8807107e237499b8429938a26c4210c713070e0ccc18a43f5843616121f9cfb907710f760d083d707aa044487684f48343068402d89c6875f016c03f8a168117004c00c87c501150e76039839d1f6203fc4a4439d9f62200c4884339927a0ce449d439b80e624320f3c1e103cd0b8628f82e084fb05a413e439588b617e21c8c6d10d910e061eb8448859b035c166437788b644821b8c4651d8d0d6e3729118847b147411e41ad805a06b21acc0311eed08863c98220832b11c40ca43578906511a19fc21b1de10c8e2318e8482ef11840bb43178da61ab2189c48d08410c261d093d680b71cac02d40a7883e029a177c45b0a69071e22a90e8825b04b40e342e18d62470a16dc0371e810b6622a920e85230184831427d88b64892132c4432315093e9338f54847b118c89d41ad84c250a209dc3cf277503b609793d080f321fc4ae895303d6253a02dc1a100ea112c21f80ed00b626f43d489c3022e04ec2a98fa100f104ee0768fa1034203b402d8075137a1ea44e18117132204ec03c4117859e26fc003850713720f7428489b680f3264403a87a913860b3c4df8007002600744828079137203e429b83dd01aa26dc27e8e5f137616544244079859e26fc1e983d70dae140c270870b136e033c4aa8079022d04ee0d0805b01da01d44de87a913860b3c4df86c700fe272416389c1089610fc2a6818d02ea141c36b85030866241438589b7134a0bbc4aa85e50672093a02dc0ed00fe112c1eb844507aa016c17082d907420e7c1cd823d077a27e44da894d0ae21b6427a89a313da0ce4a67405b81da0c2c1e48013003a506c09d8371094a09941b880ed06260d640b6807f089a007c12b826d035a0d741f9850900b6391a0d6c9350cda1a2a0b6c44b087e06342a9413b81da0b3c03f844d089610fc00f825502da0d6c16281f50aa624d44fc897f1346280c29e81eb1d1d04ae2258445035a4d2a076c07502561e940d080ed1379047e37482fd023e1ff47c38699106d) (ReplayFast.packedGroup 6 0x257c45486db0da61b7c468895d12c6254c2ea91ec8207195c38b86f307b20f5c03491e70cce1aec4a8895f0db61b4c10b895d23e6258a080c05b0192256c3cc831712c5032602d8075013f1f1ca0d407f93fe178c4fd405b80fe004c00c904d00b501de29d85331075016ea0d807f08960f6422283d5013e1a24342805b03420ebc9dc85c912ca0e8450487850d3e0e6450985e31a3201dc03989d1122613fc0e1856c813f506c03f8103013e040c08081e1283619e421f83d907a6004c1ea86870b62172406489fb023600dc08f8ee71a323ba403b822704b2097c05183b2823f08c468985bd1a39046e1e988791d81032608c80c91d8504662ca85991dcd040e08081e100fe0f4c02d81a1075e25940f383a112fa12944d081e90b622802080d41b00fe040402d83af12ca040c1638a090bb2178c50082cf1425040e080941b00fe06841d783a10de6016c4b28069003e006468c868b058e01cc336822b2372244a080d41b00fe040404fc11911ee25943c683d907a60f2c1ea86871dce3b347608d191dd2115c20a802b08f2180c4ab895b020612e428285031ece463404f896310b220d4299881e8233506c03f843f088a1a1c24e83d507b217244af83d30206140c7b389630baa2572081c95b07aa0f642e4895f12ca112c21f854d107a2562080c78d28360f641ea81030d0e17241ae81190f7a1f2415b85090a0613f408d89f11416270448789e705e601cc08084c4823710fc225854d07aa176496389d7140214dc4f7411987aa0f642e4844b087e0f4c08c85d90bc6284c4ff89f51ece27742a6883c82330f641e98a07141227c417d86bf0bde08d44fd88d3076e3d9c416899b13b229bc152835106a6243c49681c5138104160fc850e82071e34a0d867907b20f4c1ea86871dce3b347608d190b923ba4301841500e6040c504890f139a3fac1098509020a281a081d41b1a3201cc343878d087e111410a81030f92127408c8a1305f6046a081c2152836346403986870f1a10fc222849d020604644e38a1305e6046e53a870282330854225843f07aa041448889f5256e141414e41038f1a1ef4284891510462412013c02701e902160ff808481ff00c48a640d38d8a040a05ac3d907a616cc13a85ac813f0e6c4ae408587b20f4c1fb407fa836112c21f8019088a02141ae809f13d601fc0698a1301fe244c19f8505256e02d44c589f713be04640d081c3038a252c2b689330aba02b429c8e1a82331e343e089c705ee0e241f98b9681ff02141ae809f13d601fc0698a1308220f641ea8fdd1412006408080ff0342271c3c689f70232262c33686292366040408c898b07560bf422683d907a6007c3c591170d3e1c3412a89b3070e49a450086c10b0217540a3864f11a2236446d806b107e21f43ed8243106a0c5418c8b5103c2088c2ce411985fa1bb410b88191ede214c34888d5028d03fe03f8fc506560e843e08307010a0d7404f89eb01a6284c17e8101022a1bcc1ec83d51fba2824034844b00321114287816d01fe15642b6812b2366070416282e90c5224cc4d98211131612bc1c7811f134201ac7fe819281ff1f0417e81010dda0f4c1eb82c127723e5c34f866d136613844c58293071e033c10b8f3516a1034e28185090f7a277c48981a11f420e647e289a10d3e0cac06a82c10ab247da03fc085013e27ac1ae806907b20f5c50b807f0f1a034c4e3838d01fe284c37885030a121c144fb89df12261aec2ad81010e1a21d414d877481ff285c03f86f90f95034e0428a1700fe027c4f5835d07b20f547ee8a090896111418387c913ee15ac509855b01a6244c19f86871316196c77140d38ab601fc3c6810105fa034c150806b048a084410d857d1316227432d839681a704043fe88071f0e2374273868f028d027e1ae808509fe13f427b89131426277c17e80ff00d6027c460807526821f2c46d87db0e3604644a580d3038224ca04fc0ff00d602141ae84ff122613f450982fd09ee277c04f878d0f824d041ee88db263e252a04fc08506ba13f427f891309ee277c07f806b023626841ea81a1013e3f141b681c88237284c36182fd13ee035408c87ff100e20b446e82a7172e4c9c19588c11f8a271a07fc08506ba13f450984f713be1b0c27f891307aa090c0f0811b134203541a6810301fe1e34460809f1295046e08382430b8e1bdc226801f03ee423410d8250820f0b54172824482070bc493c9294810b10fc222849d00b61a1c34483d907aa3f742258107061a142419f808503da171c12181e1256e13fc282812f02361f2c081832b044207cc50389f5053b20f44ee41f383e60e2c29681bf1271088611683d50b5226f441e89b88207112c21f8013088a007408181bf01420884490880f02a648a488b422183e624c41a5803e83e7016c3c682f70dfe236c46e88a110aa206402d878d130e260c48d853f0afd040e22584450ada445c3c5869f057607cc08189bb13d208844ca41f3927e24e44a483390a59040e02d878d02060a742ae857d03e6227c4ee89b911aa0bdc37f429d937a27d44cb8221868a0e2a0f9c05b0f1a21d44428887105a227c2be89bd06a6265a08dc05b0f1a112c00e87c1078a070c0e28221029e203c49a8925122e0a744934107820e046c21f8445093a0c1c0f941f987ae0f5408884f483e7113400f82570436))) (q (q (ReplayFast.packedGroup 6 0x28544d882ed065a479486994b280ff0bdc360807f1416266c4d7832d23ca3ad4181885280ff0bdc0a388d311ba20b442a8139131e4b04067807f0e52269c537890282730e1c1dc40d780fa01d402d87b90f86009c00383d907aa27144e480d706fa191413c81e1038226fc0e18fdd104e27044c888ab2322234446988a9107e20b42d792c11302033c1248197134a04e41c987150631070e00389bf03c201d402d87c3138a113400f801306d6082c4aa82c911760bec9a28257120a23644418073104a47f44e041c180b60f641e981a18db649a206bc02700b6113400f811d00fa01d4344807d00ea035c02d844d003e0b2412a40d7800e25b402d801f00261b6c36f87510e9a26fc4c8820d1aae07ac6c4407d804e001c02d844d003e1e3403e8431023e03ec06b4193889a007c02d80070862035c08fc65505bd01f63c68027000e016c226843f0da601f47c0855703061c5c3b08fd90ec901f602d86d30f1a001c0cf88b103060b3c03e40fb86fa3eea03ec05b0da6001c08d878d004e004c00c80fb137a25544df811f00fa241404381931f4201cc4c881e91a1503ee36983d907ae067c35d871d0f1a0ac40c980fb1f764c3401f8647068210044b54193859e3e0400f801323f635dc7dd418380fa0ac44de416d83f227a20a9c6890591053e0fc89a8826b15640fc809e82571be4003805b0862054c45887af0f6604d2081c645283503ee226836281af479c1284027800e0744003805b00260074013832b02061b743a886d30dbe01d407d812b029e24844dc80d71321053e009801d01f61ecc4ee8931133e035e29c80d71c8d04ae003843100b626f449489d513ea265c17b87b1072227cc41691e710a20ec44c34103804e10fc2228103029e01d40958153800e26f402d843113ea22c43d8806913e5053e00389bd0656016c1ec83d307ae1e343aa80cb0e8a22c437a86f113f227c44fa838d05ee0ed442988d5028e16b44f741478d82175437e4103804e001c02d844b07b20f5c22283d50206047c065874511621bdc37a9425204e027c4e08687198e332c2de8ccc823f001c02d8075023e10c44e288b10f5e04d603489c2823f10fc222812a820710fc222810300ea047c095c5090939047e003805b0c72174c218411b8de21bcc2184103804e016c21f83d907a60f5c222875501961d14173849d0b5a0ae477886f10dea31d464d8c511952058419e40cb80d2506a013c44b003a009c0a78153000e016c21f8445026a06a40d2812f026e07e42f6941b093a14142848103023626f44cb80cb0686047c675411b800e016c08d89b9132214e406b811f19e1046e095811b0f6601d208dc78d0f721a2416486bd023627844d182cd13d904ae4ee899f059a27a208dc2f70dfe236c46e88a110aa15f42bf91e50ab614e41a18ba08207001c02d8921125224c448e89270f664a5403a87b911b624d4450855b0af9009e5a28026813f26ec2ad89c8804f016c00381cd22a6247c003892100b600fc196812f026e17b448e4007889a007c3418103000e016c08d89d5004e278404f83c7061601d43cc89dc804f009c08d8beb00b61eec1848cbd0ecd046e08d805b004e04ac04fc09f079104ae009801d2151046e01383d307ae016c36e84e11f7e10fc00980a1089a0f64222941b00d21f1c44c83c905ae3c642ee41018da622c2074c84304a9022e074807e804f016c1ba8007087e004c01380a3030640a403f808b13c2506c3dd8fba81172754222808b0f8e426a045c0751f761e744ed407f8dba0322013d41b00b61f1c03a81c1038a0dd400380270d7a1b7436d86d313aa241c4eb89dd0f3227848f38fc51306256410985ef0739009e02d87c700ea01a40e081c506ea001c00988b100fe3efc06489d513c21e644ee8f81059e022c013864520d9009e4ea807513c21e644ee807903ea009a064c3d307ae152c2704027889611142b889d5120e25044f089590abe009a03fc05b0f8e0dd4226801f02de061c0a3402780e63432003c05b003e032411680070dbe0dbc7df929305fe009c0c3941b0f8e3eec3b3864101f9009e02d80071f7e12e4009801d004d001e003805b28361f1c00984b9003a01fc07d8beb09660324116801f02360dcc080411b845a016c00f80131f76040610281011c75001e02d941b0f8e001c260805b28361f1c25c807f17d612cc064822d003e004c0958fbb0235051e7dd945c825708b400f801306e6046e10281011d1d032e065892880ff016c04f81c52836016c1ba843f0026070403f80a320523eea03fc0070236506c09584c1088a006405980c9045a004c043806900b60dd421f849d028e001c1ba8157089a10fc1ec83d300260064222801d07aa177c0b68cd518763c6466d831719b2087c2c8821900fd05b6208844d087e0f642228459007e34546208f191a363464130859101fd051e0348013003200741ea80731202177c0a380bb062e37ec10f89110bc6243a0a3c22d089a10fc1ec83d3003e004c222926518a2366c1b5820b1e3216b2095c445003202cc064822d0026021c674811f8be2359208dc4b9002600740e280f8820308b400f8013040a0f641e980790db616d4320899d03ca25e2064c0c902021e3402d844d003e18f4183820882070d7c02d410180b60f641eb810112ce1bcc38b8309283601a433381030d76) (ReplayFast.packedGroup 6 0x2b602d80270e861d3c1ec83d701961aea042c007004e016c2a581d080fb016c01387430e9e1d5c1ec83d705321aec16b85ed00fa1354930407d889610fc45d8fc2804f016c21f8013004e0284051837d00fa0a6436f88bb0386209c45880d3015a035c16480c9010a24544f0896705ea01cc1dc837910a6033c46a826b172e2852042c0ad00fa0a6402d86df1162004c21f8027014602841be80d301ae0b2406480851176209c05a890b12b626ac4f7807301ce0b0c2bd40b580b6004c21f8027014602841be807d0dbe034c05680d7053222c416480c9010a22ec41381c301aa0bd405a8139134e275c4ac823f01cd035648188fb05e60ee44278ff126224c5447c85590ab607e448440b580b6004c21f8027014602841be807d0dbe034c05680d7053222c416480c905ea04e45cb80d500e6039c1bc80b51361035602d807d087e004c01380a10146209c1be80d512c5039e17a83d707aa01cc1dc837910a6213c06788011fe217b413582a1262a0b5412589e8815b034c02d807d05321b7c458843f0026009c05088bb000e028c41381c306fa26f40568905137225544e489a505f2039c47988d510022e5c99e89c5016b033c135407d8026009c79c800700fa016c009843f004e028c050837d01d2272405a876681d3001c009843f004e028c02d876d01e219140c1807501d21f32078c00700fa02b44d28991137a016c009843f004e028c050837d0ece1e3407388f311aa016c009843f004e028c050837d252a03544e240e78e2a0e4c3b693110eea04d449f40ad800e26f402d8013087e009c05180a106fa113422583d30032111438e88430492039c059893f130226fc0568171086627242b890511e72157c7048e270b3237aa03ec05b002610fc01380a301420df403e899705da034c03a941b06621ee44fa89f90d8a1bfc46888dd107e215407889ab049210a2078c32d2965034e02d8013087e009c05180a10f1a03ec0cf807880fb016c009843f004e028c050837d00fa1e343d087b30f6a03ec508945b141901f602d807500fa02d63dc941a80fb009c02d807d01a61a7c386871d019203a450c807f016a234446e8ff110aa0ed4078832d13461dd498885590ab624ec0fc899481e326d43ba85590abe156c0a7893c81d3016c009843f004e028c050837d01ab0cc4a0d40b58dfe4a5436080b51331034e03e80d700b6004c21f8027014602841be887301ce1da435e86d31432034c12480c90772214c46a86ff00fd034e50c8013003a03e41e980d310a620bc46a86ff13ba267c4ff891101aa29bc72185991c99034e1dc8819071a263203fc99f00fe26c203ec0d701a601f206bc05b002610fc01381030145034ea0d805b002610fc01380a301420df419880d301ae01fc4cf40d78e3a032417b83f30115034e02d8013087e009c05180a106fa0cc438e89b1131e26d417b8139252901f602d8013087e009c05180a106fa112c00c84450ed21b4c03e899f142a01fc4d88843049202cc2b88949131202b42af8df880ff0bb450a832d23ca213c7f8931526221564199816d129101f635e82f70dfe237442a807d01920ee203ec2f700b610fc009802701421bfc46e88551032028c42182491e2a24e203cc00700b6060c080811e804f506c03e8075004e016c22683d9003e0f543e187b901ae01fc03c8fdd01a603a412a408b81164a5437f86c3132503a6003805b08960f5c00c844510860da40e78571007e022c08481550682267c4d189931276054c4ca40d3800e016c36f837b11764cec0e181cf03f6210c064803f01a626c44d689af05ee0fcc0a340d3865e0eec4bd896f05ea0fcc9a040c9871a0e1c4da407980fe016c0138007089a007c03c88bb01d2073a03cc07f00b60f641e9801f0026081406480790db60682064c02700fa035c03f80c901a6007c009820500ea016c3dc87c3000e11341eb8019088a04740cb810507d21a7c3a680f123ba073c1288883021205546ab8d8882ab25ec4bf896f126e25c40a9c2f70241047600f844d02390416013807d01ae01fc06480d300ea016c3dc87c3032e0fa40a980f1804e065c225801d0e5204140aa40d38026007434640c9803e004c102807500b61ee43e180070dba032404580cf030a05bc0e7915301e2070403c80d313fe25ec50a86cf06822df20e0c3d907a6068632085b481e3263c200803e80ff016c1ec83d30342016c013837d0c8a09e40f080d700fa01d43dc87c3089a007c009807f06d6082c16488bb04ae220c0e180f113fe281c50a8963122208542ec838d00e608e2078c2f703ca070446c8139104a282c4b380f11229079617b8a0312ba275c09c8dc0838703bc06441c1a68a051c4af4139871a0fca03fc05b004e0df4322827903c2035c03e80750f721f0c1ec83d51fba209c03f89f513f227bc4cb89f105ee17540a38fab11a20cb445489ab0b5e09244c3407f80b6209c1ec83d51fba009c1be864504f2078406b807d00ea1ee43e180070896111403f871d23ba0b241248f71039e15c435e8a7b027226245038a151292196c2af8ee28273006422283d7089615c408482f70dfe234446e8ff110aa070409c8819131904e617b838d0ab604e43bb89d90cb6260a0e0c819130904e62ad81210eee251c32d893880ff04e417b807f133226b4501832d23ca3e649964139933e)) (q (ReplayFast.packedGroup 6 0xbe634a81bc85ef09f4448911a85eb05bc0e442f385a60a320d1cf6d03450bc6351938685db125408d405980360162160c4c10582446a12dc45d04b50bae76e87830e4203c2171d1172646347a12dc02f04b631a216fc187229e04bc15682a082e705cca3142d18c2a09a432842cf9e2e0b361fa8e7a85931e243c182d10d3e3f52116c4eb054d07b6691822c81a711bc0694117822e07b2064c45b0191021628e8084819b11e406641c7812e071a153c493054d01660078058853b116414e41f788ba07da06ac44f01a902262328088828f187c0a342118b420842163c46f1e31094ea258252814f120c05342c58dde231a161d40325ad00de01b92628583116c31141c7879a071a15dc7a5075107c604a81f08573106488f42b788ba3a62085c10b037903a622a80e885630b5c1738244854f06c42b64215842a490a02cc4b5022500ce02c82a700662f22153cbe917ce1e3c5f24113822613d2093c48d00ba0a442118313024d0a9624683130f9e0a92103cfa10e16081a152d16723320ba2009c5c7060e004a150c1c907a20742149c3ad01150836149820c853b00c4630429b98520a666168c2b158d0a5e26d80f6852b011c06290cf21010a4e39e803318421e545e642918dee103a106c2911d71041e0ec82690419004e08382451e36004a148c29105262e8c1a08bce85270d3c1a48b9a85232d345c1834516b509ae0d987810add095e0c29382849700441f6424982d2514a070c455213a2244070424789821c02120c167041508fe6f1823b84b600fa0edc25b03b5048e02382af030a048c920420b8aee145c260803505b105663af815883b7165407fc45901fd051e1368146825704ac143885720ee10cc82441bf844600fa0a9c27b1e9d04ae307907704da005c0a940e5834a02b205ac0b50ec9038e0ed804705225024105812b01c603940df42398982104c22a921d223508b6675816b19e108ae130803e8443058467e40b9826602e210fc2af030a490a10cc4df22e5085e0c9865307461d641468e7b05a603f210ac00f24ed084e91c8866834f184c0d342118c224ed2107c6b522f50826291811a83cf11bc26a817b03cd07fe0c687dc83fb484c01f4129826e04a40fe41fb834a13a20fcc175284642120fbc16b28a507d630b87dc83e7186c08240d38c2a322c06941ed8922046c30d80d483d71254144828b23724aba0f4c1890391079e7f381e5a81a40149e241c384de185479d93aa838305c481541bfa7ce41c2065c4910195068e0d19080834312440d041a78a4e03c20d0c5270c3203c20c9c61504da51420c1c589214905b637686ef07f10556248924b204d054e1438250829f025c8d5414786420952003c0070eb504e60038246826b001c2e8410b800e042a099c00728c1044e00381128257001c0994121800e0efa08fc0071095047600392968237001c8294117800e3cfa084c0070e31041600391d48207001c8d04101800e404a07dc0070cc903c600384508043001c01040e9a43a0f7a073c27b21b50386260854281af1cec1a340d5997e0952069c6150961032e3bd8402819305ac10740b58d4614ba056c16f269d028614a82970fa1027e291936a8117001c85094dd0f0d021e2308425247d02160038463090a1144835902704c901fe22f935080fb120c230841b0816530c204407980a6105c28b91b0804f009c76f405b883e49f2013c2311d21007e745801d84ba00fa00cc6f70a15004e10d8672800f001c02d8079002601d4a0d87c3138a001c03c801300ea01f44c886c505e2016c01387430e9e26f429883d907ae01a43dc86bb0dee027c0d34013800e01e4013805b07b20f5c3c6811b283601a43a580130862271438b88b123ce3eb436e86df130226fc4dc8991003225542f781e91679006603c80070f1a016ca0d8069002610c445883d9004e046c1eb874b0e2e3eb44df86df132227148f38981137a14c41ea8fdd138222ac10b91ed11a2236c45488a123e6195c7e085590af1004ea0d878d00b61b4c009800700f204ac4e28027089610fc897854e8027001c03c805b1f02255408b890500e6004c00c808700fe0adc4df8027003e00742a58fa11372264410580f919cd01fe013800700b6113421f83d9088a1d4c03a811b01963c6203cc027000e016c226844b087e0f6400983d7088a01fc08d80850656067c03c8f19011602842a786dd11621aec218871d06b63e0415b906d066d022e013801320520f642268027000e01fc08d8445087e016c042819f1e3201e4195878d003e0074056808b0862479c12b8f97297e10ca045c05b003e004c7c0808a815b0f642268027000e01fc08d8445087e016c042819f1e320cac3c683d704f202b40c983350da60c0435d86470e3a0d044b540ada61a0902045c2b7287d021603f80070236009c02d83d907ae032c3a5803e80ff009c02d843f07b2004c1eb80750eae1d3c3a1807d019622c435d807f0a96028401f844b088a409c37886f70a62021405683430116315c26a816518dd02b6498891d126a249c17b86c50ab6069a045c9a30ab62652042c997068624a203fc02717d601d4042807d0dee1bc4379807f132e27544fc89e313ea0bb409081bf128901fe03a808500fa009c298805b00fe0bdc070808a80ff1bcc37882e3003a01fc421922f04750216056808524c1) (ReplayFast.packedGroup 6 0x392c7a588610ae60fcc804903f208200fc03a8e3b0cf2099a013c487082a14c4015805100d605146ce8edf1e96164443088630ae61f5c3f1818b20be40a482090ef21ae080433c82591d22090c013830b215e0de4598807b0bfe1c4415d414588c6121c20a8457005605140c59041115a43bc86b867900ea0964a1783e310c215cc1858735032b065401f41458056067c22b83cd00a202546288d9f1e9621643f88f2f030235e405f851b033a502c3e8814517de18040e98311080d06062318487231247041ec8109030101760008d110002017468d41f39482056c1f98eb48303185c7e7405d80020174689818103e600040fa8ce908f6026468a85c31a32104c2c88c39056e18940e383b6830307cc000805d033e344c04c8ce91a2e0a44620848708c634649ad885910c63cbc3f7914305fa33f40c0803e83e7000402e8d13000233a415080fb08ce00040f98d151a32104c2c888a7223601d443087330d0215cc19c86310c0218940c9815d19f907ce07d81f30543000402e8d1305420b5e0008ce8854303ec00082a105ad0cce1ca83f31d710b5e01a8467090e345c68a84c1115a0ccc1f442a181f600d4233848708ae0ccc250849d115a19e4034811b207e065429085b1285e062c87783e304b2218442c857310ca0c2c91b872b0b72154480585051f9e0b5c150433388ce41d2058c519016107d6243813588c60d8a082c471031604d40fa8104850b3b0403a84cd207e3a920c0c3d9030207d202ec285000219240008d1b050a4de4000805d19d250bc04c8d0b04be3f941fb410d82ce043207dc00119a10176142805d0c92346c20f8ce90666437c68c859101f634547f2822b260619a43e940fb88c6126c947851d01f50cce67480991a2e4de4148cd150b863464086c51708b20f342c883331fca427431383f110b101769bb84f3091a0174148803d033e0432142c0011e9a3342093d0df100a5362086c1270c360a14086901e88431ee42b5440f8d5e1c5c26e40b582de061405a44039866366a200c0bb04410fe66cf85951b110fde8008d9a87e7119c138410588e204121f4c0750e6610b212bc00d002a095c8b340c99e8e03221efc25921b90aae0c282aa856f08ac15b803e87bb1ccc340862e87b3148c07843d788c64be2104c463090e0822102cefb1e2e0764102810a87974d74161cb4f25fd069e2428465034e1854161838107964eda0c9c48503250f5674388971d0501fe794807e8433514410c8ed286c33cbc1b043d38b56182a1e8c48502050f2e23084850702020a0e1c8592575029613b84650c2a09bc79d8f55014a4d7412a8171169e425c9cb81c287934014150410b8c2a09a477d8f1703b245841d1810a878f015426c425d8b32467412e93c087831854081819303dd0efe28c805523610e3e014838e815b529c056403788ae00da19acba90669029ea4680a683df09a40f7412b8d0a04aa0b9c52b02e508b6292822c841b1f2c1064237879a08da071c6a901c5068e0b781a2814f11c405343bb82121d821dccfc10f061c842a642ef879a00bc301825f0b320bba0cdce4903363b821dbd42319f90ed6232868926ad0ec605d8d12875f1a2425143a98fe6219c6f043a188aa43ea1a2c45d1c0d0bf622f82fc84c3098498342ad9d7a3b6401f834505590e7e12c80a4872f0e5c2b6430985d62fa20e6d4350c960c240e6439d817e056c2c7915911450e6e2c883cd0c06115c7a5886110b215cc40f94330a2a50e21bcc45706f10e5e325856a823b121408e43938d1253241c8c44720810e3e118859300f61f842ff42cf859e47421b0c25522160082102c361059a08121c6c47107190d1601f834500e90e36291838c869b09742608169069907ce23881f2871b05fc2a9434389a64eca133c25d0685045e0ec8267022d0dfe74685931d990c960a3832104a60774881837e85e7186c96741938a5203c207ec1d904d2185423781930ca61d6407e410b85e644fa07ac1871efe1354097940f008e03d40e488e500360e7c08540ad834a02b486a816f064a111ca45412d81660034096438b84da185400b806704aa457c9ae41c388e6070a1c4cefb1e2e04041d1912a870f011c8b8410784d23bec78b9171020e17dc1d1908c86f7057c67e42ad84ba4e42090c0471e2e041c1568120861750bc318413588e2062c83394d10dba14742488105204e0c2c09a437984620974151803686eb06548fc436d84b240d217ec26105f90dae05f819d027e226c2b343638a3a046a1afc18d0f7d00662cf85a509a211ac00c91d323050d7609b904486b714c41658e3086a7524c01f43418b4a167c00884b706810d3e392834e86a3077c128434f8e4e03c21a6c73b08aa16648ce834d10c210e47ed434d88aa48748ce434b9eaa0d2612c8346821b235c192810c868b1cd439b8ed885df0bbc8ce43438b3250c201bc599006d0d060a386ba83f31a7435584e124c106a60d48d03064a07e219fc61504da458219ed26f0fa50ce622b92ad21390cde25c829c85bf0b7ca074335831a148c18f81732572187413243338b22091a198c3c5007d0cbe78b832d87ea4bfa18cc3c3077a0ba218bcf610cc50c562c880fe861743dc83242b38c3649c4470429785660a5a183c5190a2e3a02181c2cf22e10c060be803e85fb00b4a1342fb8cf64172093d287024d)))) (q (q (q (ReplayFast.packedGroup 6 0x7c000801b1ffd001e26a80b108c6001c0bd808f03c9001e0978bf5000d006e1d88487025e026423d8055260a02ec1fb84a30942346420884430b224d6c15b8859030a1fc443281c9246e06642dc91a9015d004e00d80a1197a03040098001003e485c13c8243076616c406585e91601032e92292728183004c00f801b0162000490b8487025e061414b80c10d0e16c46688d970766090c5ae8d9b1b32290459884150a7a2c6c59f84990775030600f812f030a0a5c009801b0162485c2d88d9700020ecc121848716ba366c5208b310a7a2cfc30d840f24321d82009c01b003e04bc00986850d0e030420f84ef26b2437c44a85111036136c7d38fa122d1030600986870d0a007c00d80b1236a000490b80cb19a2365c92f81e10ab202541e68d9b0056366422a847b082a36846278c4b1b3e100c6bc805d0876164428c885901d2219440f84bf097643f410e86050c0e16fc16281d50181032e0098069003e485c091942d18a20f0c19e4013803e011c00d8001242e04bc0aa8013083e13bc9ac831321be3ccc44a826b0a22136c7d3812504ae5084182830f20da41fa009ccbd003e011c00d8001242e04946cb91b5242e121c00980fb1b321054159827b26ae017442d83a88163061c26a8322802705548b28001090e04bc0c280b1052e419415791d120fa1f4c247801301961d841c2401b803e006c65e92171b41006e00f92171b2e006c3108001003e485c06f8279248a16c41218b5d07662c0206fc01b0c42000400f9217025e001c07d8d9d020a107c90b86211b36367c01f84190e764c0c34380de820b007c90b86211b32366c23f8047024a017442c885f10ca3d1410e85b9020a1a1c0a2807509720ddc8608402820b1fc400f921718a2186c243867304f60a045a18bef034606746bc40fba42e03ea003c487030e453c26a8463286e0ad400390090ec5037e3b380750aee2f9a00dc01f242e365c00f81850c42000490b812f003616c40478d9b0c422d741218cd11b3a0d545208b310a7248640a2408f830a04bc8a784d5011e50349358fa10a3e143c2898111083e13d200dc01f030a000409780a902f2048c10f801b053e1f4c8e882f905020ac418c81ca81b304bc10f829f002a048c1578179030a0a5c0008487083e1f3c20683131f4e0c6410a81cb200a0912058c4d50479028624880b080df0f3422a90d080bb36847a58d9e804f34042098d04803f32f40138ec300ba02ec02e8027003e067c0358d970142119c4568ec11d7a01d439983f300de1d9c1218e8b0b62037a050c491040101be9788116803f009c72180271d7e017405d802700de028423388ad1c7e0fcc81f801f1d7a00fc0b482848143009c6cb406f80ba009c0358d970316471c12185b107e608247608e8b007e164c11892571481009e0138e4d00de009c02e80bb0142121c01581051b423d3476c8ecf0982446c42c885f10ca1fe487e84e3245239dc05f815d1012088c06c81991d6a04540f44105890e14748138da1296201a408240a18822106497480bb1ba101be0138e4d004e017403780bb1b4101be770847f08ce22b401583cd00a2195c04a8f4d00de049c76c84c108aa446c42c886501420fc47738ecf195e01d487e821d085a13942dd87110e621832093d1c70b623b9c2338487094201ac8e38243031601a46588e950302046411881f31ced01be20c84151e15009e013806f00ba02ec22b8d6508ce52c40d088ad0cf201a46368e4b00ea04147a585911c8e2184399857307ba18c4300825903260fcca5d406f80ba02ec03740b1883e13bc093406f804e124402e81350a6201bc20f84ef21be225418986590f9e3d3413585b901623d2c2c88419033e21848b391b90fae1adc286851129c61be43848305163617ec8b482310d02364a058c5311b0a316428c815d22ce46e435b850d0a22538c38483051ba645a43998b5d048d01be0588f4b0b221064430857302e6119ca5888a70cf201d41608733007e01bc31841739e96216443284190922366487e84e3245235e41ad8519101208e40cc91af087502c624881d32236216442f88651e8a367c23388a70982115c766807521fa1ccc2719229016239d209ac49103ae10640cf8135296219e43438173040314748138104826b124409a8d9a83af367ca5880691dae32a408241d3882210549748dbe80f71ccc34083dd211218c2013c07b1c9201ec013805d0176391c2438d651c96119c7a58591115a1284430885f00ea19e42b98f450e660ddc3188157073d01ee02e80bb00f6009c76a8d9d08ce121c24e84a1082219e476f859105820fcc758407b80ba02ec013807b03a613042338487115a1274208911b10be3d141ca807483a7119c24388ad0942127433c841102e70fcc81f82ad1d1d01ee013805d1b3605cc343807a82e713040a2c02b1b3e01d421d8419085901ee02e80271b36145c260847f08ae01ac04a8d9f1e96164420c885f046e0bdc03d8f450c0200fc6bc839525720c7c03a83b3048616c40b983c516362c9c45b81d680f70674404402780ba02ec0134037863208aa013c05d004e00dc6b28f4d1c8900de03d8463090e01440358f4d0316417c8149041115a43bc82b8ecd0822080433c807504b23a34121837f046200dc9c88a41166203443d2838e80f74de46cc402780ba121c23180271aca) (ReplayFast.packedGroup 6 0x20e08581350192049c24280a10a62001c20c81211b32107c27790df112a03a42c1800d0d5e020c6b292a309822f5c08b83f88107049c0648135000e02840908d99083e067c041412180a2121422a80070152521487d809f1b4236240908d64822f03242c88007024e00ac09a84191b42115405080a9022e0f8442c886525c6366420f832f21bd045e0648591000e36842c584c11aca02840548116826b0284098c0071b45049e0008125800e3342090c465021903260bb80c88217001c6cf40c98192119c07740c9819203be0038d968193000405092e91e9a104404680bb1d86032473685191d8a116c04a8ebb01974d7c76040c988b602546988cff1a520efc69640bb84ea0292046c17124620702036c41f21bd001e05d800705ae0234232929d0192023400080cb08ca12140368657015204340008d130002346402a806d00020fec68540c980920004688408d817600040038ce900920004065848500da195c688819f1a320324689841f09de03a43578083900a019a036c0a100d9019e20f889500ce12143e784ef091615ac1d68785284223c480e406d800202ec68e405989de04bc28894b9112a0194033806d22d206cc07793dd1f4100ee098803b09aa020c02c808d1f124b543508f0e80b3135408e808300b100f601e802103b2042c19f8d5c821b0b3c1e040219e2e07641fa8021044a0a32065c0bb021a344c0658d1b0223119494e40cb800e33a40658111021a02a407a80310c42195c6898d15025e4c0c33c905d007e061490c868a821b0434088c11100923442086c0cb021a3464064c0c91a3504360868d111a32044402a80cb07f64b4c209886710b60d642c586570152342c08bc047060504460038ce8821b001c0248ce8819702ec065410788c6532a082c46524f503ee20f8895001a437c27784830f9e4094074942125463e7494240e9a30a102a016c4250059036621294e081071a241c891ac809719f485e40078176001a016c04b07a6132c85140078002032c0418007005a01d421283ae810703a432b800701b200b423280cf0f1a03ec13d949b1e2e310401f8d131a1610941518d190b7a020c68b825b0ede3454268869707724b448a28ba68107109430a8465010503ee06c803f01d2195c0168615000e0364232819f1882344c2128d190b7a03ec68b8083890a0e040d3808309ae1a5a07dc02d000e03ec21e8d0b0902096c3b78d150cc640f445c8cfd1016450a07dc67f1a3103a60408007800e192206cc0070c9200b42328099014205642128c4101d21a5c1fb83af03c605dc94e8d1d1a32345c689807501b24c8c7a880eb8b7a1dbc2bb8c1e81d300b405480cf014210f42128c4101cf525c13686150996036407391052306402c0ef82c281cf09b430a84d70e92051c19281dd084e0af206fc46b07da0d041f540d984da1854235935d04a6092a016c0a1005a000468e402d805a03060008d1a805b001c0008d11084a00b40608d1480ff123c1e9402d800e00b468d845f1a2240f4856804d00fd03060038d1101b208ac12f80eb1882030468540d98162180c0b3845d005a22d42c5860b00ff342c03f8d188197028468e40c18c16012c24785a3220a428a003c0010196001c232929d1a26104c68c40078002001c68a80cb08ca030488d8859253a219468992e31a31027e96984130425001e0658465000231040cf80c108b20f6c00383cd0152036494e8d13248e037c0738cfd0a4605d404f91892992073425c84d309921d1c03a81a90d76345c3b780e914ca0a74322922a81d3077c12c823b26ba342c196821081cf00b405f8615023a345c8ab851b1e5a096407340df88ca31040cf9381294a1d7c909818d0fba345ca1a8cfd07261abc28a880500ea1e0c1b5850305310366026816503f9032e00080c11a36032c115803f02ca394468c40cb8002346c0658d151a3203043018001090211641e680950b22043484e8d1710b2439c1db40cb818200049bc8d131a3203261e3935a818300041ed80071a3902c633d8d18805f00bc03f408f82d6023a03fc25f0b2601fc04e408f8192098200fc0470242017c0834013a886004c047801e81430544003401f8c36007a04dc25f1a15023e79581df21c9007e128902d04f20c8418f90a68037186c92c94d3203d004ea21861b21461a5c0088c2705e2094481694070a5d001e003801b0026007c8648648800f006c050800680db4654023812509de04bca5c90df112a1444a1084db1f4e095c8068709060a41b41034007802602ec00f801b083e3ccc8648d1b003e004c00d806d0152107c7998007219202641fb84011dca4c0c68b8d1900ea19e42c884cd04be08ac06c8d0a80db107c79990c91a36107c24687cf219204bc0b7938f011e01b415282d5052a3b948038d0b00ea0f0c12f803f28ae345a036c069285601b2047c48d083e1f3c04790c92001023e5d481808037004c0478013003600041d8401b80361a140098099003e02a43438001000e026c8da80bb07ee10047ff80751a3233f439984130b22146418a80e9056e097c25c93df1a15026e0548685000e00043438679013202ec1fb8fff00ea345c68c859126b61ccc430885f0ae63d14318809b06ed01662158131007613549fd93011f42016407c40afa29e503c15782de803732f4009801b011f0004324401b8026)) (q (ReplayFast.packedGroup 6 0xa4028809101423bb4761841501f6111c8f784b91dce046432640fb80a2024476180a11dda00cc84d8679239e3b9a05fc17f2611014600380511b4102ae000806707ed014600380ab1b3a00cc0008cd1005201440508da30902019c6cd819f18a211946cf80bf03fe0564a5292130d6a1a843578d97097235e42ca8419033a0f941368153022d02fe0038d9f000200cc0f08243076602ac6ce8cd100ce366c0508da308ca02a40f3803f1aca0a8c05f8d7923121d4c7e082bf00ea1dbc58440bf800e019c6cd80a11b46146c05f815b033a04fc9bc880d1b3221a444b40ab800e019c08e8d9a806700cc05540a785c20e0201ec0a70077120c20f87ce806740fc0038da1000e00cc0338d9a806700cc05080a9085600ec01e403380660492077c6b50d42168413940338142001c0198da281a73f3c42040338066042a01cc4650c2a09a47bd8efb03b2085a019c0a100ce02a408e861504d23dec77d9221222e0e8c19782cd051a084417282e705a6089401080fd06ae169c89290a51faa040401c84970c8242444208205097213247e78023040613d424783270a224f2c10681bd022a034c2de841717f22b9c019833b17ed034e0038dbd1b5235ac1ce8d7e807309a491086151ef63bec1d1828d05ce0b3416980fd224a076423280d305a2041c01c820481cf028406bc51d08ce121493d94b10316534483384f70a0a4b9c1cb40ab8156001c6c440ab814a3a52041c0671d1d01e634594b080ef180c33d80cc80e305f467e406780ce00047a680e701ae02ac077807900e23b3c0288067242e393404f8ec280e3019c7a680a108ce14c40229493084a0fbc0f191631d6a162c968867900e23b3c20b85bd17ee40fc7ba40718902014404a872f0e723b3c1e78417112e16f4433886d10de2f8c03b87d70c1242cc2fe86e900e208c4117823300e620a411a8a1b11a213ec3ef84ab17ba12a43ec407981de035c0338f4d0106119c22d86030cf601e40229493084a0fbc7aa8f6929aa162c12c81570c6622bc4328897060e0d1c39d803e80f3180c22d809501f601e41e680811e961cec42c91791d6101e604a8078824f116ca41947f26bd01e622d8ebf00f23aea07dc3f300cd03be03383f30156035c0778067242e020c0508ee31dda00fc7278ec50a2e1cec0b480fa81df019c90b8083014210647718eed007e0bdc72740d780ce02ec06b851700ce3d3490b80a101de33e469d8d5307e6349c0b4873b047234c407dc42503c63d5433c834881df035c0338f4d242e03bc689805501f633dc75a809f292634ba07dc51700ce180c0a283531a2103be06b851708fe019c7a69217012a03bc69c8cef0cf61cec0b481271a5210941a540ef8a2e11fc0339217012a015407d8cf70c0603bc0a281571ed233b207dc05508fe02540b48d1b01df16f428b845b0c0619ec39d93bd0276223443388b90a8a51e41ff40d780ce3d3490b8083014234dc6798d4900aa027c6958045292610940f18f551ed25354758824f0cf209640ab8c3d01ae351a073c0ab1dce116c0338f4d242e020c05080951d9a392c7748edf079e11ec3019179111a039c074c3f3007d039e28b845b08ce1cec0b481270a8e3b0425c9222815702ec033c00100cd020609a8f5d1e95019e0038cd100ce039c04080ef08b602ac05080071b3a11fc28b8da3079a001c04a860310e2217402e40678262107c24180a10a6213bc86f80e9204a2014357848b0ad6019c1d680fa8263001c6cc808101ce049400380a10262051c6d194850215051e6db85bd1b6904c60038d9708f60874433885b1e96042a073c0ab000e3682040c0070156368405080071b4605dc04080071b32039c28b845b024a02549af810a81cf001c6ce40ab8142001c05580831b3902ae2ac813108ca001c0008147087a33446cb8d9f0832039c0558d990f1a1dbc2bb8483083e0c22073c147087a001c0738d97000233440288d9f026202a404f82cf1ac9051e00085590262001c0a380750ede15dc12183b3166e0b247e093b916662cd43d38b14828f0224073c131000e039c03a80ab0d1201540a3815503c6365a0aacd890742367a0a3c00701ce01d462880a90041039e2bb81310ede1e3428b85590a62001c000803f0e6e039c6cb8455028e15042a282490972100c6b2812f21824e3c023878904860ecc59b414788aa001c0008cd10aee04c43b7851709022234447886510ee21742b184e31b3e001c05488150faa36646c48483083e0cbc20440e7807e012421e8d651b120a8c12183b3160a0afc59a40ab80ea0dc46cc408988ca1a2430a826d26150086344861508ca3c5c77d826905a20fd404487550e82425c01c80ab0041037e07380de828b0f3c240809508aa466c40a404b8c06012a093c51708aa0f343018126826b1644a194127a30209f2090c5992139045e83483510d75032622a841507c5020e06480a10002020c7a69217022e33a468e8d19248e027c689411788ce023497484112962045c09080bb0d1639e411183311c01048690b8e4e822f0144233808d25d2104490b94b1022e048413a8277007e049c1118e3b1c960e8472241279cca39d41d08e6e8243485c726911b10b221941ea82231c02098c75a411789024ba4208921708aa0f3404a8603022e14640e3887110ba3d2c725411788ce023473794851ce9) (ReplayFast.packedGroup 6 0x4c603c91b3002e003400a81b127c64e7c0dc93e10382069c0cb819f092641bc09b803d039a0aac06a9109074e04c438f8254839b09640d881b9273e067c9f1906f1ea60a0c03c91b3009e003400a93e10382069c08781972536454409b803d0392073c1558157094a03e425c81c708a6110423282a7119e41b427184a30b1619e40e68b871a223b0c01293070fda15cc31986310c061ccc78441cd9b2e36646d1847919a2072e01584152201071e9cf81c10362124ca57923309ee539203cd1b3001a07049f08f2704de01e20e0c19f039606c49f18493038e072c0d893e3092607040e581cd0a2604dc27881b127c641bc9cf41cd839606c49f184930a024aba0e5c1b127c6124c95781b10ade1dfc24993e30251071e27d92ae838313fc95741bd8c8616c20ddc27123f106de143861b10ae3e5c80f41b3821e05c20d4c3c52859069e83d83a7055106862de8c1e8033134400c83ea8327119c24481b720f6064c12680b682631e140dd8130830f118407341098212061c03a8489090602542448487020e0004244848702e205540b780bb022e225c43387e70112008401f83450289061e24481a7022e05d40c3845d0126068428b8483091206cc0d4935f012906ce2438489020d06a62448154834f121c24481a382ea010c08341a189121214058419d85aa0b4c1ae40df883a42e406f4109890a15dc24480b0816b042431d80b501e1065e24485748323115c22f8d9682170634231810b0d15058e9fc8d98828f11dc23e8ed0826b18dc319872b0cf20e44a1a408b8756022a098c3ab016d014676d8ec91d1e3af476b91cf1a29011630a85b707961032021c05100860114a6a404380a2485c0ad80e729aa010c0138301069a0512028c02708b6119c3018159012e1464028921701d21cec0b1815b01ce0f3411184c128761044952405182b20d4c013873b08b6180c7aa825900a218d433c81e280a3009c0b1873b008a146404b845b115e22cc9de8f450a8e12e49538094804f051c013903f00a1009e0c58091028e119c01390570269009e0a3813121de0964233941f004d04c60008147238e04c20a3c1550cf6180c0a38091030e520c0c890b104b243ba0c8cf4d0105061e0008170828f055409294831e9a051a0bed03f02f9060635a92aa82ff055c1bb411f8d124d92063c0ef0432031c2d3811e827f116c9de4009801210dc09f4007800e08fa0bec007169105ee0038e1e82f3001c70b4175800e37f20b9c0071bed05c60038ce082df001c632415d800e376a0adc0071ba905660038dde82ab001c6fd4153800e319a0a3c0071c2505160038de2826b001c6f24131800e337a08bc0071ab104560038dd6820f001c6ff40fd800e3882079c0071c05039e0038df28183001c70a40b1800e37e2055c0071c4902a60038e268143001c7154095800e37d2041c0071c0902060038e1880cf001c66e4055800e379a028c0071bd100f609b81cf03920f0c0cb402d802a0034079402984563942011c48f0059003e244909a800f00a401e800f01fa019c00380911d7e115c1e684710c06120404a8edf0cf601447248191004646f2028c00f007a3b7c07e8067000e024475f802900a2345c90d80551d950146007803d1dbe03f4033800701223afc01494851e9a3b2a01ec06701ce03f2003c0a1000e368c033800f0142035c771400f801e1564054803d01ea02aa01ed217001d008e26a82592389003e07e80670046464c00780911a2203f403380510122003c011817f08ce00a401e8ebb1d82520c82b8e8a80a3003c033805101f9003e007806700460f5c07e9193018200a4050803d007e020468e8ed1082a471c74b83791dd1020607e8067004605fc2339057005203f40338023001e0f5c01f8603020e115c1c6872b232605fc685808108ce009e82b8e928047000407e8067012211fc01480a1012a020c81490ef238e062c7a6802304b2009c7368e79073639d2013c029014233fc68480270162089a041c0fd00ce020c04890ef1e9a096401480a11a3a344468992511a31020e28d80fd00ce02440078467018200a40509379238e062c085803f02b638b4406881310ba020c01481151d163aeca418ec0822b00a41e6845703e1042e98b921924da141440240839d8a3d2c774405181220284762400f80520284310868b00ce03f48779029001e062c23380290c4212842518447117e50d436e900f2376141407e8067031643bc2ac80a903a20dcc02840678106019c76b408381fa042c0418115022e019c092c0011a29045e014806729063d3476441158142019c76d410ba07e03f2083c45721e60e3425c872b04b904062c891c1231212e439583e71eba04d202ac05501f7115c01a80fa81fb02840038da3000e03f400080ab1b3233446cf8029000e5214a418d9729b6362207ed379015503ee96985910826468a060c00701fa03ec07e80070182040207ec101238e04040508e3b1c9e024407e8e428203019c72340fb81f635a207ec02908ae4de4722805521f6392a060d4db0182358a07dc007005202846b980671ada000466793791ae252146b540c18052028403380071ada00046b98ccf1ae24de4a418d6a814b113c30886130c765062028c3c9039100ce64887470c7e0b1c7e788be805300a4028803303c20292014c0671db24de40608ecf0066))) (q (q (ReplayFast.packedGroup 6 0xc6c174813727b1007603c801d19a2000c0428d150126013c0188041014e4c1c00dc22102d6011c00d40a788aa0f3401487e5277e345a020c0411a35021668e801d0082019e14388e1091232cc14480b7034a10cc4658328800701040428d11014e03149bf828f0822034c02780031a4e354c1bd83151a9d013e020822b1a35000e0428d11014e031414780d308b2010406b8463091200a40338d471d6a341c1bd851b013a1f9479788651a9a0ff469c92d3009e000c8c780b280cf0a3c069937f0822030c3018459079a00a46a28d0500ce4fc40af87e504c1036630083d8818b48f4053c46300260104620818d0aa2153c3ae925b014e042c6f740a7a12a0d9c89b40878b9e500c55340679a4e5124692404781ca02b418f8c42803704941108157003607b490581a5002a4bca00dc01d022e059c0334013802612e40148041003a345c0b88c4119a2067c68d8d1d091211f400d8125010e06cc68882ef00de342c0ab85c302d6011c062803f034a0c74091812d0171021e0148d170082346c00e8cd102e2088403c806f8a2e11f4301845f01260f34018806f277e50ec3f78859013a18b41f3401b8972010468d80131a3a180c0148d1708fa134468883cd003a33440208d1b08be05c40148d17051e4dfc67e8411027a070a009c1710972034c00980871a22006c343819f090e52bc221828909460a2c9248411222a0a740ab91288037010468d825904be4fdc0b8401382e2067c2438029275e0a1c009846309a60bb42a490a524b60bcc2e2828b0f7e47e2009c041003a004ca0a93af033e121c18d9095226e09e41b2814280270074020802900260a1c24381d905e63fe40538487050e076417981b721064ebc0cf8499051232cc83b80b70b9a00341d286b50302044c07188f11035004e143819f090e109426584d72886004c30585a30035004e143801281a7007466840a7a25a47e2046c46329be023434540a38e8a0da41be9112811b1214081851d068641ac09c80d309d61082042c42526fd01e60878d1080e3119407781fe80db1224078404182e211941fe8d1902e2052403a80291a2e010468a857708ca122430a80f11a262d0c34280dd1a3a0bac034c76f034101060d98d1102e2052423284890c2a007466883d926fe04ac2088d19015e33a40268041007e0e240ed8d0a808305c4244866b00ea0074668804d005b1d7c244866b08ca00a49bf818d05d600b4a52401d803a02ec68d401d82e200742369098803b01040348411003a0652034d37f02e100760b88041065634447ab8ce9006a01a468e8603091201b46858599003a42bc33c904080db34440208f5719d200d40348d1d1ec60964a248d18808301a468e860308ce344468a806d00e233a40c78041007e028c39d8259119240fc685407180da34540b88d112236217c7a28071007e09f41118d17032633f2038c1710912119c68892f11a16166495e800d01660664263807080db4bac0b8406982e2019623381ba80b311c41ba402d8a060a6a014c079005a11940bb802901ce00040b88155083201640ad911b10b2219465e929d006e041a02cc02d197a01e402c841f012a00a40168155000205c40bb80e70176045c22e8465090a041c202810d02890166082802c806f225c04a402d80f201a40ac817701ce05d4014800102e2023404a8f4d022e058401b815b005a106402c403780f2023404a841f112a019403682291e9a045c000817100d205640bb80e7005200dc20c8154806f05bc0ba819f010a00dc700408d80f200040b8806902b205dc0738029082a023408b921707e606fc0ad408d80f200040b8817701ce1054014806902b214640ba845b02c20214115802d02b61304700802f078a0b72016c07902ea00a40bb80e700d20564042825f028a0764115825902c200040b8802b0a32116c0b7819f025e45946bd8185055e011c9ef86e117f600b4834836110b102160b08175062a0552034c02900f205d422d817701ce46d4034815b022e130401a8085218a1fa442e80010cb205c486c8094810b01e40348117284608aa034c4670119016603c8153025e067c90b811702ee13bc036841f2972225428884b909b608a480687eb1f4e0164749402f8056487486c4029810a04c403c8029022e11c428e818b0aa6121484d80f100d21ee430e80a70ad500a6098808500f2046c23180d9099e00bc073802901e6041a014c031007e117c080802902be0562017c0850262118c267803f01b208ac22f811b00f24f24234817102b6059417e87ed0fca15cc43280f3020e00bc9a88897028a162c08a809481b301e406c8174823701e40aa411588364d4a079c13108c622b404240d9876a021206bc031004a3442053c51d090a409c19184ad04c9021624281310a3a118c08d80d7032e118c242851d023603c430083d1204e41ac08e8079014e067c7f381ff1f9e0364042854d02ae1cac0ba80750cfa069c08a81ad01e5069e018822b2029035e03c80d6832f1214231851d0236065a06bc0d7022d065e03c8106826305cc03cc1b127c207040cf929b032e043c8d981a703724e7c9f18015001a005c0278079045a41bc0988f53026e00f409281c9039e0aac0ab865d01f212e426d81c720d2114c220846518620a9c1d384e304aa0964836858b039a36c46e48dbb08f2072a0e6cb871d79) (ReplayFast.packedGroup 6 0x4001845b019500260148ebf08fa03947368097010a09ec03e80870332145c94e8f4d06ae4c0c22984651b2e16e433c8ec302c220e430180091022197a012c7e5004a001c6cb402580ae000c012845d010639b465e81611d8602740808e6880af015c062410f8c2a01b2037c04f00cd011e23b886b251900de0378037048900160238004805b00b4002410d87060012036c06d000904269d480048027004c002404f809e0012033c0670009003e0078004820f487c002401f803e001205cc0b9000904161af8004820732cc002410186da0012056c0ad000903f60fd800481eb04a400240f383d6001202dc05b000903c60dd800481df052400240eda95e0012073c7bf000902f605e800481cb482c00240e3a55e0012070cdef0009037e147800481bb47e400240d9a8ea001206bd29b0009034ea5a800481a3504400240c7a7e60012062d0770009030e88a8004818340dc00240b7a08e0012059d043000902c691980048157198400240a985160012053d06f000902861448004813740bc0024095a0720012030c0610009017e02f8004812309fc002408d850e0012045c2830009015e02b8004811302dc002408781660012042cf250009020e0d28004810306ac002407f835e001203ec4890009018e031800480f74eb40024079810e001203bcc95195232dc63f9483196101be002806104363c92032cda31b32368403b8d9e80b30014149808b016d01560028f951e4901260878004808b09a40638388808716f418b404191be001201cc84d000900de186830f0a1d00d639b87331d6900c6002805f036a02ca013c021000a067c249851d204e0232010c01b003100763b580048037006c0028059000a4ebca4c804700cd006e00286851bdd00660148ed4800f0194002c1550032006c65e8175000e009c01081170062006439985910d02001401f822b02d64e2c13040058d02164400c87330062001401480010162000c28b857708323d2c4228861097215cc9ef801d0c61001e0038074804f001402480e6800f001c0138cbd02e9009e00d8018800f001c08b8021a42e0012003c001000d007612f8144800f00640038005115a3b940c38155082216440d482b6803300140b9802901e90016014802701ce008c058801d022e00840028019197a17c40b384c10a2e024c22a8155012a05d42098591062a11dc3128236803b00840028019004e00740ae80c10156104c88d88610ae602ec054859108ce1154456807b014100760ad84670176130400e8179006a104488d885f1e8a22b41ca8080806b02ec0bc84c108ce48fc0408395111e2174090903f00a9007628b8467017600d42158f6b003a055c0be80e0806b130401a84550006105486c885f1e8a119c05d88ad02ea130417b8332804305540028019004e3d34000811700064c0c34380e70162056c0108074800b00140b9402782a2006200ec1090939006601b8117000a006400dc001000d006605d80fd004e05ea002c00502a2001485d80910032045a002c0e708c6007400d815b02ea00d422b8039022e423c0c591c70086000c0a281070b32121c24e81550b62090c2088f4b04620ae416d8863148200140689132807300740ba815b003600e40838487004605542c8845708c63d2c20c8861062a15cc0ab804d01b204d201cc657006f000400c40238002000a00dc259079a00a40b7815b02ea02c48778457022e08ac12f8145066a01340ac802310b2000400d80028047146c7978fef06223a9c300861b27e2041a00ec0010176045c65e8019800e00740038173004611940cf8037217e109426880190946201434b820f108100de0118003020e055404a80e7112e105c22c840510ce051442d83590b1600e2011c023000e00740018107006e05540ba8095290a039a01bd4db02aa05d404a94830289008e0039002803b4de40b940078082000c083801d022e001c01b80250a2e1174049819f02de039c212804902b6059c01187e5277a02540aa807d28da0bec276814500fe00fa011c04902b605bc0cf82fd218a00fc12f8023028900de22e8093079a4efc42c801b9e960552003c0370006041c00e811702ea006c00340218832090200dc04502aa0084167809501ce006c0ad404582aa11740108145012a1014073402184da120c01040378006041c0ba8041000e05540cf8425087a0124121803709061f3c06f40378ab2022413682e300ea1dbc0a280950462105c5914021883e0e2c022400782aa00fc0018107003a045c0ba806f00421a24232845d004a05ac01b8007013a1f9443288972742020c02a841903b500de00e811702d605d4037811f0006041c00e8117004211740128007013a1f944328036804301bc0ba816f004101be03a8041003a045c037803f04b60512037c04102ea007408b8003087a009430a826903b24584073841908ba039c01f824103ee056c4479135070d010601480b0803b02ec0d1401b80a6027a001c00302e1004e24490071e4a02cc1e193d48007034c00181250036010422f810f01ae004c04d809d0fd221743f28d11079a024c0148d171a164efc0908ce9003a31040cf8d1d009f03b4a3a4013803a004c9ef801b000604940878d110082013c03784c119d101be014806f1a2d013e00e912d1a39006e001801b0249011e89690770512005c02f9095226e)) (q (ReplayFast.packedGroup 6 0x39dc65881610042019c776802500ea038c773819925a60fec4338e950fce202c0a781d9013a050430083de804b1e342bb80350ede1d9c00e8c24804332c40978029033e0614a16804f24324ee4776920d00e9004628b812f013201f40cf801102ae30cc0b09007243231d41de8075009e039c2bb8e7900c2180c33e876f0155004628b8001082a116404c80930056007c86c935b0972004401f82610fca04fc0338ee880234f7c008401f90be218c7a287ef06ee4c1c03a81a90455006607080af286e1f1c7bf400990ce001e42d801f0b160322001c003000e00640048007000600040108025004e3b8ca428ede804f0004010846300fa067c2508679004a32847718ee11dbe473c0178e90804b04740134009800e00a47654007800e00946cc80031d92118c03e9041001202ec078868a804b000400180071d92118c766841900fa41040048075192a033c0cf8099004a32f405283d902c600b401f81db07123a32012c0990002000c0038ec900fa41047668009192a067c767868b007a3d2a004c463000200ac03e83cd086a19ac0588ecd028e3b4476784111e96180ca24845710b204f412c8e6f017e0f5c1158d98800f001c001807d001201d407780251b3610d40214025801201d4077800700a6000c000819f0062326c76c8ed7004a4d6c07988590332020c79782cb21e239c2018c00900ea03bc000841500fa067c07080df086a013408580491dda32c46558e770062066404480e3011603d2024c03f009a000422c83cd04560bf407f829d062a1f9408c8597097a328c6538ee9282639d2021c0011b3e368ca428da080371dbc3fd8032801716e403d4009800e000c000819f001232f4005801b1b36326c76c935b007b218c3f782fd002f001401f400b8152028403e819f19523b5c231803c8013001c23b8053000210542ac800300fa01e40058087017a0224006801700be09ec004876f0066367c0218ed6806719fc019404384f601e43c6807d00020f6c0cf84632082037c33c868b009a00b40198ca9014a01b428f808b014e03541c481132372408c0de81828067010c969400980fa15643c6801d0002067c65b8ee91b463b6c004846301be1a2c02680a5005a01b401f852103b643e477d8e96801701f42ac878d003a01e4003800300020664041800b1dd2368c76d8e79001211640268f1d0d1600b411d83891d2d002e003800300fa00040cf876f0016366c62880651b3e19fc8e78d89005f01c41c4400b810606643c68053000601f40008459009a00bc820868b001600b40188e75080a0e24732403188b211dc20a83cd0a363c7489191070476203442e886925760d640b68897097a130c2cd402f80023b5c738917f25a500765a59323011100460008e931e863b9a003c467000600041ed819f005e32a476b80e121de40a40c591c7037a003400880550062001c00e4031a96e00ca017c0530006001c05d8025003a0382012c0011db203ec76d401d8d1601f40cf9029012a062c8e3800d010244a403b80a7010900260708c371db5000e0008003082a106476640038002446c42c8f2f005201f40cf8003001239cc65090f5044638040cc803f077a0f0c05e80c2801300040018009033e082c03a80ef003a00fc1e28e0118ea39bc0298e75013e0fcc0028e78803b000488d885f1e8a09f41118e768013033c1ad816901d1000e03e819f01ca02cc0418031002a003403080890006055c0b38169029a314401f83a3063202e409b80d0800702cc00080cf0052115426080031d96367461c800908ca03bc03a80fd007e1cdc0178515021d002605980291b3a00040cd8ee11d22031c11540038002082c03a84550982446c42f8f450a2e151c3958531019e01f40418089006200041ed819f00061bdc37886f303f21f2c0e280da8007020c0ce80a68003012400e8ec300123aec1e780011d7a118c01480e101be3afc33c8e6d004a22b47628ec10c0616f402b8003016e041c13d819126d9015e0148ebf00023af406f8e6d0a36025c00e8ec300123aec9af94830322471c745402580023af4231807d191e067c01280a1015200f608280dc804b000475e80e10d1600760048ebb00023af4231807d191e067c012803f007a3afc00e80031d8219ac2508cbd00ea19e40528ec500da0f643b788970a42033443381ef085e1f9c05d80af1d16365c0a58e42807b000408e8ebc804b32f405d8d9700023af490994691c860134077802d00e9002600093791d790006014800100c600e41ab9303001219a47624001804a365c647803d08ba024c75f85170002067c75d80571d864ef40378ec4807b00946cb8ebf0a2e0004797853100fa323c0cf8e43011a39b489181990112021c02f803d014d02360128d9708ba024c75f8517000201f4072808300c6022475d80571d864ef40468ec480af32f4062402580023cbc03e8467242e02cc7218e6d012e43d40cc809b008203040018ebb031202ec81f80dd1d823b0c0938ec480032234647819f00523afc0008025197a03640798ec3026e01d40bf81c88003015c0318ebb00523afc28b800100063b140628ec308b63b049af948301263a2c81f8d96818b3b1475d80291d7e01f4062405780523afc03e808701ca00947368ec5012e002475d80571d86031623280ef1d8201e403a805901d5015e0148ebf0a2e) (q (ReplayFast.packedGroup 5 0x34c020803b033e4de402d810d083e13b427993950cde172c35086af2396128c345901922521c243e580a30ed100060009217000500060008cbd00020024628819f000a019a000c0091b46002c6cd800108aa31446cc80030056067c6cf8043112e101443380071b11002e006800900063d5c6cc846300fa00040078cbd00ba216443281f51b3a016423b800b0439003e000807d208219e400480031eae367c6cc8c51033e368c02191cf008a3622006c00900063d5c6cc807d086a19ac02140038006003403a8e4b000600246b284671c8a003c0788e4e801f0004a42867f239e393413a8e3a801b000c0048d6508ce391400088ad1c96003c7278689290a3932004c0030002067c04c80091c8a31b420a800d1c8e004403a8e4b01de3934a4285911c9e001415b40118012000c0148e4900020034723851718da0264015819f0aee00447278cbd1c9a023c00b4011800600240068e47005239242bb878d00fa195c00e86571c8a392c03c8068801b000c0048e450052392423b805300fa0004006866b197a01d4727876f1c960fec01987fb1c75003600180091c9a118c00180091c8a00a47248477000201f47258f4b290a21647278865086a087402c800a80130004049802b005200640068ecb1daa328420a80ad1ce614640b080091dc20044771813f0fca216498380c91e8608ac2c5907d1d2100460148ee119423b54000819f009e3b7c2c882b6801300a46508053000200ac0cf8edf197a3b8c1d092d300123a42006c01900d600041ed800d08ca03bc03a80111d92014c23b80ed1dae32f433c8edb00360142008c00d01de01d42bb802900fa119402c8019025e03b40848cbd004201e4008801302c239d40348e78802704bc0108cbd00fa03bc03a85770a2e00a42328059000200ac16c84b9002600540978185285a0a5c07b839906de0a6a00ac46500fa00fc12d8e9703de0d3c77d401380a615dc28b806b0ede287c023807309c600dc59b401181de01d42bb8465005201f47688e6f0ede05845588185016a00fc39b8c24801b0064000802b025e00840068e6f1d923b3c0b0801f1e963b32006c12f0042000422c8093005601f40cf84150022326c76c8e710a36003403f80250026057c01f804f01ce486476d806100ea04ec04288b904f6012a009c025193601f40cf801501ce018400940159db2000422c809901260052012ced90002116404c809302ae061400ac03f04c2019c3f293bd1db50036097807d0002067c04380890392073c00a800d00be2e3c0998157030a0bfc115833701f1008604182f4802311dc029812f0052000422c8099005601f41e6819f0022) (ReplayFast.packedGroup 0 0x8c00081110002040c00080d7000200e4048806300fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31135 : (runProg 6 (evenMask 217) (s31135,get4 s31135 0) p31135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [19] [4, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h24 h80 h85 h88 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u108 (R u104 (R u80 Z2479 80) 104) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s31135 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z928,Z4688,Z928,Z928⟩,⟨Z1797,Z5787,Z1797,Z1797⟩,⟨Z2700,(R (R Z7117 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨Z177,Z3715,Z177,Z177⟩,⟨(R u85 Z1187 85),Z5135,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1974 37),Z6362,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2870,Z7365,Z2870,Z2870⟩⟩,⟨⟨(R u27 Z522 27),Z4072,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1422 91),Z5321,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2259 108),Z6770,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z3076 u44 44),Z7754,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z707,Z4380,Z707,Z707⟩,⟨Z1549,(R Z5491 u112 112),Z1549,Z1549⟩,⟨(R u57 Z2490 57),Z6926,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3257⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3495,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z973 91),Z5057,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u104 Z1851 104),(R Z5850 u112 112),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2753,Z7161,Z2753,Z2753⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3762,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1307,(R Z5165 u112 112),Z1307,Z1307⟩,⟨(R (R u104 (R Z2061 u72 72) 104) u112 112),(R (R Z6476 u24 24) u88 88),(R (R u104 (R Z2061 u72 72) 104) u112 112),(R (R u104 (R Z2061 u72 72) 104) u112 112)⟩,⟨(R u121 Z2932 121),Z7526,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4148,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u85 Z1482 85),Z5379,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2310 101),Z6829,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z747 u16 16),Z4464,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1586 91),Z5617,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2574,(R (R Z6979 u24 24) u88 88),Z2574,Z2574⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z5082,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 Z1891 101),(R (R Z5984 u24 24) u88 88),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2790,(R (R Z7227 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z417 1),Z3829,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1363 27),Z5185,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2135,Z6536,Z2135,Z2135⟩,⟨(R u57 Z2948 57),(R (R (R Z7648 u24 24) u88 88) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z642,Z4220,Z642,Z642⟩,⟨Z1511,Z5408,Z1511,Z1511⟩,⟨Z2350,Z6872,Z2350,Z2350⟩,Z3186⟩,⟨⟨(R u80 Z806 80),Z4536,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1642 80),Z5696,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2616,Z7006,Z2616,Z2616⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1115,Z5099,Z1115,Z1115⟩,⟨(R u104 (R u101 Z1932 101) 104),(R (R Z6121 u24 24) u88 88),(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨Z2830,Z7282,Z2830,Z2830⟩⟩,⟨⟨Z488,Z3868,Z488,Z488⟩,⟨(R u91 Z1388 91),Z5221,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2168,(R (R Z6736 u24 24) u88 88),Z2168,Z2168⟩,⟨(R u121 Z2980 121),(R (R Z7679 u24 24) u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z680,Z4300,Z680,Z680⟩,⟨Z1532,Z5465,Z1532,Z1532⟩,⟨Z2401,Z6901,Z2401,Z2401⟩,Z3205⟩,⟨⟨Z883,Z4620,Z883,Z883⟩,⟨Z1734,Z5767,Z1734,Z1734⟩,⟨Z2655,Z7058,Z2655,Z2655⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3441,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z932,Z4704,Z932,Z932⟩,⟨Z1812,Z5805,Z1812,Z1812⟩,⟨(R u37 Z2712 37),Z7132,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z189 u72 72),Z3722,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1193,(R Z5150 u112 112),Z1193,Z1193⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z6452 u24 24) u88 88),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u104 Z2899 104),(R (R Z7501 u24 24) u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u91 Z548 91),Z4092,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),Z5351,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2269 108),Z6777,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3097 108),Z7768,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u80 Z711 80),Z4412,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u27 Z1558 27),Z5495,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2537,(R (R Z6947 u24 24) u88 88),Z2537,Z2537⟩,Z3262⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3539,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z982 91),Z5065,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z1859 108),Z5854,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2764,Z7165,Z2764,Z2764⟩⟩,⟨⟨Z300,Z3784,Z300,Z300⟩,⟨Z1331,(R Z5172 u112 112),Z1331,Z1331⟩,⟨(R u57 Z2080 57),(R (R (R Z6480 u24 24) u88 88) u116 116),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2936 121),Z7558,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4164 u112 112),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1496,Z5388,Z1496,Z1496⟩,⟨(R u101 Z2317 101),Z6839,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3155⟩,⟨⟨(R u80 Z754 80),Z4484,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1596 91),(R Z5656 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2586,Z6983,Z2586,Z2586⟩,Z3278⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3601,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1070 85),Z5086,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1896 101),Z6040,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2797,(R (R Z7233 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z443 65),Z3837,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1372 27),Z5191,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2144 108),Z6672,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2952 57),(R (R Z7654 u24 24) u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z660,Z4244,Z660,Z660⟩,⟨Z1515,Z5431,Z1515,Z1515⟩,⟨Z2362,Z6876,Z2362,Z2362⟩,Z3193⟩,⟨⟨(R (R u80 (R Z825 u72 72) 80) u112 112),Z4552,(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,⟨(R Z1654 u88 88),Z5714,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2641 u116 116),Z7025,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3308⟩⟩,⟨⟨⟨Z139,Z3645,Z139,Z139⟩,⟨(R u85 Z1128 85),Z5112,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1936 101),(R (R Z6185 u24 24) u88 88),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2839,Z7317,Z2839,Z2839⟩⟩,⟨⟨Z498,Z3876,Z498,Z498⟩,⟨(R u91 Z1393 91),Z5275,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2195 u44 44),(R (R Z6752 u24 24) u88 88),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7683 u24 24) u88 88) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z690,Z4320,Z690,Z690⟩,⟨Z1536,Z5470,Z1536,Z1536⟩,⟨Z2427,Z6907,Z2427,Z2427⟩,Z3209⟩,⟨⟨Z898,Z4640,Z898,Z898⟩,⟨Z1754,(R Z5773 u112 112),Z1754,Z1754⟩,⟨Z2659,Z7089,Z2659,Z2659⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3447,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,Z4720,Z936,Z936⟩,⟨Z1818,(R Z5821 u112 112),Z1818,Z1818⟩,⟨(R u101 Z2732 101),Z7136,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z193 u72 72),Z3746,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5155,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1998 101),(R (R Z6457 u24 24) u88 88),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2918 57),(R (R Z7507 u24 24) u88 88),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4112,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1447,Z5360,Z1447,Z1447⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R Z6819 u24 24) u88 88),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,(R u57 Z3110 57)⟩,⟨⟨Z715,Z4428,Z715,Z715⟩,⟨(R u27 Z1565 27),Z5500,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2553,Z6956,Z2553,Z2553⟩,Z3266⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3568,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1005,Z5071,Z1005,Z1005⟩,⟨(R u37 Z1878 37),Z5862,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2775,(R (R Z7176 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3813,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1351,(R Z5177 u112 112),Z1351,Z1351⟩,⟨(R u121 Z2100 121),(R (R Z6484 u24 24) u88 88),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2940 121),(R (R Z7638 u24 24) u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4180,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1503,(R Z5397 u112 112),Z1503,Z1503⟩,⟨Z2329,Z6846,Z2329,Z2329⟩,Z3170⟩,⟨⟨(R u80 Z759 80),Z4504,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5671,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2590 u116 116),Z6995,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3282⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5091,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6056 u24 24) u88 88),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2803,(R (R Z7237 u24 24) u88 88),Z2803,Z2803⟩⟩,⟨⟨Z471,Z3858,Z471,Z471⟩,⟨(R u91 Z1379 91),(R Z5201 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2154 108),(R (R Z6719 u24 24) u88 88),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2956 57),(R (R Z7658 u24 24) u88 88),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4260,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1519,Z5443,Z1519,Z1519⟩,⟨(R Z2378 u112 112),(R Z6880 u116 116),(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3197⟩,⟨⟨(R (R u80 (R Z829 u72 72) 80) u112 112),Z4584,(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5737 u112 112),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2646,(R Z7031 u116 116),Z2646,Z2646⟩,Z3317⟩⟩,⟨⟨⟨(R u8 Z153 8),Z3661,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨Z1138,Z5117,Z1138,Z1138⟩,⟨(R u101 Z1940 101),(R (R Z6245 u24 24) u88 88),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2853,(R (R Z7337 u24 24) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z505,Z3881,Z505,Z505⟩,⟨(R u27 Z1398 27),Z5290,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2203 108),Z6758,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7687 u24 24) u88 88),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z699 80),Z4340,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1540,Z5475,Z1540,Z1540⟩,⟨(R Z2432 u112 112),(R Z6913 u116 116),(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3232⟩,⟨⟨Z909,(R Z4656 u112 112),Z909,Z909⟩,⟨Z1762,Z5778,Z1762,Z1762⟩,⟨Z2663,(R (R Z7107 u24 24) u88 88),Z2663,Z2663⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z964 91),Z4988,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1834,Z5837,Z1834,Z1834⟩,⟨(R u101 Z2740 101),Z7144,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5161,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u104 Z2049 104),(R (R Z6470 u24 24) u88 88),(R u104 Z2049 104),(R u104 Z2049 104)⟩,⟨(R u57 Z2928 57),(R (R Z7511 u24 24) u88 88),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4132,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R Z1473 u21 21),(R Z5375 u112 112),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u37 Z2285 37),(R (R (R Z6825 u24 24) u88 88) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3136 121)⟩,⟨⟨Z724,Z4448,Z724,Z724⟩,⟨(R u27 Z1572 27),(R Z5591 u112 112),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2560,(R (R Z6973 u24 24) u88 88),Z2560,Z2560⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1014 u24 24),Z5076,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u37 Z1885 37),(R (R Z5906 u24 24) u88 88),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2779,Z7187,Z2779,Z2779⟩⟩,⟨⟨(R Z352 u69 69),Z3820,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1355,Z5181,Z1355,Z1355⟩,⟨Z2117,(R (R Z6489 u24 24) u88 88),Z2117,Z2117⟩,⟨(R u121 Z2944 121),(R (R Z7642 u24 24) u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z618,Z4200,Z618,Z618⟩,⟨Z1507,Z5403,Z1507,Z1507⟩,⟨Z2342,Z6853,Z2342,Z2342⟩,Z3177⟩,⟨⟨Z768,Z4520,Z768,Z768⟩,⟨(R (R Z1631 u16 16) u24 24),Z5677,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2594,Z7000,Z2594,Z2594⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,(R Z5095 u112 112),Z1095,Z1095⟩,⟨(R u37 Z1912 37),(R Z6086 u116 116),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2819,Z7252,Z2819,Z2819⟩⟩,⟨⟨Z481,Z3862,Z481,Z481⟩,⟨(R u91 Z1383 91),Z5214,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2158 108),(R Z6727 u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2976 121),(R (R Z7675 u24 24) u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z676,Z4280,Z676,Z676⟩,⟨Z1528,Z5448,Z1528,Z1528⟩,⟨Z2382,(R (R Z6889 u24 24) u88 88),Z2382,Z2382⟩,Z3201⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4604,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5759,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2651,Z7044,Z2651,Z2651⟩,Z3327⟩⟩,⟨⟨⟨Z161,Z3668,Z161,Z161⟩,⟨(R Z1147 u88 88),(R Z5131 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z1970 37),Z6252,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2859,(R (R Z7341 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z509,Z4056,Z509,Z509⟩,⟨(R u27 Z1402 27),Z5310,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2252 108),Z6762,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3052,Z7695,Z3052,Z3052⟩⟩,⟨⟨Z703,Z4356,Z703,Z703⟩,⟨Z1544,Z5485,Z1544,Z1544⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R Z6920 u24 24) u88 88),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,Z3240⟩,⟨⟨Z922,(R Z4672 u112 112),Z922,Z922⟩,⟨Z1786,Z5782,Z1786,Z1786⟩,⟨Z2667,(R (R Z7113 u24 24) u88 88),Z2667,Z2667⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3436,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z929,Z4692,Z929,Z929⟩,⟨Z1800,Z5788,Z1800,Z1800⟩,⟨(R u37 Z2703 37),Z7118,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z181,Z3716,Z181,Z181⟩,⟨(R u85 Z1188 85),Z5136,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6364,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7367,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u27 Z531 27),Z4076,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1423 91),Z5324,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2263 108),Z6774,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3077 u44 44),(R Z7755 u116 116),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u80 Z708 80),Z4388,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1550,(R Z5492 u112 112),Z1550,Z1550⟩,⟨(R u121 Z2516 121),Z6927,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3258⟩⟩,⟨⟨⟨Z35,Z3510,Z35,Z35⟩,⟨(R u91 Z977 91),Z5058,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1853 108),(R Z5851 u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2758,Z7162,Z2758,Z2758⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3763,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1324,Z5169,Z1324,Z1324⟩,⟨(R (R u104 (R Z2062 u72 72) 104) u112 112),(R (R (R Z6477 u24 24) u88 88) u116 116),(R (R u104 (R Z2062 u72 72) 104) u112 112),(R (R u104 (R Z2062 u72 72) 104) u112 112)⟩,⟨(R u121 Z2933 121),Z7528,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 Z592 80),Z4152,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1483,Z5381,Z1483,Z1483⟩,⟨(R u101 Z2311 101),Z6833,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u80 Z751 80),Z4468,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1590 91),(R Z5636 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2577,(R (R Z6980 u24 24) u88 88),Z2577,Z2577⟩,Z3275⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3593,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z5083,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u101 Z1892 101),Z5988,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2792,(R (R Z7228 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1364 27),Z5187,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2137,(R Z6556 u116 116),Z2137,Z2137⟩,⟨(R u57 Z2949 57),(R (R Z7649 u24 24) u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z643,Z4224,Z643,Z643⟩,⟨Z1512,Z5409,Z1512,Z1512⟩,⟨Z2351,Z6873,Z2351,Z2351⟩,Z3187⟩,⟨⟨(R u80 Z809 80),Z4540,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1644 80),Z5700,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2618,Z7007,Z2618,Z2618⟩,Z3301⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1117 u21 21) u24 24),Z5100,(R (R Z1117 u21 21) u24 24),(R (R Z1117 u21 21) u24 24)⟩,⟨(R u104 (R u101 Z1933 101) 104),(R (R Z6122 u24 24) u88 88),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2831,(R Z7283 u116 116),Z2831,Z2831⟩⟩,⟨⟨Z491,Z3873,Z491,Z491⟩,⟨(R u91 Z1389 91),Z5233,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2170,Z6742,Z2170,Z2170⟩,⟨(R u121 Z2981 121),(R (R Z7680 u24 24) u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z681,Z4304,Z681,Z681⟩,⟨Z1533,(R Z5466 u112 112),Z1533,Z1533⟩,⟨Z2403,Z6903,Z2403,Z2403⟩,Z3206⟩,⟨⟨Z888,(R Z4624 u112 112),Z888,Z888⟩,⟨Z1735,(R Z5769 u112 112),Z1735,Z1735⟩,⟨Z2656,(R (R Z7083 u24 24) u88 88),Z2656,Z2656⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3443,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z933,Z4708,Z933,Z933⟩,⟨Z1813,Z5812,Z1813,Z1813⟩,⟨(R u37 Z2714 37),(R Z7133 u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z190 u72 72),Z3724,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1194,Z5151,Z1194,Z1194⟩,⟨(R u101 Z1995 101),(R (R Z6453 u24 24) u88 88),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z7502 u24 24) u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4096 u112 112),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),Z5354,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R u108 Z2270 108) u112 112),(R (R Z6794 u24 24) u88 88),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R Z3100 u116 116),(R Z7791 u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u80 Z712 80),Z4416,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u27 Z1559 27),Z5496,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2541,Z6949,Z2541,Z2541⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3563,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,(R Z5066 u112 112),Z985,Z985⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5857,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2766,Z7166,Z2766,Z2766⟩⟩,⟨⟨(R u8 Z306 8),Z3799,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1345,(R Z5174 u112 112),Z1345,Z1345⟩,⟨Z2086,(R (R Z6481 u24 24) u88 88),Z2086,Z2086⟩,⟨(R u121 Z2937 121),(R (R Z7633 u24 24) u88 88),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4168,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1500,(R Z5390 u112 112),Z1500,Z1500⟩,⟨(R u101 Z2320 101),Z6843,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3158⟩,⟨⟨(R u80 Z755 80),(R Z4488 u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1597 91),(R Z5665 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2587,Z6986,Z2587,Z2587⟩,Z3279⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3602,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1077 85),Z5087,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1898 101),(R (R Z6053 u24 24) u88 88),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2800,(R (R (R Z7234 u24 24) u88 88) u116 116),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z450 65),Z3839,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1374 27),Z5192,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2145 108),(R Z6676 u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2953 57),(R (R Z7655 u24 24) u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z663,Z4248,Z663,Z663⟩,⟨Z1516,Z5432,Z1516,Z1516⟩,⟨Z2374,Z6877,Z2374,Z2374⟩,Z3194⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R Z4564 u112 112),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1659,Z5716,Z1659,Z1659⟩,⟨(R Z2642 u116 116),Z7026,(R Z2642 u116 116),(R Z2642 u116 116)⟩,(R Z3313 u112 112)⟩⟩,⟨⟨⟨Z141,Z3647,Z141,Z141⟩,⟨(R u85 Z1129 85),Z5113,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1937 101),(R (R Z6186 u24 24) u88 88),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2840,(R (R Z7332 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z499,Z3878,Z499,Z499⟩,⟨Z1394,Z5276,Z1394,Z1394⟩,⟨(R u108 Z2197 108),Z6753,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7684 u24 24) u88 88) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z691,Z4324,Z691,Z691⟩,⟨Z1537,Z5471,Z1537,Z1537⟩,⟨(R Z2429 u112 112),Z6908,(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3210⟩,⟨⟨Z901,Z4644,Z901,Z901⟩,⟨Z1759,Z5774,Z1759,Z1759⟩,⟨Z2660,Z7090,Z2660,Z2660⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3449,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z941 27),Z4724,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1821,Z5826,Z1821,Z1821⟩,⟨(R u101 Z2734 101),Z7139,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3747,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5156,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1999 101),(R (R Z6458 u24 24) u88 88),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2924 57),(R (R (R Z7508 u24 24) u88 88) u116 116),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4116,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1468 u21 21),Z5361,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R Z6820 u24 24) u88 88),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,(R u57 Z3112 57)⟩,⟨⟨Z716,Z4436,Z716,Z716⟩,⟨(R u27 Z1566 27),Z5530,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2554,Z6958,Z2554,Z2554⟩,Z3267⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3569,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1009,Z5072,Z1009,Z1009⟩,⟨(R u37 Z1879 37),Z5863,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2776,Z7177,Z2776,Z2776⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3814,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1352,Z5178,Z1352,Z1352⟩,⟨(R u121 Z2102 121),(R (R Z6485 u24 24) u88 88),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2941 121),(R (R (R Z7639 u24 24) u88 88) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4184,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1504,(R Z5400 u112 112),Z1504,Z1504⟩,⟨Z2332,Z6847,Z2332,Z2332⟩,Z3172⟩,⟨⟨(R u80 Z760 80),Z4508,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1628 u24 24),(R Z5673 u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2591 u116 116),Z6996,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3283⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5092,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1905,Z6064,Z1905,Z1905⟩,⟨Z2804,Z7238,Z2804,Z2804⟩⟩,⟨⟨Z472,Z3859,Z472,Z472⟩,⟨(R u91 Z1380 91),Z5205,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2155 108),Z6722,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2973 121),(R (R Z7659 u24 24) u88 88),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4264,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1520,Z5444,Z1520,Z1520⟩,⟨(R Z2379 u112 112),Z6881,(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3198⟩,⟨⟨Z830,Z4588,Z830,Z830⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5741,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2648,(R Z7033 u116 116),Z2648,Z2648⟩,Z3321⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3663,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1139,Z5127,Z1139,Z1139⟩,⟨(R u101 Z1941 101),(R (R Z6246 u24 24) u88 88),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2855,(R (R Z7338 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z506,Z3883,Z506,Z506⟩,⟨(R u27 Z1399 27),(R Z5296 u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2205 108),Z6759,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7688,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z700 80),(R Z4344 u112 112),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1541,Z5478,Z1541,Z1541⟩,⟨(R Z2433 u112 112),Z6915,(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3233⟩,⟨⟨Z911,(R Z4660 u112 112),Z911,Z911⟩,⟨Z1763,Z5779,Z1763,Z1763⟩,⟨Z2664,(R (R Z7108 u24 24) u88 88),Z2664,Z2664⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3465,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z967 91),Z5016,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 Z1845 104),(R Z5840 u112 112),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7158,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u8 Z261 8),Z3757,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5162,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R u104 Z2058 104) u112 112),(R (R Z6472 u24 24) u88 88),(R (R u104 Z2058 104) u112 112),(R (R u104 Z2058 104) u112 112)⟩,⟨(R u57 Z2929 57),Z7512,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4136,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u85 Z1475 85),Z5376,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u37 Z2291 37),(R (R Z6826 u24 24) u88 88),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3137 121)⟩,⟨⟨Z737,Z4452,Z737,Z737⟩,⟨(R u91 Z1580 91),(R Z5601 u112 112),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2563,(R (R Z6976 u24 24) u88 88),Z2563,Z2563⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1018,Z5078,Z1018,Z1018⟩,⟨(R u37 Z1888 37),Z5956,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2781,(R (R Z7203 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u8 Z354 8),Z3822,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1356,Z5182,Z1356,Z1356⟩,⟨Z2122,(R (R Z6490 u24 24) u88 88),Z2122,Z2122⟩,⟨(R u121 Z2945 121),(R (R Z7643 u24 24) u88 88),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z621,Z4204,Z621,Z621⟩,⟨Z1508,Z5404,Z1508,Z1508⟩,⟨Z2343,Z6854,Z2343,Z2343⟩,Z3178⟩,⟨⟨Z770,Z4524,Z770,Z770⟩,⟨(R (R Z1632 u16 16) u24 24),Z5678,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2597,Z7003,Z2597,Z2597⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1112,Z5096,Z1112,Z1112⟩,⟨(R u37 Z1913 37),(R Z6088 u116 116),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2824,(R Z7253 u116 116),Z2824,Z2824⟩⟩,⟨⟨Z483,Z3863,Z483,Z483⟩,⟨(R u91 Z1384 91),(R Z5215 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2159 108),Z6728,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2977 121),(R (R Z7676 u24 24) u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z677,(R Z4288 u112 112),Z677,Z677⟩,⟨Z1529,(R Z5457 u112 112),Z1529,Z1529⟩,⟨Z2388,Z6890,Z2388,Z2388⟩,Z3202⟩,⟨⟨(R u65 Z866 65),Z4608,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1712,Z5760,Z1712,Z1712⟩,⟨Z2652,Z7048,Z2652,Z2652⟩,Z3337⟩⟩,⟨⟨⟨Z165,Z3670,Z165,Z165⟩,⟨Z1148,Z5132,Z1148,Z1148⟩,⟨(R u37 Z1971 37),(R (R Z6353 u24 24) u88 88),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2860,(R (R Z7342 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨Z510,Z4060,Z510,Z510⟩,⟨(R u27 Z1403 27),Z5317,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2253 108),Z6763,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3073 u44 44),Z7696,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z704,Z4360,Z704,Z704⟩,⟨Z1545,Z5486,Z1545,Z1545⟩,⟨(R (R Z2458 u16 16) u44 44),Z6921,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3245⟩,⟨⟨Z924,Z4676,Z924,Z924⟩,⟨Z1787,Z5783,Z1787,Z1787⟩,⟨Z2668,(R (R (R Z7114 u24 24) u88 88) u116 116),Z2668,Z2668⟩,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3437,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z930,Z4696,Z930,Z930⟩,⟨Z1801,(R Z5796 u112 112),Z1801,Z1801⟩,⟨(R u37 Z2706 37),Z7128,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z187,Z3718,Z187,Z187⟩,⟨(R u85 Z1189 85),Z5137,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6449 u24 24) u88 88),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u104 Z2888 104),Z7383,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u91 Z541 91),Z4080,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1424 91),(R Z5345 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2264 108),(R Z6775 u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u108 Z3090 108),Z7756,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u80 Z709 80),Z4392,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1552,(R Z5493 u112 112),Z1552,Z1552⟩,⟨(R u121 Z2525 121),(R Z6928 u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3259⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3512,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z979 91),Z5061,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5852 u112 112),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2760,(R Z7163 u116 116),Z2760,Z2760⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3764,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1329,Z5170,Z1329,Z1329⟩,⟨(R (R u104 (R Z2063 u72 72) 104) u112 112),(R (R (R Z6478 u24 24) u88 88) u116 116),(R (R u104 (R Z2063 u72 72) 104) u112 112),(R (R u104 (R Z2063 u72 72) 104) u112 112)⟩,⟨(R u121 Z2934 121),Z7536,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z593,Z4156,Z593,Z593⟩,⟨(R u85 Z1487 85),(R Z5383 u112 112),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2313 101),(R Z6835 u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u80 Z752 80),Z4472,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1591 91),Z5641,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2584,(R (R Z6981 u24 24) u88 88),Z2584,Z2584⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1040 u88 88) u116 116),Z5084,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u101 Z1894 101),Z6012,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2794,(R (R Z7229 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z437 65),Z3833,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1365 27),Z5188,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2138 u44 44),Z6564,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2950 57),(R (R Z7650 u24 24) u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z644,(R Z4228 u112 112),Z644,Z644⟩,⟨Z1513,Z5412,Z1513,Z1513⟩,⟨Z2353,(R Z6874 u116 116),Z2353,Z2353⟩,Z3188⟩,⟨⟨(R u80 Z815 80),Z4544,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u80 Z1648 80),Z5705,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2633,Z7022,Z2633,Z2633⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1126 85),Z5101,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R Z6124 u24 24) u88 88),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2834,(R (R Z7308 u24 24) u88 88),Z2834,Z2834⟩⟩,⟨⟨Z495,Z3874,Z495,Z495⟩,⟨(R u91 Z1390 91),Z5256,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2181,Z6743,Z2181,Z2181⟩,⟨(R u121 Z2982 121),(R (R Z7681 u24 24) u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z688,Z4308,Z688,Z688⟩,⟨Z1534,Z5467,Z1534,Z1534⟩,⟨Z2404,(R (R Z6905 u24 24) u88 88),Z2404,Z2404⟩,Z3207⟩,⟨⟨Z894,Z4628,Z894,Z894⟩,⟨Z1736,(R Z5771 u112 112),Z1736,Z1736⟩,⟨Z2657,Z7085,Z2657,Z2657⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,Z4712,Z934,Z934⟩,⟨Z1814,Z5814,Z1814,Z1814⟩,⟨(R Z2722 u21 21),Z7134,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z191,Z3742,Z191,Z191⟩,⟨(R Z1199 u88 88),Z5152,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1996 101),(R (R Z6454 u24 24) u88 88),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2915 57),(R (R Z7503 u24 24) u88 88),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4100,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),(R Z5356 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R u108 Z2271 108) u112 112),Z6801,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3105,(R Z7844 u116 116),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z713 80),Z4420,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u27 Z1560 27),Z5497,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2544,Z6953,Z2544,Z2544⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,Z5067,Z989,Z989⟩,⟨(R u37 Z1873 37),Z5860,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2771,(R Z7167 u116 116),Z2771,Z2771⟩⟩,⟨⟨(R u8 Z308 8),Z3805,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1347,(R Z5175 u112 112),Z1347,Z1347⟩,⟨(R u121 Z2093 121),(R (R Z6482 u24 24) u88 88),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2938 121),(R (R Z7634 u24 24) u88 88),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4172,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1501,Z5394,Z1501,Z1501⟩,⟨(R u101 Z2322 101),(R Z6844 u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3166⟩,⟨⟨(R u80 Z757 80),Z4492,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1598 91),Z5669,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2588 u116 116),(R Z6988 u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3280⟩⟩,⟨⟨⟨Z87,Z3613,Z87,Z87⟩,⟨(R u85 Z1083 85),Z5089,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1899 101),(R (R Z6054 u24 24) u88 88),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2801,(R (R Z7235 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨Z455,Z3841,Z455,Z455⟩,⟨(R u27 Z1377 27),Z5193,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2147 108),Z6684,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2954 57),(R (R (R Z7656 u24 24) u88 88) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4252,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1517,(R Z5436 u112 112),Z1517,Z1517⟩,⟨(R Z2376 u112 112),(R Z6878 u116 116),(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3195⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z4572,(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5735 u112 112),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2644 u116 116),(R Z7027 u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,(R Z3315 u112 112)⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3649,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u85 Z1130 85),Z5115,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1938 101),(R (R Z6188 u24 24) u88 88),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2841,(R (R Z7333 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z501,Z3879,Z501,Z501⟩,⟨(R u27 Z1395 27),Z5282,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2198 108),Z6754,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7685 u24 24) u88 88),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z694 u16 16),Z4328,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1538,Z5472,Z1538,Z1538⟩,⟨(R Z2430 u112 112),Z6911,(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3211⟩,⟨⟨Z906,Z4648,Z906,Z906⟩,⟨Z1760,Z5775,Z1760,Z1760⟩,⟨Z2661,(R Z7091 u116 116),Z2661,Z2661⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z945 27),Z4728,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1822,Z5829,Z1822,Z1822⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7140,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3750,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5158 u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2000 101),(R (R Z6460 u24 24) u88 88),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2925 57),(R (R Z7509 u24 24) u88 88),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z565,Z4120,Z565,Z565⟩,⟨(R Z1469 u21 21),(R Z5366 u112 112),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2276,(R (R Z6823 u24 24) u88 88),Z2276,Z2276⟩,(R u57 Z3118 57)⟩,⟨⟨Z717,Z4440,Z717,Z717⟩,⟨(R u27 Z1570 27),Z5550,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2557,(R (R Z6971 u24 24) u88 88),Z2557,Z2557⟩,Z3268⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3570,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1011 u24 24),Z5073,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1880 37),Z5864,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2777,Z7178,Z2777,Z2777⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3816,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1353,Z5179,Z1353,Z1353⟩,⟨(R u121 Z2106 121),(R (R Z6486 u24 24) u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2942 121),(R (R Z7640 u24 24) u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4188,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1505,(R Z5401 u112 112),Z1505,Z1505⟩,⟨Z2339,Z6850,Z2339,Z2339⟩,Z3173⟩,⟨⟨Z761,Z4512,Z761,Z761⟩,⟨(R Z1629 u16 16),Z5674,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2592,(R Z6997 u116 116),Z2592,Z2592⟩,Z3284⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5093,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1910 37),Z6080,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2805,Z7242,Z2805,Z2805⟩⟩,⟨⟨Z475,Z3860,Z475,Z475⟩,⟨(R u91 Z1381 91),Z5206,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2156 108),Z6725,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2974 121),(R (R Z7673 u24 24) u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4272,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1521,Z5445,Z1521,Z1521⟩,⟨Z2380,Z6884,Z2380,Z2380⟩,Z3199⟩,⟨⟨(R Z852 u21 21),(R Z4596 u112 112),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5754 u112 112),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2649,(R (R Z7041 u24 24) u88 88),Z2649,Z2649⟩,Z3323⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3665,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1140,Z5128,Z1140,Z1140⟩,⟨Z1958,(R (R Z6248 u24 24) u88 88),Z1958,Z1958⟩,⟨Z2856,(R (R (R Z7339 u24 24) u88 88) u116 116),Z2856,Z2856⟩⟩,⟨⟨Z507,Z3885,Z507,Z507⟩,⟨(R u27 Z1400 27),Z5301,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2222,(R Z6760 u116 116),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7691,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z701 80),Z4348,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1542,Z5479,Z1542,Z1542⟩,⟨Z2434,Z6916,Z2434,Z2434⟩,Z3234⟩,⟨⟨Z918,(R Z4664 u112 112),Z918,Z918⟩,⟨Z1765,Z5780,Z1765,Z1765⟩,⟨Z2665,(R (R Z7109 u24 24) u88 88),Z2665,Z2665⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3477,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z970 91),Z5020,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 Z1846 108),(R Z5841 u112 112),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7159 u116 116),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z272,Z3758,Z272,Z272⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5163,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R u104 (R Z2059 u72 72) 104) u112 112),(R (R Z6473 u24 24) u88 88),(R (R u104 (R Z2059 u72 72) 104) u112 112),(R (R u104 (R Z2059 u72 72) 104) u112 112)⟩,⟨(R u121 Z2930 121),Z7522,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4140,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1476,Z5377,Z1476,Z1476⟩,⟨(R u101 Z2304 101),(R (R Z6827 u24 24) u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z739,Z4456,Z739,Z739⟩,⟨(R u91 Z1584 91),Z5602,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2565,(R (R Z6977 u24 24) u88 88),Z2565,Z2565⟩,Z3272⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3579,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,Z5079,Z1029,Z1029⟩,⟨(R u101 Z1889 101),(R (R Z5981 u24 24) u88 88),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2784,Z7205,Z2784,Z2784⟩⟩,⟨⟨Z406,Z3823,Z406,Z406⟩,⟨Z1357,Z5183,Z1357,Z1357⟩,⟨Z2126,(R (R Z6491 u24 24) u88 88),Z2126,Z2126⟩,⟨Z2946,(R (R Z7646 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z639,Z4208,Z639,Z639⟩,⟨Z1509,Z5405,Z1509,Z1509⟩,⟨Z2345,Z6869,Z2345,Z2345⟩,Z3180⟩,⟨⟨Z776,(R Z4528 u112 112),Z776,Z776⟩,⟨(R u80 Z1635 80),Z5685,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2600,Z7004,Z2600,Z2600⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1113,Z5097,Z1113,Z1113⟩,⟨(R u37 Z1914 37),Z6098,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2827,Z7254,Z2827,Z2827⟩⟩,⟨⟨Z484,Z3864,Z484,Z484⟩,⟨(R u91 Z1385 91),Z5219,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2161,Z6731,Z2161,Z2161⟩,⟨(R u121 Z2978 121),(R (R Z7677 u24 24) u88 88),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z678,Z4292,Z678,Z678⟩,⟨Z1530,Z5458,Z1530,Z1530⟩,⟨Z2389,Z6891,Z2389,Z2389⟩,Z3203⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4612,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1726,Z5763,Z1726,Z1726⟩,⟨Z2653,Z7051,Z2653,Z2653⟩,Z3339⟩⟩,⟨⟨⟨Z175,Z3697,Z175,Z175⟩,⟨(R (R Z1169 u21 21) u24 24),Z5133,(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,⟨(R u37 Z1972 37),(R (R Z6354 u24 24) u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2861,Z7347,Z2861,Z2861⟩⟩,⟨⟨Z511,Z4064,Z511,Z511⟩,⟨(R u27 Z1404 27),Z5319,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2257 108),(R (R Z6767 u24 24) u88 88),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3074,Z7700,Z3074,Z3074⟩⟩,⟨⟨Z705,Z4364,Z705,Z705⟩,⟨Z1546,Z5487,Z1546,Z1546⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),Z6922,(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,Z3246⟩,⟨⟨Z925,Z4680,Z925,Z925⟩,⟨Z1788,Z5785,Z1788,Z1788⟩,⟨Z2670,(R (R Z7115 u24 24) u88 88),Z2670,Z2670⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3439,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z931,Z4700,Z931,Z931⟩,⟨Z1811,(R Z5800 u112 112),Z1811,Z1811⟩,⟨(R u37 Z2708 37),Z7131,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z188 u72 72),Z3719,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 Z1190 85),Z5148,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z6450 u24 24) u88 88),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u104 Z2893 104),(R Z7392 u116 116),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u91 Z544 91),Z4088,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1425 91),Z5346,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2265 108),Z6776,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u108 Z3094 108),Z7761,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4396 u112 112),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u27 Z1554 27),Z5494,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2529 121),Z6931,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3530,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z980 91),Z5064,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 Z1857 104),Z5853,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2762,Z7164,Z2762,Z2762⟩⟩,⟨⟨(R Z298 u69 69),Z3780,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1330,Z5171,Z1330,Z1330⟩,⟨(R u57 Z2067 57),(R (R (R Z6479 u24 24) u88 88) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2935 121),Z7554,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4160,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u85 Z1493 85),Z5384,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2316 101),Z6837,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u80 Z753 80),Z4480,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1592 91),Z5646,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,Z6982,Z2585,Z2585⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1041 u88 88) u116 116),Z5085,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u101 Z1895 101),Z6036,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2796,(R (R Z7232 u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z441 65),Z3835,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1371 27),Z5190,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2140 u44 44),Z6584,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2951 57),(R (R Z7651 u24 24) u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z647,Z4236,Z647,Z647⟩,⟨Z1514,(R Z5424 u112 112),Z1514,Z1514⟩,⟨Z2354,Z6875,Z2354,Z2354⟩,Z3192⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4548,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u80 Z1651 80),Z5707,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2639,(R Z7023 u116 116),Z2639,Z2639⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1127 85),Z5109,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),(R Z6156 u116 116),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2837,Z7310,Z2837,Z2837⟩⟩,⟨⟨Z497,Z3875,Z497,Z497⟩,⟨(R u91 Z1391 91),Z5272,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2193 u44 44),Z6750,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2998,(R (R (R Z7682 u24 24) u88 88) u116 116),Z2998,Z2998⟩⟩,⟨⟨Z689,Z4312,Z689,Z689⟩,⟨Z1535,Z5468,Z1535,Z1535⟩,⟨Z2406,Z6906,Z2406,Z2406⟩,Z3208⟩,⟨⟨Z896,Z4632,Z896,Z896⟩,⟨Z1737,(R Z5772 u112 112),Z1737,Z1737⟩,⟨Z2658,Z7086,Z2658,Z2658⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z4716,Z935,Z935⟩,⟨Z1817,Z5816,Z1817,Z1817⟩,⟨(R u101 Z2729 101),Z7135,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z192 u72 72),Z3745,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1254,Z5154,Z1254,Z1254⟩,⟨(R u101 Z1997 101),(R (R Z6456 u24 24) u88 88),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2917 57),(R (R Z7506 u24 24) u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4104,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1429 91),Z5357,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z6818 u24 24) u88 88),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,(R u57 Z3106 57)⟩,⟨⟨Z714,Z4424,Z714,Z714⟩,⟨(R u27 Z1564 27),Z5498,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2547,(R Z6955 u116 116),Z2547,Z2547⟩,Z3265⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,Z5070,Z999,Z999⟩,⟨(R u37 Z1876 37),Z5861,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2774,Z7172,Z2774,Z2774⟩⟩,⟨⟨Z326,Z3810,Z326,Z326⟩,⟨Z1350,(R Z5176 u112 112),Z1350,Z1350⟩,⟨(R u121 Z2096 121),(R (R Z6483 u24 24) u88 88),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2939 121),(R (R Z7637 u24 24) u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4176,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1502,Z5395,Z1502,Z1502⟩,⟨Z2325,Z6845,Z2325,Z2325⟩,Z3168⟩,⟨⟨(R u80 Z758 80),Z4496,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1606,Z5670,Z1606,Z1606⟩,⟨(R Z2589 u116 116),Z6992,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3281⟩⟩,⟨⟨⟨Z88,Z3614,Z88,Z88⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5090,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1901 101),(R (R Z6055 u24 24) u88 88),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2802,(R (R Z7236 u24 24) u88 88),Z2802,Z2802⟩⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨(R u91 Z1378 91),Z5199,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2150,Z6714,Z2150,Z2150⟩,⟨(R u57 Z2955 57),(R (R Z7657 u24 24) u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4256,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1518,Z5437,Z1518,Z1518⟩,⟨(R Z2377 u112 112),(R Z6879 u116 116),(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3196⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),Z4576,(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5736 u112 112),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2645 u116 116),Z7030,(R Z2645 u116 116),(R Z2645 u116 116)⟩,(R Z3316 u112 112)⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3651,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u85 Z1131 85),Z5116,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1939 101),Z6216,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2845,(R (R Z7334 u24 24) u88 88),Z2845,Z2845⟩⟩,⟨⟨Z504,Z3880,Z504,Z504⟩,⟨(R u27 Z1397 27),Z5283,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2201 108),Z6755,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7686 u24 24) u88 88),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z698 80),Z4336,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1539,(R Z5474 u112 112),Z1539,Z1539⟩,⟨(R Z2431 u112 112),Z6912,(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3219⟩,⟨⟨Z908,(R Z4652 u112 112),Z908,Z908⟩,⟨Z1761,Z5776,Z1761,Z1761⟩,⟨Z2662,Z7092,Z2662,Z2662⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z954 27),Z4732,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1828,Z5835,Z1828,Z1828⟩,⟨(R u101 Z2738 101),Z7142,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3754,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5159,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u104 Z2043 104),(R (R Z6469 u24 24) u88 88),(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨(R u57 Z2926 57),(R (R Z7510 u24 24) u88 88),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z586 u16 16),Z4124,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1470,Z5367,Z1470,Z1470⟩,⟨(R u37 Z2278 37),(R (R Z6824 u24 24) u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z722,(R Z4444 u112 112),Z722,Z722⟩,⟨(R u27 Z1571 27),Z5587,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2558,(R (R Z6972 u24 24) u88 88),Z2558,Z2558⟩,Z3269⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1013,Z5074,Z1013,Z1013⟩,⟨(R u37 Z1882 37),Z5865,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2778,Z7182,Z2778,Z2778⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3817,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1354,Z5180,Z1354,Z1354⟩,⟨Z2112,(R (R Z6488 u24 24) u88 88),Z2112,Z2112⟩,⟨(R u121 Z2943 121),(R (R Z7641 u24 24) u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4196,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1506,(R Z5402 u112 112),Z1506,Z1506⟩,⟨Z2341,Z6851,Z2341,Z2341⟩,Z3174⟩,⟨⟨Z765,Z4516,Z765,Z765⟩,⟨(R (R Z1630 u16 16) u24 24),Z5675,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R Z2593 u116 116),Z6999,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5094,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1911 37),Z6084,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2806,Z7251,Z2806,Z2806⟩⟩,⟨⟨Z478,Z3861,Z478,Z478⟩,⟨(R u91 Z1382 91),Z5212,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2157 108),Z6726,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2975 121),(R (R (R Z7674 u24 24) u88 88) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z671,Z4276,Z671,Z671⟩,⟨Z1527,(R Z5447 u112 112),Z1527,Z1527⟩,⟨(R Z2381 u112 112),Z6885,(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3200⟩,⟨⟨(R u65 Z859 65),Z4600,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5755,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2650,Z7043,Z2650,Z2650⟩,Z3326⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3666,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1141,Z5129,Z1141,Z1141⟩,⟨(R u37 Z1969 37),Z6250,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2858,(R (R Z7340 u24 24) u88 88),Z2858,Z2858⟩⟩,⟨⟨Z508,Z3910,Z508,Z508⟩,⟨(R u27 Z1401 27),Z5305,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2251 108),Z6761,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7693 u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z702,Z4352,Z702,Z702⟩,⟨Z1543,(R Z5481 u112 112),Z1543,Z1543⟩,⟨Z2438,Z6918,Z2438,Z2438⟩,Z3236⟩,⟨⟨Z920,(R Z4668 u112 112),Z920,Z920⟩,⟨Z1773,Z5781,Z1773,Z1773⟩,⟨Z2666,(R (R Z7112 u24 24) u88 88),Z2666,Z2666⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3483,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z971 91),(R Z5041 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5846 u112 112),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7160,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3760,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5164,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u104 (R Z2060 u72 72) 104),(R (R Z6474 u24 24) u88 88),(R u104 (R Z2060 u72 72) 104),(R u104 (R Z2060 u72 72) 104)⟩,⟨(R u121 Z2931 121),Z7525,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4144,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u85 Z1481 85),Z5378,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2307 101),(R (R Z6828 u24 24) u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z745 u16 16),Z4460,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u91 Z1585 91),Z5616,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2573,(R (R (R Z6978 u24 24) u88 88) u116 116),Z2573,Z2573⟩,Z3273⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1036 u88 88),(R Z5081 u112 112),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1890 101),(R (R Z5982 u24 24) u88 88),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2788,Z7212,Z2788,Z2788⟩⟩,⟨⟨(R u1 Z411 1),Z3824,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1358,Z5184,Z1358,Z1358⟩,⟨Z2134,(R (R Z6492 u24 24) u88 88),Z2134,Z2134⟩,⟨(R u57 Z2947 57),(R (R Z7647 u24 24) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z640,Z4212,Z640,Z640⟩,⟨Z1510,Z5406,Z1510,Z1510⟩,⟨Z2348,(R Z6870 u116 116),Z2348,Z2348⟩,Z3181⟩,⟨⟨(R u80 Z804 80),Z4532,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1636,(R Z5691 u112 112),Z1636,Z1636⟩,⟨Z2604,(R Z7005 u116 116),Z2604,Z2604⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,Z5098,Z1114,Z1114⟩,⟨(R u37 Z1915 37),Z6100,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2829,(R Z7279 u116 116),Z2829,Z2829⟩⟩,⟨⟨Z485,Z3866,Z485,Z485⟩,⟨(R u91 Z1387 91),Z5220,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2162,Z6734,Z2162,Z2162⟩,⟨(R u121 Z2979 121),(R (R (R Z7678 u24 24) u88 88) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z679,Z4296,Z679,Z679⟩,⟨Z1531,Z5464,Z1531,Z1531⟩,⟨Z2392,Z6898,Z2392,Z2392⟩,Z3204⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4616,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1733,Z5766,Z1733,Z1733⟩,⟨Z2654,(R (R Z7056 u24 24) u88 88),Z2654,Z2654⟩,Z3341⟩⟩,⟨⟨⟨Z176,Z3708,Z176,Z176⟩,⟨(R u85 Z1186 85),Z5134,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1973 37),(R (R Z6356 u24 24) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2864,(R Z7358 u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u27 Z518 27),Z4068,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1421 91),(R Z5320 u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2258 108),Z6769,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R Z3075 u44 44),(R Z7737 u116 116),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z706,Z4368,Z706,Z706⟩,⟨Z1548,(R Z5488 u112 112),Z1548,Z1548⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),Z6923,(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,Z3247⟩,⟨⟨Z927,Z4684,Z927,Z927⟩,⟨Z1791,Z5786,Z1791,Z1791⟩,⟨Z2673,(R (R Z7116 u24 24) u88 88),Z2673,Z2673⟩,Z3433⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31135 ok31135)
