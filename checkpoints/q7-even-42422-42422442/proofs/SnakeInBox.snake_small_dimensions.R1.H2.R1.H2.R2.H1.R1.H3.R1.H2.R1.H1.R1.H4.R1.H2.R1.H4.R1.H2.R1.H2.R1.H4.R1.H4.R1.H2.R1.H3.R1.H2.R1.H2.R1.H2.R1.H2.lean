import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s29780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 57349) (lf 57349)) (node (lf 15503581351) (lf 15033171992) (lf 15503581351) (lf 15503581351)) (node (lf 117111747322053) (lf 1004396186398179364) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 8781415881189735350308) (lf 843877) (lf 843877))) (node (node (lf 9731907719) (lf 3359063) (lf 9731907719) (lf 9731907719)) (node (lf 130303739125925) (lf 1144001175226859550) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 8707800026287440527368) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404873) (lf 8707664940288851722288) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44531361898509) (lf 112163272884252) (lf 44531361898509) (lf 44531361898509)) (node (lf 62125695688721) (lf 442420) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709085573265) (lf 792721504877281294) (lf 123709085573265) (lf 123709085573265)) (lf 9372026984762366017742)) (node (node (lf 3959660571) (lf 927820693310439440) (lf 3959660571) (lf 3959660571)) (node (lf 103916399583387) (lf 12483231802) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 855774099891798052) (lf 1777753) (lf 1777753)) (lf 8121147497))) (node (node (node (lf 1335431) (lf 3457327) (lf 1335431) (lf 1335431)) (node (lf 15637717129) (lf 1080959575597105180) (lf 15637717129) (lf 15637717129)) (node (lf 15503843527) (lf 1062972120223285308) (lf 15503843527) (lf 15503843527)) (node (lf 1925315) (lf 8707709969688055742500) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3178857) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 95669054717996) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 855771899526365196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846282987) (lf 8707709977384637136946) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697059465) (lf 1008901984982138926) (lf 114908697059465) (lf 114908697059465)) (node (lf 132503030833297) (lf 1144026463994478644) (lf 132503030833297) (lf 132503030833297)) (node (lf 696403) (lf 738678309751390228) (lf 696403) (lf 696403)) (lf 62129722695729)) (node (node (lf 1302559) (lf 116557896908816) (lf 1302559) (lf 1302559)) (node (lf 33539064438813) (lf 131955086458956) (lf 33539064438813) (lf 33539064438813)) (node (lf 1007709) (lf 882798996190953514) (lf 1007709) (lf 1007709)) (lf 1148555360443678942))) (node (node (node (lf 2483200005) (lf 3506487) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649227) (lf 1080976068271767580) (lf 102816082649227) (lf 102816082649227)) (node (lf 99135754527527676485877768) (lf 8707529810309797806088) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6778560549) (lf 8707664934791293583398) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835717) (lf 3228021) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049810447) (lf 8855392013067104190508) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532684431) (lf 6494019602851450667020) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823917) (lf 8707800054874742849596) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10134659219) (lf 14228414548) (lf 10134659219) (lf 10134659219)) (node (lf 102266595197074) (lf 102262634922038) (lf 102266595197074) (lf 102266595197074)) (node (lf 134704738771093) (lf 8560027921910960783380) (lf 134704738771093) (lf 134704738771093)) (lf 8892402629997261095088)) (node (node (lf 10805829777) (lf 1008893184392282136) (lf 10805829777) (lf 10805829777)) (node (lf 11732696719070832541742) (lf 139652204838996) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1663131) (lf 936846589766008882) (lf 1663131) (lf 1663131)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3293511) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723179) (lf 95668115193886) (lf 59927477723179) (lf 59927477723179)) (node (lf 5302231115) (lf 6936768480020026228744) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 6936777505910978658346) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365063) (lf 107212047613968) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971431) (lf 102266258800686) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395977) (lf 8707664920497642422284) (lf 53331750395977) (lf 53331750395977)) (lf 110620845065368920025317422)) (node (node (lf 14228299908) (lf 79172890492944) (lf 14228299908) (lf 14228299908)) (node (lf 11363716799950764785684) (lf 16107044918) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 974919) (lf 7231970434992514236436) (lf 974919) (lf 974919)) (lf 13724918087123332661300)) (node (node (lf 10773132750418740527108) (lf 426008) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819243169) (lf 1004399483322499084) (lf 12819243169) (lf 12819243169)) (node (lf 778271) (lf 1062963872007028816) (lf 778271) (lf 778271)) (lf 3375385)))) (node (node (node (node (lf 155655) (lf 3326245) (lf 155655) (lf 155655)) (node (lf 11208532105) (lf 17046683672) (lf 11208532105) (lf 11208532105)) (node (lf 125908377247941) (lf 1062972118612672548) (lf 125908377247941) (lf 125908377247941)) (node (lf 942187) (lf 7010555471708161441828) (lf 942187) (lf 942187))) (node (node (lf 13490069641) (lf 3359067) (lf 13490069641) (lf 13490069641)) (node (lf 130304812916909) (lf 112160789856286) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323589) (lf 9003074032256896827400) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145189) (lf 8560136023695180660784) (lf 16175145189) (lf 16175145189))) (node (node (lf 26939175837705) (lf 1597468) (lf 26939175837705) (lf 26939175837705)) (node (lf 11216124826914795126800) (lf 102262634922036) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912724066449) (lf 6936714440123032567822) (lf 114912724066449) (lf 114912724066449)) (lf 1974385)) (node (node (lf 10671579283) (lf 1143993478645448720) (lf 10671579283) (lf 10671579283)) (node (lf 138001528610987) (lf 113263120072776) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288969) (lf 1062939682751217700) (lf 6510288969) (lf 6510288969)) (lf 8523833403))) (node (node (node (lf 1597579) (lf 3326257) (lf 1597579) (lf 1597579)) (node (lf 1044931881714614408) (lf 109955995041820) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535120453701) (lf 720652915320127496) (lf 44535120453701) (lf 44535120453701)) (node (lf 1597603) (lf 8707800041680603316260) (lf 1597603) (lf 1597603))) (node (node (lf 24740957921293) (lf 3342697) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026184060971) (lf 94566053478444) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028331806735) (lf 6125057699778824273932) (lf 61028331806735) (lf 61028331806735)) (node (lf 15772246187) (lf 8707908135768241799218) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697043081) (lf 1597492) (lf 114908697043081) (lf 114908697043081)) (node (lf 16174686353) (lf 1144027563506122804) (lf 16174686353) (lf 16174686353)) (node (lf 1728707) (lf 801728704534691860) (lf 1728707) (lf 1728707)) (lf 7584161873)) (node (node (lf 10551960982613777367054) (lf 131951059927056) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12685107373) (lf 116562057658446) (lf 12685107373) (lf 12685107373)) (node (lf 679963) (lf 1098971778305130538) (lf 679963) (lf 679963)) (lf 9408965512754617893054))) (node (node (node (lf 10000343173) (lf 3178813) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 13825064988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 792721504474628104) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 8560136018197622521894) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891648401546) (lf 3408249) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 61027123585039) (lf 1080958476622889004) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092016033906830) (lf 8560054939110678544396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218402152620) (lf 8781695117560772362300) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013756563) (lf 15033983072) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376418857106) (lf 13422362678) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470204565) (lf 8707610881700160389140) (lf 134704470204565) (lf 134704470204565)) (lf 1990771)) (node (node (lf 123156108132496) (lf 954857684640038936) (lf 123156108132496) (lf 123156108132496)) (node (lf 17114325179) (lf 1144037459111116896) (lf 17114325179) (lf 17114325179)) (node (lf 6510321741) (lf 882808891795603516) (lf 6510321741) (lf 6510321741)) (lf 3326217))) (node (node (node (lf 10134610055) (lf 3375437) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416805) (lf 918821190502875166) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 8707664918298619166728) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 7231970447087142141994) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124972175) (lf 918841536031588368) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015105872015) (lf 8855446057362144362542) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843418129) (lf 8560136003903971360780) (lf 62127843418129) (lf 62127843418129)) (lf 132507192090799)) (node (node (lf 3691241495) (lf 774698304234946576) (lf 3691241495) (lf 3691241495)) (node (lf 11437512780695877238806) (lf 8855337977568157040698) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777875) (lf 8781496937186935144468) (lf 1777875) (lf 1777875)) (lf 134706416615636)) (node (node (lf 88255274414894044026257412) (lf 139646432886808) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 104466222547104) (lf 87970863013908) (lf 104466222547104) (lf 104466222547104)) (node (lf 1826975) (lf 1071984265401319528) (lf 1826975) (lf 1826975)) (lf 3522841)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815463) (lf 10603446300) (lf 15637815463) (lf 15637815463)) (node (lf 8412670170696942895236) (lf 1004406082405629994) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 9002803831672416895012) (lf 1925349) (lf 1925349))) (node (node (lf 2885787659) (lf 3440993) (lf 2885787659) (lf 2885787659)) (node (lf 130303739076749) (lf 9371900839435329765406) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 6493920523659648335884) (lf 130306155323533) (lf 130306155323533)) (node (lf 1925227) (lf 8707718983484380266544) (lf 1925227) (lf 1925227))) (node (node (lf 10035389073414974177288) (lf 10940039198) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1450159) (lf 1080973869248479284) (lf 1450159) (lf 1450159)) (node (lf 132506252353737) (lf 6936777490517815869454) (lf 132506252353737) (lf 132506252353737)) (lf 62129856946225)) (node (node (lf 12550627467) (lf 102264245534736) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 131954818023496) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973286937) (lf 792724804620124198) (lf 5973286937) (lf 5973286937)) (lf 16846315707))) (node (node (node (lf 1089541) (lf 3277107) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 426012) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259986953) (lf 8559919828922833928200) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 6567806593440074252326) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000833945388945089052676) (lf 3342701) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637904994319) (lf 94566053494828) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929432590) (lf 6936714439023520940044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429734148749317144620) (lf 8707718990081450033212) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 6493974569610265067656) (lf 13087752250) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 63225878454323) (lf 16107044916) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327135043605) (lf 936836693356052500) (lf 64327135043605) (lf 64327135043605)) (lf 132507192107241)) (node (node (lf 105014166282383) (lf 3489890328) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638576148511) (lf 9372026966613175435342) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810635) (lf 882802294725836848) (lf 1810635) (lf 1810635)) (lf 8121098337))) (node (node (node (lf 11074117765) (lf 3277119) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 15033171996) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595131529) (lf 936836692550746120) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 9003074048749571244070) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603766799) (lf 3187075) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524510351) (lf 837765192095268910) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434573) (lf 6567833600744187363340) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080994217999302828) (lf 9003074061943710777406) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 46731190542357) (lf 79168327057424) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140480991253) (lf 1144026463994478646) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 6936768486617095995412) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443662515)) (node (node (lf 417827) (lf 11677319192) (lf 417827) (lf 417827)) (node (lf 105015911243935) (lf 17046683768) (lf 105015911243935) (lf 105015911243935)) (node (lf 6241755165) (lf 1071960076145508412) (lf 6241755165) (lf 6241755165)) (lf 3162383))) (node (node (node (lf 13356032135) (lf 3457359) (lf 13356032135) (lf 13356032135)) (node (lf 33538124849165) (lf 10603626526) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551710789) (lf 8560136001704948105224) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870068535266164902) (lf 8781496949281563050026) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600770206283894702214) (lf 107212987154456) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7010555477762724118670) (lf 9372026949020989390894) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192721) (lf 8560172032700990390284) (lf 62128917192721) (lf 62128917192721)) (lf 140203907735759)) (node (node (lf 1261021641035644936) (lf 783705503489703952) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 34638710399019) (lf 113262180548666) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777815) (lf 7674728321559367811092) (lf 1777815) (lf 1777815)) (lf 8121147507)) (node (node (lf 1026915284114751620) (lf 954873077803057176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 1098959680724262932) (lf 1630403) (lf 1630403)) (node (lf 123709890961617) (lf 6936723459416915230756) (lf 123709890961617) (lf 123709890961617)) (lf 3522845)))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 1335429) (lf 1335429)) (node (lf 1450149) (lf 95661001654300) (lf 1450149) (lf 1450149)) (node (lf 98531217785703672605851654) (lf 1044951124644003900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 7010609514903689986084) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3195235) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 10604183582) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629901) (lf 765699906978791436) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040960235) (lf 8781713125362212110384) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520417992845) (lf 918828887084392492) (lf 88520417992845) (lf 88520417992845)) (node (lf 1450157) (lf 927853678659469364) (lf 1450157) (lf 1450157)) (node (lf 8265082710607389065360) (lf 8560136005003482988558) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 7584211025)) (node (node (lf 10478164980977407000588) (lf 918813496874467344) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227823600260169882) (lf 116561923440716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272265) (lf 1071947981517602854) (lf 15101272265) (lf 15101272265)) (lf 8523735103))) (node (node (node (lf 4630585349) (lf 3522869) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 1080973869248479260) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259970569) (lf 720657313366704136) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 7674638259462424887334) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787531) (lf 3285391) (lf 112709673787531) (lf 112709673787531)) (node (lf 25841409253391) (lf 8855355984270085161004) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967751) (lf 8707601870102859120652) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057873101) (lf 8707746011679214305340) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7674638256168252833928) (lf 954875284275494988) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 92487031301390908245950482) (lf 17046683700) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510599237829) (lf 6272631656766815633428) (lf 121510599237829) (lf 121510599237829)) (lf 132507057856721)) (node (node (lf 8191210140627843104918) (lf 86864908501016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638307647519) (lf 9371954912317672259668) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056415) (lf 1071953479075741744) (lf 2056415) (lf 2056415)) (lf 3195139))) (node (node (node (lf 13221798021) (lf 3195205) (lf 13221798021) (lf 13221798021)) (node (lf 33538124898341) (lf 983068) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560226109437932765320) (lf 6936723444023752441864) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892455) (lf 7674638261661448142890) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723237347941498886) (lf 3383707) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403519221927) (lf 1080959575597154350) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523123217) (lf 8560081960708442816524) (lf 44535523123217) (lf 44535523123217)) (lf 62129856700463)) (node (node (lf 10000416900) (lf 79168327090192) (lf 10000416900) (lf 10000416900)) (node (lf 64325524299813) (lf 14227767350) (lf 64325524299813) (lf 64325524299813)) (node (lf 974937) (lf 9002803822876323872788) (lf 974937) (lf 974937)) (lf 9224480056519836713138)) (node (node (lf 1466531) (lf 112155286732824) (lf 1466531) (lf 1466531)) (node (lf 1564861) (lf 950373879711924232) (lf 1564861) (lf 1564861)) (node (lf 123160135106764) (lf 1044939577892864062) (lf 123160135106764) (lf 123160135106764)) (lf 3522833))) (node (node (node (lf 9740205138888510980100) (lf 3391829) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 954849988058726430) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 7674701293364533772296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960349040712) (lf 8781713122063677227050) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7600842271574514024582) (lf 1597464) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781505959783715618958) (lf 112155286749236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858316945) (lf 9003074034455920082956) (lf 114912858316945) (lf 114912858316945)) (lf 140203773485231)) (node (node (lf 1261056275853262856) (lf 95667175669776) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 94905178124558541550600218) (lf 9371900854828492554298) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 765702107344224292) (lf 2023623) (lf 2023623)) (lf 8523800631)) (node (node (lf 10847144907794593103878) (lf 1008922871206674456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926090784102505085681668) (lf 122607493185586) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8302034753247350751392) (lf 7010528450110397169700) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3473695))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 131949449314328) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907840344261) (lf 1004399484933111844) (lf 125907840344261) (lf 125907840344261)) (node (lf 876645) (lf 9002776810074652622884) (lf 876645) (lf 876645))) (node (node (lf 13490004103) (lf 3424599) (lf 13490004103) (lf 13490004103)) (node (lf 103915460059277) (lf 7822257243650597011486) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886871749) (lf 8781587002582412951560) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145191) (lf 7010609521500759752752) (lf 16175145191) (lf 16175145191))) (node (node (lf 26939175854089) (lf 116559171977244) (lf 26939175854089) (lf 26939175854089)) (node (lf 62125695672337) (lf 918836583665713204) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595473) (lf 846764700405825550) (lf 132505178595473) (lf 132505178595473)) (lf 9372026984762366017710)) (node (node (lf 2080595987) (lf 1080943082922737680) (lf 2080595987) (lf 2080595987)) (node (lf 138001394393259) (lf 1144016568390189114) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510288981) (lf 882795697656070180) (lf 6510288981) (lf 6510288981)) (lf 8121131113))) (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (node (lf 1450121) (lf 11677319196) (lf 1450121) (lf 1450121)) (node (lf 13893165191) (lf 1071972722408276028) (lf 13893165191) (lf 13893165191)) (node (lf 1925283) (lf 8781496945983028166692) (lf 1925283) (lf 1925283))) (node (node (lf 11476885643) (lf 3211625) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349415) (lf 837764092583641132) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854107422429315212) (lf 936836692819181580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 9002857882564526833714) (lf 16040943819) (lf 16040943819))) (node (node (lf 114909770817679) (lf 11678277678) (lf 114909770817679) (lf 114909770817679)) (node (lf 1450129) (lf 1080977167783411764) (lf 1450129) (lf 1450129)) (node (lf 942163) (lf 747685509006147604) (lf 942163) (lf 942163)) (lf 7584194641)) (node (node (lf 10551960965571011592206) (lf 8855446040869469945872) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 33538661785629) (lf 9372026965513663807564) (lf 33538661785629) (lf 33538661785629)) (node (lf 761883) (lf 1044928582776586282) (lf 761883) (lf 761883)) (lf 1148555360443547838))) (node (node (node (lf 4630683653) (lf 3359035) (lf 4630683653) (lf 4630683653)) (node (lf 129205167055019) (lf 112158239719452) (lf 129205167055019) (lf 129205167055019)) (node (lf 99135754527527676485861384) (lf 738678308946083848) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906709733) (lf 7010609516003201613862) (lf 15906709733) (lf 15906709733))) (node (node (lf 774698310208405636) (lf 3277173) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637770711055) (lf 116559775957036) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297862) (lf 6567806579146423091212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057627309) (lf 8781587031169715273788) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10403094675) (lf 14228676692) (lf 10403094675) (lf 10403094675)) (node (lf 133053390676130) (lf 12482723894) (lf 133053390676130) (lf 133053390676130)) (node (lf 134705007206597) (lf 8707601874500905631764) (lf 134705007206597) (lf 134705007206597)) (lf 1085498367919390896)) (node (node (lf 123705863954577) (lf 86869471903768) (lf 123705863954577) (lf 123705863954577)) (node (lf 11732696719070832476190) (lf 1080987063925211232) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 2056347) (lf 1062947379332612146) (lf 2056347) (lf 2056347)) (lf 3178761))) (node (node (node (lf 2617368583) (lf 3408201) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964941) (lf 86865042898974) (lf 59926403964941) (lf 59926403964941)) (node (lf 7181295691) (lf 7674638242969750470664) (lf 7181295691) (lf 7181295691)) (node (lf 16577798375) (lf 7010564482205951082538) (lf 16577798375) (lf 16577798375))) (node (node (lf 96216999387271) (lf 878288798419763216) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015105904783) (lf 112161863598126) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535388905489) (lf 7010609501709550452748) (lf 44535388905489) (lf 44535388905489)) (lf 110621361578709332567638062)) (node (node (lf 1237015) (lf 9663905808) (lf 1237015) (lf 1237015)) (node (lf 34638307680295) (lf 1144046255204073526) (lf 34638307680295) (lf 34638307680295)) (node (lf 581655) (lf 7674692292762348781588) (lf 581655) (lf 581655)) (lf 134706416615636)) (node (node (lf 10773348927599370608674) (lf 139646432870424) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1548465) (lf 950362884863918092) (lf 1548465) (lf 1548465)) (node (lf 1843423) (lf 1071971071261786192) (lf 1843423) (lf 1843423)) (lf 3408153)))) (node (node (node (node (lf 548871) (lf 3162407) (lf 548871) (lf 548871)) (node (lf 15637733541) (lf 86864908501020) (lf 15637733541) (lf 15637733541)) (node (lf 117111747289221) (lf 950362886608748582) (lf 117111747289221) (lf 117111747289221)) (node (lf 876611) (lf 7674638258362913259556) (lf 876611) (lf 876611))) (node (node (lf 900799099506311300) (lf 3318163) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577741) (lf 113260301500446) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 720654015100207116) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241481) (lf 8707709976285125509168) (lf 15638241481) (lf 15638241481))) (node (node (lf 44531361882121) (lf 900827138461597726) (lf 44531361882121) (lf 44531361882121)) (node (lf 1369155862660497424) (lf 12482723892) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 132506252353741) (lf 6936723447322287325198) (lf 132506252353741) (lf 132506252353741)) (lf 62129856946281)) (node (node (lf 10671579275) (lf 1080943082922754064) (lf 10671579275) (lf 10671579275)) (node (lf 102816351084699) (lf 116561655005256) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120967257) (lf 1071946882005975076) (lf 8120967257) (lf 8120967257)) (lf 17114816755))) (node (node (node (lf 1335443) (lf 3162419) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 113254932578332) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 6936606350433440595976) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 8707908128071660404772) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143965709) (lf 3178861) (lf 42333143965709) (lf 42333143965709)) (node (lf 34637904994343) (lf 11543150636) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465414) (lf 6272631652368769122316) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 7231979464182001549372) (lf 1941613) (lf 1941613))) (node (node (lf 97317584773261) (lf 1335350) (lf 97317584773261) (lf 97317584773261)) (node (lf 1466419) (lf 116556286296116) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 846764700808478740) (lf 1990867) (lf 1990867)) (lf 7584161841)) (node (node (lf 86441664369572064459407374) (lf 9372026932528314974224) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685099180) (lf 123159127523406) (lf 12685099180) (lf 12685099180)) (node (lf 1007691) (lf 801737501433020464) (lf 1007691) (lf 1007691)) (lf 8523817073))) (node (node (node (lf 11074084997) (lf 3244349) (lf 11074084997) (lf 11074084997)) (node (lf 8633913990596238000266) (lf 116556286296092) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035269) (lf 846764700003172360) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 8707709970787567370278) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891447050372) (lf 3424633) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943850287122169870) (lf 131952938975276) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 8707628891700623392780) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 9003056046445689634876) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220629) (lf 16107724912) (lf 1220629) (lf 1220629)) (node (lf 33538661834789) (lf 1144024264971190326) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002018649834406084) (lf 6494019607249497178132) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7852679219)) (node (node (lf 303139) (lf 1008900880973791256) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 139653010145376) (lf 12819226783) (lf 12819226783)) (node (lf 6510321693) (lf 936852087324147772) (lf 6510321693) (lf 6510321693)) (lf 3178765))) (node (node (node (lf 11208351879) (lf 3391821) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350157) (lf 927828389891833886) (lf 33538393350157) (lf 33538393350157)) (node (lf 15772278987) (lf 7010609499510527197192) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 7674692304856976687146) (lf 16040911015) (lf 16040911015))) (node (node (lf 113811198713999) (lf 10939924496) (lf 113811198713999) (lf 113811198713999)) (node (lf 131404458746023) (lf 123156980039726) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192777) (lf 8707709956493916209164) (lf 62128917192777) (lf 62128917192777)) (lf 140203907735783)) (node (node (lf 10671546515) (lf 7527046280379342618640) (lf 10671546515) (lf 10671546515)) (node (lf 11437512784544503480342) (lf 109963645616186) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827033) (lf 9002857866071852417044) (lf 1827033) (lf 1827033)) (lf 134706416615636)) (node (node (lf 11611185285) (lf 1008908577555300376) (lf 11611185285) (lf 11611185285)) (node (lf 565315) (lf 122606285127700) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 1071986464424575084) (lf 1843297) (lf 1843297)) (lf 3375389)))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 1106053) (lf 1106053)) (node (lf 1368201) (lf 94561490010140) (lf 1368201) (lf 1368201)) (node (lf 8412670172895966150788) (lf 950362887279837232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 6936777502612443775012) (lf 1990885) (lf 1990885))) (node (node (lf 2885804043) (lf 3514795) (lf 2885804043) (lf 2885804043)) (node (lf 130304812884109) (lf 1008893186003435550) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629957) (lf 8707529812508821061644) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 9002866888664269963312) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605750796) (lf 13087522846) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879702673) (lf 109959216431156) (lf 11879702673) (lf 11879702673)) (node (lf 123709085524113) (lf 7010609502809062080526) (lf 123709085524113) (lf 123709085524113)) (lf 7584211049)) (node (node (lf 837756402512576650) (lf 8855337954478412857360) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227824150620029082) (lf 13422755912) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901657) (lf 846768000148668454) (lf 8120901657) (lf 8120901657)) (lf 16846250171))) (node (node (node (lf 872488965) (lf 3391797) (lf 872488965) (lf 872488965)) (node (lf 90068884532267570048622626) (lf 139646432870428) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729796874309) (lf 720654014831771656) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 6936741474914936373286) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000834017446539126980612) (lf 3162479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61027123601455) (lf 11543167020) (lf 61027123601455) (lf 61027123601455)) (node (lf 100949364644899552838074382) (lf 7010501415318493364236) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016382146554406048989228) (lf 8781505966376422457404) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7674638247921714299016) (lf 918844288233209928) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 63225610002451) (lf 1144046255204073524) (lf 63225610002451) (lf 63225610002451)) (node (lf 102762089264516544363790356) (lf 1044923084413141012) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 132507192107217)) (node (node (lf 87421577519247) (lf 131948911755288) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705591) (lf 13825409102) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056413) (lf 936845490254381104) (lf 2056413) (lf 2056413)) (lf 211114689233008))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350187) (lf 131949449314332) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311039013001) (lf 6936714436824497684488) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547813) (lf 6567833617236861780010) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789811215) (lf 3219847) (lf 43432789811215) (lf 43432789811215)) (node (lf 131403519221931) (lf 918829986595897390) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535523155985) (lf 6936768482219049484300) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 9003074065242245660740) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 1080943082922508304) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412517) (lf 1080977167783411766) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 7674638249566820237332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16846348531)) (node (node (lf 1351843) (lf 3624304664) (lf 1351843) (lf 1351843)) (node (lf 140200551866543) (lf 950362884595482632) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101305045) (lf 1098981673909780540) (lf 15101305045) (lf 15101305045)) (lf 3375377))) (node (node (node (lf 1122313) (lf 3490127) (lf 1122313) (lf 1122313)) (node (lf 59927477723173) (lf 1144001175226843166) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162629) (lf 8707709954294892953608) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 8707718980185845383210) (lf 1908841) (lf 1908841))) (node (node (lf 7600842263877932630150) (lf 109964249595928) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651750) (lf 11677925422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858317001) (lf 9002893890470824935436) (lf 114912858317001) (lf 114912858317001)) (lf 140203907735727)) (node (node (lf 10330573011789929414664) (lf 8264925050528321617936) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 33539064487979) (lf 8265096210403906191418) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023635) (lf 8707745989688981749780) (lf 2023635) (lf 2023635)) (lf 8523817079)) (node (node (lf 1368103) (lf 13422362648) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 122606553661476) (lf 1663171) (lf 1663171)) (node (lf 123709890896033) (lf 6494019616045590200356) (lf 123709890896033) (lf 123709890896033)) (lf 3359007)))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1597573) (lf 1597573)) (node (lf 11879620745) (lf 900815587817930780) (lf 11879620745) (lf 11879620745)) (node (lf 13893181639) (lf 1062952873400885308) (lf 13893181639) (lf 13893181639)) (node (lf 1990887) (lf 7231970443788607258660) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3228003) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 139648580960286) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132676) (lf 792721504743063564) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846266603) (lf 9003074054247129382960) (lf 16846266603) (lf 16846266603))) (node (node (lf 97316511015053) (lf 11544059948) (lf 97316511015053) (lf 97316511015053)) (node (lf 16174686381) (lf 1080976068271767604) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906966672) (lf 8707709957593427836942) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 7584210993)) (node (node (lf 10478164998020038606868) (lf 112159850332176) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548349) (lf 8855446073854818779212) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 792727003643379754) (lf 778333) (lf 778333)) (lf 115457101795695841518534718))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1409392645) (lf 1409392645)) (node (lf 96218878664843) (lf 13422362652) (lf 96218878664843) (lf 96218878664843)) (node (lf 57729796874249) (lf 6493920521460625080328) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 8707655927592038826022) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743109) (lf 3342703) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049810471) (lf 112161729380396) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858267791) (lf 8781388846397831544844) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057873069) (lf 8781532987974186729532) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1204243) (lf 13691805772) (lf 1204243) (lf 1204243)) (node (lf 92487031319405306755432466) (lf 900822184887795766) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134705007239381) (lf 6493992585651732906004) (lf 134705007239381) (lf 134705007239381)) (lf 132507057856689)) (node (node (lf 8191210140627843104910) (lf 86865042718744) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216672815) (lf 131955623329876) (lf 69823216672815) (lf 69823216672815)) (node (lf 1728715) (lf 1098975076840013872) (lf 1728715) (lf 1728715)) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 3227973) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 17046683676) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262138234951729288) (lf 7674593206973476683784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944167) (lf 8560081977201117233194) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365067) (lf 3441023) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403519221903) (lf 95665565106222) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192783) (lf 8707655913298387664908) (lf 62128917192783) (lf 62128917192783)) (lf 69826438324303)) (node (node (lf 116558232961156) (lf 918813493921284112) (lf 116558232961156) (lf 116558232961156)) (node (lf 64325524299797) (lf 1144030862041055286) (lf 64325524299797) (lf 64325524299797)) (node (lf 729111) (lf 6936777493816350752788) (lf 729111) (lf 729111)) (lf 2007157)) (node (node (lf 1351717) (lf 113254932578328) (lf 1351717) (lf 1351717)) (node (lf 12819341473) (lf 1004417075240370184) (lf 12819341473) (lf 12819341473)) (node (lf 794719) (lf 1062953976402378814) (lf 794719) (lf 794719)) (lf 3358995))) (node (node (node (lf 9740205143286557491204) (lf 3424597) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304007577771) (lf 1008893184392478750) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344237589254090412032012) (lf 7674728314962298044424) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282196222757368004680) (lf 9003074050948594499626) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1187857) (lf 139651063988248) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 113254932594740) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085573321) (lf 6936642382528994508814) (lf 123709085573321) (lf 123709085573321)) (lf 140203773452495)) (node (node (lf 1261056275853246472) (lf 79168461504528) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105016045559979) (lf 1008908579166224442) (lf 105016045559979) (lf 105016045559979)) (node (lf 1630359) (lf 792723705108496420) (lf 1630359) (lf 1630359)) (lf 17114783987)) (node (node (lf 10847144912192639614982) (lf 116556286296088) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681079912863791333380) (lf 116011228725310) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764448) (lf 7674611236765148987428) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490079))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 155653) (lf 155653)) (node (lf 11879637157) (lf 16107044888) (lf 11879637157) (lf 11879637157)) (node (lf 125908377215173) (lf 950362886474530852) (lf 125908377215173) (lf 125908377215173)) (node (lf 942181) (lf 6567833613938326896676) (lf 942181) (lf 942181))) (node (node (lf 9731907717) (lf 3473751) (lf 9731907717) (lf 9731907717)) (node (lf 130304812884139) (lf 102265185058846) (lf 130304812884139) (lf 130304812884139)) (node (lf 112713566560397) (lf 9002947931467330224136) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257865) (lf 7231970450385677025328) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361898505) (lf 116561319460892) (lf 44531361898505) (lf 44531361898505)) (node (lf 1369121227842879504) (lf 927843783054671924) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709085556937) (lf 855771899660582926) (lf 123709085556937) (lf 123709085556937)) (lf 8855513644349823500462)) (node (node (lf 2080595979) (lf 79172890689552) (lf 2080595979) (lf 2080595979)) (node (lf 105015911276715) (lf 139650460008506) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901717) (lf 936838893184614436) (lf 8120901717) (lf 8120901717)) (lf 13872496543863466164312))) (node (node (node (lf 1204363) (lf 3211569) (lf 1204363) (lf 1204363)) (node (lf 1908913) (lf 3624304668) (lf 1908913) (lf 1908913)) (node (lf 8486430125394151096454) (lf 1071979319478042684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 9002857874867945439268) (lf 1990851) (lf 1990851))) (node (node (lf 13624500363) (lf 3228009) (lf 13624500363) (lf 13624500363)) (node (lf 34637904994347) (lf 918828887084269612) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707854109071898083468) (lf 1062937482385784844) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943787) (lf 8707718984583891894322) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520417976457) (lf 426019) (lf 88520417976457) (lf 88520417976457)) (node (lf 1974449) (lf 113257751363636) (lf 1974449) (lf 1974449)) (node (lf 679955) (lf 765699907515662356) (lf 679955) (lf 679955)) (lf 7584194609)) (node (node (lf 10551960982613777399830) (lf 123154966773776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11658617006051033448476) (lf 13691191372) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 778267) (lf 1062942981286101034) (lf 778267) (lf 778267)) (lf 1148555359906676926))) (node (node (node (lf 4630814725) (lf 3391803) (lf 4630814725) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 13690830876) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128106595147973) (lf 747685508200841224) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580645) (lf 7231970444888118886438) (lf 16443580645) (lf 16443580645))) (node (node (lf 918813498284261508) (lf 3252619) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61027123585063) (lf 1008900882584829996) (lf 61027123585063) (lf 61027123585063)) (node (lf 8191291231262545068174) (lf 6936741460621285212172) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307497500845) (lf 9002947960054632546364) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 1080987068958376032) (lf 12013707411) (lf 12013707411)) (node (lf 133052920774802) (lf 1144016568389681206) (lf 133052920774802) (lf 133052920774802)) (node (lf 121510330671253) (lf 9002749779680795328532) (lf 121510330671253) (lf 121510330671253)) (lf 1085498367650955440)) (node (node (lf 15100813471) (lf 10603446296) (lf 15100813471) (lf 15100813471)) (node (lf 12819325103) (lf 131956428636256) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956932425629850) (lf 1098976176351641650) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227913))) (node (node (node (lf 9597689991) (lf 3424585) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350181) (lf 837756396002246686) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893214411) (lf 6936777487219280986120) (lf 13893214411) (lf 13893214411)) (node (lf 15638257831) (lf 8707664936990316838954) (lf 15638257831) (lf 15638257831))) (node (node (lf 113809185431687) (lf 783715955024183312) (lf 113809185431687) (lf 113809185431687)) (node (lf 131404458746027) (lf 113261375242286) (lf 131404458746027) (lf 131404458746027)) (node (lf 62128917192781) (lf 7231970430594467725324) (lf 62128917192781) (lf 62128917192781)) (lf 110621361578709332299202606)) (node (node (lf 2080579607) (lf 711647909451644944) (lf 2080579607) (lf 2080579607)) (node (lf 65425170161703) (lf 983094) (lf 65425170161703) (lf 65425170161703)) (node (lf 974871) (lf 8560136008302017871892) (lf 974871) (lf 974871)) (lf 16443654372)) (node (node (lf 10773348923200854310916) (lf 123151745204248) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1548449) (lf 1004406080392364044) (lf 1548449) (lf 1548449)) (node (lf 1827023) (lf 1098992669026058320) (lf 1827023) (lf 1827023)) (lf 3424537)))) (node (node (node (node (lf 155659) (lf 3211559) (lf 155659) (lf 155659)) (node (lf 1450151) (lf 86865042718748) (lf 1450151) (lf 1450151)) (node (lf 125908377182341) (lf 1004406082137194534) (lf 125908377182341) (lf 125908377182341)) (node (lf 106994141370981130044981282) (lf 8560081973902582349860) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3375457) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 8265096195010743402526) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960662733) (lf 6936615359831718608908) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145161) (lf 8781496952580097933360) (lf 16175145161) (lf 16175145161))) (node (node (lf 44533509398541) (lf 918841536971112478) (lf 44533509398541) (lf 44533509398541)) (node (lf 1369155862660481040) (lf 918844280247222324) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 123709085556881) (lf 6936741461720796839950) (lf 123709085556881) (lf 123709085556881)) (lf 7584211053)) (node (node (lf 12550660251) (lf 9664118800) (lf 12550660251) (lf 12550660251)) (node (lf 138001260109995) (lf 123158724870216) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288921) (lf 1098968479770247204) (lf 6510288921) (lf 6510288921)) (lf 17114816747))) (node (node (node (lf 1597587) (lf 3195187) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 131948911951900) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 7231754255613330292744) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 8781713118765142343716) (lf 1876069) (lf 1876069))) (node (node (lf 42334217707533) (lf 3195245) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189316623) (lf 1008900880973873196) (lf 26941189316623) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 6493992581253686394892) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 59930564993069) (lf 7674701321951836094524) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 114909770817677) (lf 1597494) (lf 114909770817677) (lf 114909770817677)) (node (lf 32439284441139) (lf 14227767348) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728659) (lf 855771900063236116) (lf 1728659) (lf 1728659)) (lf 62129454063665)) (node (node (lf 88521357615247) (lf 9664659472) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 1080977168320561230) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 846773497706807344) (lf 614427) (lf 614427)) (lf 8523817057))) (node (node (node (lf 13221568645) (lf 3211583) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 14227767324) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912455598217) (lf 855771899257929736) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 8781496947082539794470) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891648401540) (lf 3449251) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524510375) (lf 11543707692) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535523156041) (lf 8781415867995595816972) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994218401956012) (lf 8781713131959281877052) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 46730922074131) (lf 1597560) (lf 46730922074131) (lf 46730922074131)) (node (lf 33538661834773) (lf 1080976068271767606) (lf 33538661834773) (lf 33538661834773)) (node (lf 8117540287063797563540) (lf 6936741465019331723284) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577896691)) (node (node (lf 319523) (lf 11543085080) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 16107110512) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 1044938478381236284) (lf 6241820749) (lf 6241820749)) (lf 3195149))) (node (node (node (lf 13355835527) (lf 3359055) (lf 13355835527) (lf 13355835527)) (node (lf 59927477755949) (lf 1080950779504132126) (lf 59927477755949) (lf 59927477755949)) (node (lf 8634004080183119200394) (lf 7231970428395444469768) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781927) (lf 8560136020396645777450) (lf 16577781927) (lf 16577781927))) (node (node (lf 113811198828687) (lf 13087408144) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403384938639) (lf 1080959576134516782) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750363153) (lf 8781496932788888633356) (lf 53331750363153) (lf 53331750363153)) (lf 132507192058063)) (node (node (lf 10671546503) (lf 774698308798349328) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 9371846811632964010042) (lf 1531963) (lf 1531963)) (node (lf 1777863) (lf 8707718968091217477652) (lf 1777863) (lf 1777863)) (lf 16443539668)) (node (node (lf 15369347237) (lf 12482723864) (lf 15369347237) (lf 15369347237)) (node (lf 581699) (lf 950362885400789012) (lf 581699) (lf 581699)) (node (lf 6510321745) (lf 6272640672762163413028) (lf 6510321745) (lf 6510321745)) (lf 3391773)))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 1138821) (lf 1138821)) (node (lf 1908903) (lf 927836086473162780) (lf 1908903) (lf 1908903)) (node (lf 1630279) (lf 1004406082808283184) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 8707664933691781955620) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3539297) (lf 9597722763) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 123155906297886) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 738678309214519308) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742763) (lf 8707908134668730171440) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605750792) (lf 918828887084204067) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16174686383) (lf 13422362676) (lf 16174686383) (lf 16174686383)) (node (lf 132505178546321) (lf 7231970431693979353102) (lf 132505178546321) (lf 132505178546321)) (lf 62129856913489)) (node (node (lf 33537050976269) (lf 109960827043856) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 139651399532616) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101272277) (lf 855775199403425830) (lf 15101272277) (lf 15101272277)) (lf 1144052310303654074))) (node (node (node (lf 1409359877) (lf 3424565) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 442396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 6936615357632695353352) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 6567833615037838524454) (lf 7047258149) (lf 7047258149))) (node (node (lf 81000834017453136196747268) (lf 3211631) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 61026184060943) (lf 102266124582956) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405666967755) (lf 7231862344203410636812) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429720636300764741676) (lf 7674728343549600366652) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7674638256168252850316) (lf 954873085252239432) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 92484965266054652776169490) (lf 983092) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762974726248130400632852) (lf 1062937482922655764) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507192107185)) (node (node (lf 105014032031887) (lf 8053293080) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576082975) (lf 139651802185806) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810587) (lf 1044931881311469616) (lf 1810587) (lf 1810587)) (lf 3162371))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 16107044892) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769540) (lf 7231862342004387381256) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 6936768498711723900970) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863553039) (lf 3416479) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015240155303) (lf 927837185984856110) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412361) (lf 7010555458514021908492) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 9003074085033454960744) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801187861) (lf 9663873040) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412501) (lf 13825065014) (lf 64324987412501) (lf 64324987412501)) (node (lf 778329) (lf 8560081965106489327636) (lf 778329) (lf 778329)) (lf 16577880243)) (node (node (lf 1368227) (lf 102258474123288) (lf 1368227) (lf 1368227)) (node (lf 140200551866527) (lf 1004406080123928584) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305037) (lf 882809991307231294) (lf 15101305037) (lf 15101305037)) (lf 3440913))) (node (node (node (lf 40133852274697) (lf 3539279) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403915789) (lf 837756396002263070) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 8781496930589865377800) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 8707800044979138199594) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600842271574581174410) (lf 112163272884248) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8781442908838841073806) (lf 139649654702126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085573325) (lf 8707908114877520871436) (lf 123709085573325) (lf 123709085573325)) (lf 132507191861423)) (node (node (lf 1261056275853262868) (lf 8855220860888101011472) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 34638576115755) (lf 954865383637680186) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728663) (lf 8707908119275567382548) (lf 1728663) (lf 1728663)) (lf 8121147447)) (node (node (lf 10846928735012479320070) (lf 13690830872) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1613893) (lf 122606956314666) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 6567806592340562624548) (lf 123709622460577) (lf 123709622460577)) (lf 3408159)))) (node (node (node (node (lf 1138823) (lf 3260715) (lf 1138823) (lf 1138823)) (node (lf 1351817) (lf 918829986595848220) (lf 1351817) (lf 1351817)) (node (lf 15503794375) (lf 1062965523153518652) (lf 15503794375) (lf 15503794375)) (node (lf 1892547) (lf 7674692301558441803812) (lf 1892547) (lf 1892547))) (node (node (lf 10403045515) (lf 3309923) (lf 10403045515) (lf 10403045515)) (node (lf 8707709974640019669132) (lf 783720896652492844) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 801728703997820940) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 7010609522600271380530) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059469) (lf 13087637548) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879686289) (lf 112158239719476) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609906933904) (lf 8781496933888400261134) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 7584194665)) (node (node (lf 10478164998020038606860) (lf 8855364976076177129488) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 33539064504365) (lf 123158993305676) (lf 33539064504365) (lf 33539064504365)) (node (lf 761939) (lf 846770199171924010) (lf 761939) (lf 761939)) (lf 140204578889967))) (node (node (node (lf 2483134469) (lf 3408183) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431499) (lf 927853678659469340) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485877828) (lf 6936642379230459625480) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564549) (lf 9002803832771928522790) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787525) (lf 3482023) (lf 112709673787525) (lf 112709673787525)) (node (lf 34637770743823) (lf 113261241024556) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967695) (lf 9002749775282748817420) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307900154029) (lf 9002893916859104002108) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3422724115) (lf 13825761358) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319406406267060242) (lf 1008908577555300406) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 121510599237781) (lf 6567779561946705330196) (lf 121510599237781) (lf 121510599237781)) (lf 132506789224625)) (node (node (lf 8191210140627843072142) (lf 837756396002066456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823216672799) (lf 14228062292) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056403) (lf 846774597218435122) (lf 2056403) (lf 2056403)) (lf 3252619))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 774706000816341022) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 6936741458422261956616) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 8707655929791062081578) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387275) (lf 3244417) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105904807) (lf 11677368366) (lf 105015105904807) (lf 105015105904807)) (node (lf 53331750412305) (lf 9002803818478277361676) (lf 53331750412305) (lf 53331750412305)) (lf 69826438094895)) (node (node (lf 14228299922) (lf 927820693310242832) (lf 14228299922) (lf 14228299922)) (node (lf 64324987297813) (lf 123153356161078) (lf 64324987297813) (lf 64324987297813)) (node (lf 680007) (lf 9002812830075578630164) (lf 680007) (lf 680007)) (lf 66528305913909)) (node (node (lf 29140078338053) (lf 131948911951896) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564849) (lf 122606285062156) (lf 1564849) (lf 1564849)) (node (lf 778319) (lf 1071961175657136190) (lf 778319) (lf 778319)) (lf 3178773))) (node (node (node (lf 9740205143287027277830) (lf 3490133) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103915460059301) (lf 86869472100382) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947084) (lf 8560172030501967134728) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282196226605860044872) (lf 6936777509209513541680) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 9346855575561) (lf 107212987154460) (lf 9346855575561) (lf 9346855575561)) (node (lf 1450033) (lf 131948911968308) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 7010429358823966933006) (lf 132505178595529) (lf 132505178595529)) (lf 140203773452463)) (node (node (lf 1269787) (lf 837748699420852240) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 123157785346106) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023575) (lf 801730904363253796) (lf 2023575) (lf 2023575)) (lf 17114783975)) (node (node (lf 88859811120685952352403462) (lf 14227767320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 122608701145156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714698912) (lf 8560054952304818077732) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3522847))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 90119) (lf 90119)) (node (lf 1368229) (lf 983064) (lf 1368229) (lf 1368229)) (node (lf 117111478853765) (lf 1004406082002976804) (lf 117111478853765) (lf 117111478853765)) (node (lf 876647) (lf 6936768495413189017636) (lf 876647) (lf 876647))) (node (node (lf 13490004101) (lf 3539287) (lf 13490004101) (lf 13490004101)) (node (lf 130303739125901) (lf 109961766567966) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 8707908112678497615880) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789388489) (lf 7674692308155511570480) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44533509398543) (lf 1335324) (lf 44533509398543) (lf 44533509398543)) (node (lf 1369155862660497452) (lf 1080966172666970164) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 132505178579145) (lf 936836692953399310) (lf 132505178579145) (lf 132505178579145)) (lf 9372022478413690945710)) (node (node (lf 3959676955) (lf 9664102416) (lf 3959676955) (lf 3959676955)) (node (lf 105015911211163) (lf 112163608428616) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385241) (lf 1044925284241702948) (lf 5973385241) (lf 5973385241)) (lf 2056315))) (node (node (node (lf 1335435) (lf 3244337) (lf 1335435) (lf 1335435)) (node (lf 1908873) (lf 102258474123292) (lf 1908873) (lf 1908873)) (node (lf 1646665) (lf 1098994320172548156) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 8707718976887310499876) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 3309929) (lf 1155085) (lf 1155085)) (node (lf 26941189349391) (lf 1080958476085526572) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 1098966279404814348) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 8707746006181656166450) (lf 16846250155) (lf 16846250155))) (node (node (lf 97316510998665) (lf 1335348) (lf 97316510998665) (lf 97316510998665)) (node (lf 16174686353) (lf 13825065012) (lf 16174686353) (lf 16174686353)) (node (lf 1745107) (lf 792721505279934484) (lf 1745107) (lf 1745107)) (lf 62129722499121)) (node (node (lf 10551960982613777399822) (lf 1080943083460100112) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1423171021246464044) (lf 139651667968076) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 680011) (lf 1071950180540858410) (lf 680011) (lf 680011)) (lf 1148553160883421374))) (node (node (node (lf 9463472261) (lf 3506491) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695816810658) (lf 1080977167783411740) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 114912455614601) (lf 765699906710355976) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241477) (lf 7674692302657953431590) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046280383705464964) (lf 3375481) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026049777679) (lf 123156845821996) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297806) (lf 7010528436916257636364) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218402152652) (lf 8707908141265799938108) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12013723795) (lf 15033720928) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376418857106) (lf 1080973869248479286) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134705007206549) (lf 6936723450620822208532) (lf 134705007206549) (lf 134705007206549)) (lf 1085497268139327664)) (node (node (lf 15100813457) (lf 1144001175226662936) (lf 15100813457) (lf 15100813457)) (node (lf 12819325087) (lf 15033368672) (lf 12819325087) (lf 12819325087)) (node (lf 6510321749) (lf 855787294031331388) (lf 6510321749) (lf 6510321749)) (lf 3293449))) (node (node (node (lf 13355786375) (lf 3457353) (lf 13355786375) (lf 13355786375)) (node (lf 26941055082509) (lf 900806791724957726) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 7674647250169005228040) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 7010609518202224869418) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938927759) (lf 900827137522073616) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384971407) (lf 116559910174766) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395921) (lf 7674692288364302270476) (lf 53331750395921) (lf 53331750395921)) (lf 140203907735787)) (node (node (lf 3691192343) (lf 86871082516496) (lf 3691192343) (lf 3691192343)) (node (lf 11437512784544503578646) (lf 17046683702) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038938879508502) (lf 8707709960891962720276) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16443654356)) (node (node (lf 10773348927598900822020) (lf 442392) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1450145) (lf 950362884998135822) (lf 1450145) (lf 1450145)) (node (lf 2089183) (lf 1062977066146562152) (lf 2089183) (lf 2089183)) (lf 3473689)))) (node (node (node (node (lf 548875) (lf 3227943) (lf 548875) (lf 548875)) (node (lf 11879637129) (lf 918821190502694940) (lf 11879637129) (lf 11879637129)) (node (lf 8412634141899923931268) (lf 1004399485335765034) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 8707655926492527198244) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3408225) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884133) (lf 116558836432926) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301325) (lf 720657313635139596) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080992019110461640) (lf 9002857881465015205936) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44533509398537) (lf 954870333990141982) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318524526737) (lf 927851479636181044) (lf 97318524526737) (lf 97318524526737)) (node (lf 132505178579089) (lf 6936768483318561112078) (lf 132505178579089) (lf 132505178579089)) (lf 62129856946257)) (node (node (lf 12550627475) (lf 1143993478645465104) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 1080973869785677896) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8120901705) (lf 765703206855852070) (lf 8120901705) (lf 8120901705)) (lf 17114816699))) (node (node (node (lf 7158066364012550996100) (lf 3227955) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841543503883) (lf 8053489692) (lf 25841543503883) (lf 25841543503883)) (node (lf 44535120453641) (lf 7674476113383164837896) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315726437) (lf 9003074047650059616292) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217805837) (lf 3244397) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060967) (lf 1080958476085542956) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 6567779557548658819084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722466349) (lf 8560145037491505184828) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114909770817673) (lf 12483584058) (lf 114909770817673) (lf 114909770817673)) (node (lf 63225610018867) (lf 15033172020) (lf 63225610018867) (lf 63225610018867)) (node (lf 1744981) (lf 882793497827508244) (lf 1744981) (lf 1744981)) (lf 7583965233)) (node (node (lf 88521357582479) (lf 139647641436176) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576148527) (lf 131955220676686) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825608356753915930) (lf 855780696961564720) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8523751521))) (node (node (node (lf 10000375941) (lf 3244351) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 1080987063388209180) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 882793497022201864) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 9002857875967457067046) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 105015240155307) (lf 139649520484396) (lf 105015240155307) (lf 105015240155307)) (node (lf 53331750412365) (lf 9002776796880513089548) (lf 53331750412365) (lf 53331750412365)) (node (lf 1067481769849749676) (lf 9003074060844199149628) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 29139004497941) (lf 17047249022) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524299827) (lf 13690830902) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002018649834406036) (lf 8707628896098669903892) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846332147)) (node (node (lf 352291) (lf 95661001654296) (lf 352291) (lf 352291)) (node (lf 17114325151) (lf 139654083887216) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 1062952876890751036) (lf 6241820701) (lf 6241820701)) (lf 3244301))) (node (node (node (lf 11208417415) (lf 3440975) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416781) (lf 86869472083998) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 7674692286165279014920) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 8707709972986590625834) (lf 15503777959) (lf 15503777959))) (node (node (lf 6420178585566483398790) (lf 13086457880) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131404458745999) (lf 131953073193006) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843385361) (lf 9002857861673805905932) (lf 62127843385361) (lf 62127843385361)) (lf 132507192058031)) (node (node (lf 86871553228934) (lf 94567664025616) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638710399027) (lf 112162668904506) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023641) (lf 9002866873271107174420) (lf 2023641) (lf 2023641)) (lf 2023543)) (node (node (lf 15369281669) (lf 1144016568389681176) (lf 15369281669) (lf 15369281669)) (node (lf 1614019) (lf 1004406080929234964) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 6494001601647080685604) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440925)))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 1204357) (lf 1204357)) (node (lf 15637733513) (lf 11543085084) (lf 15637733513) (lf 15637733513)) (node (lf 5302198343) (lf 1062972119417978928) (lf 5302198343) (lf 5302198343)) (node (lf 1876131) (lf 9002812838871671652388) (lf 1876131) (lf 1876131))) (node (node (lf 10403029131) (lf 3162467) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488486564) (lf 131951999451166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 747685508469276684) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960491) (lf 8781695110963702595632) (lf 7449960491) (lf 7449960491))) (node (node (lf 79724190736521) (lf 918828892922937388) (lf 79724190736521) (lf 79724190736521)) (node (lf 132503030849681) (lf 1144024264971190324) (lf 132503030849681) (lf 132503030849681)) (node (lf 132506252353681) (lf 7674692289463813898254) (lf 132506252353681) (lf 132506252353681)) (lf 62129856913457)) (node (node (lf 10478020865789331144716) (lf 8855355968876922372112) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9224218816401005428890) (lf 113263388508236) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368585) (lf 936839992696242214) (lf 14564368585) (lf 14564368585)) (lf 2089087))) (node (node (node (lf 2483101701) (lf 3506485) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 12482723868) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166948361) (lf 7674485120582419595272) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852630117) (lf 6936768496512700645414) (lf 7852630117) (lf 7852630117))) (node (node (lf 95117487743115) (lf 3244399) (lf 95117487743115) (lf 95117487743115)) (node (lf 34637770743847) (lf 109962706092076) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858300559) (lf 8560027917512914272268) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429734148748914294828) (lf 8560172059089269456956) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 7674638256168252850312) (lf 13423370312) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 92487031319406406334308386) (lf 139646433427508) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102762974708232082422267924) (lf 1098966279941685268) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 132507192074449)) (node (node (lf 105014031999119) (lf 229400) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705567) (lf 123159530176596) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827019) (lf 1062946279820984368) (lf 1827019) (lf 1827019)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416811) (lf 1144046255204073500) (lf 59926672416811) (lf 59926672416811)) (node (lf 7969930299079227113608) (lf 7674584199774221926408) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9003074085041038983332) (lf 7010555475006696325162) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43433863667727) (lf 3359103) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524477583) (lf 954858784151732270) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434569) (lf 7674638245168773726220) (lf 62127843434569) (lf 62127843434569)) (lf 69826572574767)) (node (node (lf 83418980840616371454885892) (lf 711647907975233552) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33538661720085) (lf 1008922871206674486) (lf 33538661720085) (lf 33538661720085)) (node (lf 729159) (lf 8707655917696434176020) (lf 729159) (lf 729159)) (lf 16846315699)) (node (node (lf 1400995) (lf 109955995041816) (lf 1400995) (lf 1400995)) (node (lf 140200551768223) (lf 855758701561626632) (lf 140200551768223) (lf 140200551768223)) (node (lf 14832804045) (lf 936853186835775550) (lf 14832804045) (lf 14832804045)) (lf 3457297))) (node (node (node (lf 9739988966106397196292) (lf 3375445) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59927477723149) (lf 900806791724974110) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928551661581) (lf 9002857859474782650376) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282196226605860044900) (lf 8707908131370195288106) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 7600842271574581174406) (lf 116561319460888) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715651726) (lf 109955995058228) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178595533) (lf 8781713105571002810380) (lf 132505178595533) (lf 132505178595533)) (lf 140203773485263)) (node (node (lf 10330573011789929414664) (lf 783705508053106704) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 94905178124558541550665754) (lf 116560715481146) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023647) (lf 747687708834709540) (lf 2023647) (lf 2023647)) (lf 7986896951)) (node (node (lf 10847144912193109418018) (lf 13825064984) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 46734412161093) (lf 122607358967856) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764496) (lf 6936741473815424745508) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440927)))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 1204359) (lf 1204359)) (node (lf 1908901) (lf 954858784151683100) (lf 1908901) (lf 1908901)) (node (lf 13490512007) (lf 1062952873400983612) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 8560136017098110894116) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3342691) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 7527055302971760164908) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 846764700271607820) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 8560136024794692288562) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520417992841) (lf 927837191689322542) (lf 88520417992841) (lf 88520417992841)) (node (lf 16174686381) (lf 13690830900) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609772716176) (lf 9002857862773317533710) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 62129722695761)) (node (node (lf 10478164998020038557708) (lf 113259361976336) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 33539064504349) (lf 1080976068808933452) (lf 33539064504349) (lf 33539064504349)) (node (lf 761931) (lf 855777398426681386) (lf 761931) (lf 761931)) (lf 140204578824383))) (node (node (node (lf 4630618117) (lf 3424567) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 954875276826345500) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135164195684672269221896) (lf 7674512142180183867400) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564517) (lf 7010564480006927826982) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552868493) (lf 3178869) (lf 112711552868493) (lf 112711552868493)) (node (lf 61027123585067) (lf 8265096202707324796972) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405532717199) (lf 6936723446222775697420) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823949) (lf 8560226102284798001212) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 82814444134824463330082835) (lf 13826023502) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 133603213598867) (lf 1080966172666970166) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704738771141) (lf 6936714443421567451156) (lf 134704738771141) (lf 134704738771141)) (lf 1085498367919587504)) (node (node (lf 8191210140077751713934) (lf 954849988058529816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216607263) (lf 1144030862041350228) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056395) (lf 855781796473192498) (lf 2056395) (lf 2056395)) (lf 3350935))) (node (node (node (lf 1006706695) (lf 3342661) (lf 1006706695) (lf 1006706695)) (node (lf 33538124898317) (lf 94568603549726) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262142083443753096) (lf 7674611221371986198536) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 9002803834970951778346) (lf 7449927719) (lf 7449927719))) (node (node (lf 113809185431691) (lf 107212047581200) (lf 113809185431691) (lf 113809185431691)) (node (lf 96218744414351) (lf 11677384750) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434513) (lf 6936777489418304241676) (lf 62127843434513) (lf 62127843434513)) (lf 110621361578709332567834670)) (node (node (lf 116558232961156) (lf 1080943082922541072) (lf 116558232961156) (lf 116558232961156)) (node (lf 11363464594523139899412) (lf 15033172022) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 679959) (lf 7010609506107596963860) (lf 679959) (lf 679959)) (lf 13724904574675183108148)) (node (node (lf 55528894341157) (lf 8053489688) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564833) (lf 1004392886252634124) (lf 1564833) (lf 1564833)) (node (lf 1040479) (lf 1098982773421408318) (lf 1040479) (lf 1040479)) (lf 3277077))) (node (node (node (lf 9740205143287027277828) (lf 3539285) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 95119232770189) (lf 10603642910) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 8560226073697495678984) (lf 130306155323595) (lf 130306155323595)) (node (lf 13282196226605860028488) (lf 7010564485504485965872) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 26939175854093) (lf 109964249595932) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189365777) (lf 8053506100) (lf 26941189365777) (lf 26941189365777)) (node (lf 132506252353743) (lf 738678309348737038) (lf 132506252353743) (lf 132506252353743)) (lf 140203773255855)) (node (node (lf 2080612379) (lf 918813493921480720) (lf 2080612379) (lf 2080612379)) (node (lf 138001394393267) (lf 131953878499386) (lf 138001394393267) (lf 138001394393267)) (node (lf 9076798002143725928598) (lf 846766900637040676) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139654554599654)) (node (node (lf 11745419399) (lf 1144030862041055256) (lf 11745419399) (lf 11745419399)) (node (lf 97926681115943859833552900) (lf 129757338665068) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976446263456) (lf 8707628904894762926116) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p29780 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd3c63787b918be1b4404c824b01860dec07d8c7906120d8c41381f7113f1ef440746d183a607c432a8c7b0c9e320410c8c63185e127c23b89190da11ee67b18695103e18343df889e8d5b086463181d3049e1ab47b48c5e8d5b093c10f8c7f040e316c32e8f7b1e5a319c10c8c6303a63df43568c830f7207c4308862d0c9e1954329824b190231ec642826d0d260fac3a58c6f0c1a0dec44c8c790f760d8c40681f68f731ab4127821f0432318c02881ef185e09bc640869f0e8a1b22356cf7d049e081c62d8f7b1e5a319c0e986a504920b9c1728c3718f2018c1b181f5101620343db87bb10ae22843dc882d11321ab40f8803100a2016402a8c2f18f630fc04783eb027a0042356c21f18fe081c62d865d1e5a319c10c8c630c5a193c32a8653190231ec642872107d61d2c33b860d067a1d74356800507fd3df6127821918c6074c00a809903e230bc327826f19013dee7968c6704323dcc1038f169ef31acc7bbc46f08ee1a8c63d4f738542086463181d31ee631e4103821f18b60abc1568c83186e1a9404f824d04920dec0f6827f18de0d341a78c3f190a0a047bacbd917b60f7c1e483c702721d1c38180ef0c36199c03487690a8215242bf845900db0fc403684c10cd210927b9c21918c60aac7afc20718b53cb60e98f2d187e01547af81f10c2632d27b8c25704da2a7e54f8c5e9ec71a541194f5f8432318c1278f631ebe317a34ec69b0d3a17127abc24f04323d5c6314f5998be093c10c8f5918c53d8e7968c3f028a074c1a082811902093c0a280550432318c0e98385047a31e47b18625005e0174103821f18b631fc155865d0e4207e47b7c3071edb202c46888229ec7074c65a4f2d9e5a317c7b1827d03da31bc1ad8c851ed71d443b24f6383a63d8c30886130ca632141ad8c6f06fa0d1c012824a9ec7074c0f88015002e3d8c1a3861f04953d8e1be8c6f06b63d946424f4186fa3d02796c21918c6074c7b18f2d1ed3095412b8c2f190201447b3c64f03e13cb67b1821f18fe08ac10c82071e2e316c63181d31ece184c327865503de3cb41a28c8118f611bc01286950e4211dc1198c2f102e031c3db80fb10460c227b3cf65190a18c432e81d303e2005c018805100b20d146178c7b0c3e0fac3e5846f08ee1b3c6404f6583a6194c3a881f1002e0d127b1c22b0432318c1278f5f840e087c78b8c7f1ebe320434a862f0e4208cc7b0c8170f6e22ac7744f5f849e08646318291185e3d4c40b87b71ebb208c7adc72b060d3d66103821f18b63c5c63f865d03ee20343dd88191eaf3d4c1198c2f0d2a0a446404f558456086463181d3040e087c62d8f1718fe19740fb880d0f7620647a98c2f00a207c43278c810d2a095c1194f53812209541184f51901a3d3e46988189e9b04f419a4f4b812208dc34886970d2a320c64087350d913d263cc83c09e8f0654048825f074a08c479f88489e8b0fbc02c8655081d3d0e1f780590caa10427a0c69f04953cfe46888169e7b07dc19b8f3b901a234c41644a5803a092224fc4a50b62127a79cc46909413cde3e78f35918a216a799c751068d3cc61678244954b22bc48bc8c510052456552891706a2315c10c81f118c6087c103891518fd2ae635480a504952a7e1be8c6e9233027c17e8673122e07c4308864f0492320417387210e822ae248aca9f18b619cc17e8aa50cba0a8448a89171232005c018805100b2015461786d118f630fc31987cb18be0b9c79847cb81221f2c3db880b102e07dc118832d06da0d0463347cb8f96215c05a815507fd3cc664187170e8a2ae254fcc5b122e0bf454f8f171e5f0ab41578c371906027c35282489e5b18b43278c810d2a1c8411986b3102e2344455496b86820d0c00b861303e11b4661782fd186e04cc07f896a8d9b1b3430886d09e57073c03182b903f13ca63e98d6591b21fca07bc6470d1d03d607a801d01ed321e62b8c6f06ae30fa63ec98513be01d45894c3198fa321c23b8c309a8335946a0835b1c3d3c9e1ac835d187935961ac835d1ac93c8e3c18f229e4b018432e81f89e471c745e64f21814a171278fc09f0d3e093278ec66b0d321c1a78dc5e30bea1e842df84c29e3322f44334f1798b6318c1518c5e9e2b299c537867514d93c4e2f184f508ca1312788c09904f2030a227c2e11e1d111622784450afd3c3e35287049e1b1a8438047538afe17143a9862b0f1a1dfa785c3970f271e4c3c8862a8317062c017445f8cba07ea22cc45f0ada1162351c3ef0a92194420946a18d461a842e2467f91aa21e233ec67f0c0219f2784c5cf0a66066443d88cd0fdd3c1e2e581990bde3c163f688d5111d3c0e230847a9e03360c10c8db09dff325410c8c9a9df716642f184fb1df616c42fb4efd8bca106c23284f309893bee20d85e309f6131277cc78f0f493bde2f185050baa17da77ac46509353bce6308c59055631aa778c6a504993bbe0bc8eed8fe623643f04eeb83020e7c1bb43918702028c125438f8722170c1c74ee98d2a1ac2773c16b031206fa772c2ed04053b8e322868e9dc306340dc4715865a0d9a2cdc7150e1e3b1a2aac5210aaa166c29a4edf82d2069276ecc8319021c44631409b812e026c2e24edb8c46184476cc05503e13b5e0e782bf06e208ca65ac145068931560e581e4985b315401e80371859315665a803318a9) (q (ReplayFast.packedGroup 6 0x316c19a836d06620a043028c80913304cc07f89828c0b087c63f821918c61c5c349821f18fe18bc0e882191132318a19ac20718b60cd45518605050222fa551c335043e31fc10c8c6319061c5c1978aa3050208e43a08b069547087c63f821918c60cd4641871703a20cbc3a28aa6866b0cd4633821f18fe081c62d865d039a074410c8c630d4a2a8c61b8063055a07e440587b710463cbc7aa83070e121c846408f618c9e1b227aacc37065e0864631827f047230bc09980ff12f93cbe302827f0d6d2a8e352821f18fe081c62d832f0432318c0e9809f05ce09247788281070a320463c87210556284e3a38ad8917f0864631821f18fe3204390820718b60cbc6418741055e2b6235bcc2f065e08646318c37026603fc1568970866b081c62d821f18fe197419a87b710163cf4302828104321d1c35b48498362314235bc21918c6087c63f820718b6197419a87b710163cf4302828119021c847b0460583a20cbc10c8c6303a63cbc54e4335840e316c19a836318f2087c63f81d1065e086463181d30c0a1adc028809903e21844327824919020b943908741154d1ade6178c7f03a20cbc3688aa300aa0dec61f8c6f032a284a302c8bf040e316c19a836318f21adc10f8c7f039a0744197821918c607b40f5827d050209fc6378c81185e1c843178849187e3d541508331055a0abc11e823f186e320c7ba8c850e960cec3af813b0a5e057a19ac6b7043e31fc1038c5b0cba07340e8832f0432318c0e983371e9a0cd430286090e9630fc0048c8500aa07ec32981f110160a0413f87b7190230bc45587211ef11ade1038c5b043e31fc32e882d0f76203479e882b0f6e22ac45081d10432318c0e98f71055a0abc61b8c83013e1a94124828104fe320461787210c5e19e421386b708de11dc7a28c7a909321240ca83a49ee3081c62d821f18fe197441687bb101a3cf441587b703a20cbc10c8c63153a0a0464087211ea906de0db80ee9e7b073415081f703f20d8c0318c7905c630da0e8c32f0432318c0e9824f1f1a1844324864f0ca631fc6408c8504de095c1368c2f18be31bc04c824904960a841b68f7106f6319c63c81d10e96081c62d865d06c63cf27c6c24f0432318c0e987e918de09ac617805103e13e2e32d87170ced3e2635385c49f0f23144574f8580a23e0e0e981f09f033db41854f7d8a5e14c463d8f7b87de3b6624b84128fd30f94628449383a63b62241c493090617123e0c7c10fd13dde2df84a09ebf1d7c2378f5e9ee70bac63c4f61865e2cc27afc52f0a62104c63d4f5987de104a4b5c0710afd226635883070f9722b419ec8d310490cc6150821918c6074c15782ad190630dc04f8ef0865f1f2c19e832f06da074c198865303e2005c02a8f33187e319c1a68c6f1132317c1ba891587b231e244cc1d3067a0cbc1b6865303e2005c7998c6700aa30fc0288c2f00b2005410c8c6304961a7c640826f12290cc6642833112d6319a198c21f18fe18c41038c5b0cba1f2c19e832f0432074c198832d06aa30fc02a81f10c9e19546408c7b07d63d6462f8f170d2a07dc306880d11a622627accedb00aa0cf4197836d03a6092c04c8f7d0da125ae3e5833d065e0db40e9896a8f970cf4197821918c6074c12787cb18be3d646338207043e3c5c63f8f5f18de0a341478c2f1902024434a862f0e423d8411a4f5f86da0d0c1a08751028a32141ad8c3e9eb31f2c62f824f067a0cbc196837318de0a341478c2f1902024434a8c5f0432081c10f8c5b1e2e31fc32e81f71ea208d23e5c1eb049e0cf4197821918c60a0413e827f190231bc61787cb18ce0d347b9834f065a30fc6428207043e3ddc62d8c7f0cba07dc3178721102a3cb635b87bf8f7e22c23e5c33d065e0db40e987cb028a30fc1ad8c850ea20d0a3e5c33d065e0db40e983408d5b2344405433d839a3d7a197cf7b1e5a319c10c8c63040e087c62d8c7f0cba1ab419e81ed03d61f2c13e828104fe31bc640834d069e18bc3908c3f190a0cbc7ac800b07d6182c0fc8c7b10161a8c3db8f7f88de22ac359432f865e3dfa7acc21918c6087c63f8c810e42081c62d865d1eb23dfe7b781f69ed31edc7aa4f598432318c10f8c7f19021c84317820718b619741b18c791eaa1edc40588970c1a1a443498c831eb207e40318c369eb3087c10c81d3013e0b8c7ba824c9eab208c18347cb867a1ab410f8c7f040e316c32e8f7b1e5a319c62f8f591eae0cbc40c87bb101a07e400587cb190218bc3dc47cb840e316c10f8c7f0cba3dec19e8c5f1eae20643dd880d03f2002c000881b0f7a226c40b87b71e5a319c7ac832f03d607b4356821918c60a3c637834d069e30fc64287cb1ea731ec48cc5490ed91f2e42b88230c66183434887690f960ffc29781608f9711bc36347698e120c1a19ec6ad043e31fc1038c5b0cba3dec7968c670432318c0e98919002a005c018805100b207bc02a8c2f18f630fc1f58633069a0d546378c85067a317c7aa8f530f960cbc40d846f08ee1ef4640889b0c1a1a44367433d827a31ec31983eb0cba245434f824b0d9e0dec2378c7906c607dc405880d0f6e1eec42b882d07fe0cf429787490ed1245663d8c2f1902127c23b891492331ab410f8c7f040e316c32e8f7b1e5a319c10c8c6303a607c4308862d0c9e19543298c8118f6321439083eb0e96) (ReplayFast.packedGroup 6 0x2d662d8c6303b2002462b80b506820d143a88c85074a002462b863f06da072c0f88c5f06fa31bc1ac83a703c507c640b880b046608c4303800703f102d640b8c5b18c607640048c570396009400b802d027605240a38145187e010405a81f10686184c30f87490eae1d543a88c850c7e0d740f38803100a231445c88af0fbe230c3dd87b904961ad4637828519021d7c0048c570c7e2f645ed852f0a6231ec2088413088a11bc63f87210d651ad60048c5706ba18fc3de8c811ebe1ad23dec00918ae0d740208bd917b60a1c617819502ae14bc2988c7b0906104a3dcc00918ae01040e5835d0c7e079c40288b91186205c4058c6318be1ed411982350cbe001c0488093190607d46178c370f721ef414b8f7d0ebd1ef60048c570082072c1ae863f03ce200c46288af052632043928ee88f732f6c54e82ef18f20dc41d88c6f0f7229723ddc00918ae093c128824b18bd07c60048c5703e20e961328251153d07c61b6800918ae30fc02081cb0466317c1be8c6f190e0784400880311a62314412884b060e0c141d280fb032a30bc061828703e102d60048c57028a30fc02088171016316c63181cb0c06181c0fb81f9000e018c61b80b506da1adc62f837d18de321c13281e7074f200c462884b074d1ade0e58251046102d60048145187e051c0a4802518c607641a186130c361d5c3aa8751190a1adc64080b504511ee61f281b88d6f1a4434a86b70f6f093462f40b58012315c1ae869117b22f6c05a824d18be1a5c64187310e0a13042bf868f088a165c63d853115ad02d60048c570082072c30181e7100623143e7880111a620943488bdb016a317c34b8251190608c41778c7906e20ec41d98c6f07ca1e8c0dc8a72816b002462b804104960a1c1278285185e31bc0ca80b5060e11bc38486c68d6f1a543498c5f05ce320a304c5970afd0dce2a4815e865f015c3514009840e0022007c235001e1832147c677104e08ee46288a483a31a64364400b8322063c017400983a208ec62f8c5b04323c5c10f8c7f0cba00243da87b710463d6c6314009865e002400581d1043e31fc5548f650f063212005c23b18be1a54640828f052230bc63781eb001208ec10c8f1718be073c197800b18f20dc47a3800d987e05140ac400b87be3142004cc5b043e31fc32e823b04323c5c62f81cf065e319c006881910361eec3de880d105e07dc0fc8f2b06c6002461b8c790016182434b833b19060dcc1778c6f14261ada005cc5b18ce08ec62f81cf04323c5c10f8c7f0cba003440c87bb101a07dc1b18c791e5630dc0fc805d116a205c3db88230016074463187cd0f7207b411d82191e2e317c0e78c5b043e31fc32e8c67001a20643dd880d03f2002440d87bd105e0cbc5098c6f06e60cec3a48aa28f9b08ec10c8f1703a20cbc54e8c5b0476317c0e782191e2e087c63f865d001a20643dd880d03ee0d8c63c8f2b186e07e402e88b5102e1edc411800b03a2318c3dcc2ef19061c5c18486e101f6129c42480f0801b316c10f8c7f0cba08ec10c8f1718be0744197800d06e60dd448a8c6e801b073c11982310c12001c00681f91e760cea3dac1cf1016205c0fc800704691b4646987cc83e31c94640400b8da2319c0058025002a074c0f8861306891b46005808d002a08ec10c8f1718be073c0e881d30da220343dd8819046a1a547b38c808da302343dc86d10476086478b8c5b18be073c0e88c6303ee3cac1b18c3718f2087c1778c7f19061c5c34b82350ed33da440b400b98b61ed411d82191e2e02340058c670ed220643dd880d102e1edc41186d118b6317c0e781d118c607dc7958363186e31e410f82ef18fe320c38b83068ed308ec62f81cf03a23d5c11a83730d2a31bc1478c808017023411d82191e2e316c62f81cf03a21da43dc800b19020a6c34a8095046a30dc44dc81b113e3caa005c7b90ed207b4368808d004a08ec10c8f1718b6317c0e781d103a62f645ed8aa703f23cac0058c3706820d1404e836d0f220e5430f87490ea208c41778c851036320c3de869711361834318863d18fe31ec2418f450d1a1b1a553c23b18be073c0e9880d0f76206456847b98f6a316a3b4c08d004a08ec10c8f1718be073c0e8828f19021a5411a88190f7620341478c810476086478b8c5b18be07440e98341068a0db43a48751190a18dc3da81cf03f2002c3dc46d1954e1b44012823b04323c5c62f81cf03a61da4568cf5706da0d023b4c21f18fe08ec10c8f17065e074463188170f6e208c3b4872b15b12a9e62d821f18fe197436881ed011a00a411d82191e2e317c0e781d1065e074c6338a1318de0dcc568823103223c2c40c881b0c361eec3de880d105e07e4004833b15471d2c3b28c849427087c63f823b04323c5c1978c63051e32043908a12917f1a5c64147b58cba087c63f46d18476086478b86b680231ed400846b783a20cbc54e460585be01ac124861904050cd615983068663063c1c9423b83a2086463181d3040e087c62d8c7f039a197419a836d0662181435286d104fe30bc11d824d05ce30dc03180ff03f2202c4688823060908ee368827f040e316c11d809f0d6d1b4630286a5066a0db410f8c7f03a2074c125801501321b42302c21f18fe08646318c830e2e0cd41b681d1065e074c3028aa70e82193c34f81f1002a092a302cc83040e))) (q (q (ReplayFast.packedGroup 6 0x2462b81cb06e2234c40c841318be0b441668c3718b6018c1b181fd101e231445b82888827072c1ba825d1ec50dc60468c81059e31e415088b505131e6438686de811b0b3c63c82a1001a319c0048c570396104c325880318fe0dc4637828908be317c1ba808d18b60b6416b8c83186e024c11b881911a622d43cc87130dbd02361678c79001a319c325880318fe104c1b88c6f0512117c62f83750542002462b81cb06c607dc405880d11a2234c3ff881903ce3d2c11b8351185e02340498c3f186e013c08dc11b0185117e1678c7905420034633800918ae072c16882cd05a61a7c61b8c5b19061b2403183630e12117c40bc80f0f32231445b86de86e30b3c63c800d18ce002462b81cb06960dc412c8c5f05a20b3461b8c5b00c60d8c22f874903cd200e20982cf18f20a840068c670012315c0e5880318de0dbc1b8825918be0b4416682d3186e316c641806306c607f440788c5109e3d221b8c00d18ce002462b834b059e31e41b782a1039607a43ff88d11016205c1198a1318be316c168836306e230da401c73b0c960a2436487b58c3e1d92351c2890e76192c36486990d361a7c3668bd917b6126404d86a30422316a351c2cf18f200346338c5f06ea0a840048c57039607cc1b182fb0236030c0278c3f06a23d3441888b91022207416ac1fd000e08da167c00d18ce002462b81cb059e316c16a82dd05d60ba46318c5f190630dc12886971186206c40f88c510a6200c45881e106a20d4c61f8c850d4618b43208f528d470034633800918ae07841a98c8506a230fc0e581e5006201142098c7b19023b74351846f0d650b3e55382cf18be0034633800918ae0d2c12c82cf18be002462b81e1105e1ffc61b88d105de1ed464142cf801a319c0048c5703ae0b3c1728c631906197c79e880b11a21ffc554826704ca09a46178c6f19020dec5514aa9801a319c0048c5703c20d2c553c3d918dd07860048c57039607840f18031008a010401e863b0c7e31ec61f8c2f1902321424b86a295471a7c04c828704952a7e19e8800953b192c3674a5d8146171235ac0991e6103360ec86b48193032400a80cc94270a84166875f18bd129633586a5094a080a48ac6510ec91ed634b87b491871a5c1608093046920be03182b90396230c0fc86010c0e078c417885c9187072c405880d11a2234c3ff881903c6180c42e48a581de01a42bf48998ada15bc78d485d81260ae411a47b58576197c3da44458ba6153a006c44500191d7e0048c5704b2072c3af82311906024c16d8c369097181c0fe48498b8a026c24280ca905f3cfc3ff47cd802603ba3dec1d90ea20d123ddc88b10b91ee632186c68e931ab43ff47418c26187c36746b78196151624384990b8911161f38c5086ff013c0ac433f867e0f8c637433f8012315c1388273185e320404c869f067d0dc603181fc867f09e412540b58e1607c2007c3eb0a620ff2006cc6303b2002462b81cb001a02d41b687bb05421ee462f82510e821ef41b88c6f042a11141bf8c7f0f9a18943a4833f0ea232142a287ff11a2205c44b86b7001e024c64182ed186d15160048c5703962f645ed81e303ca0d740188045007a30fc0178c7b185e026c2a2815e8f9b002462b8251054207640e58cb50f9a30fc641804105da079461b87ff0126234440b82308f7b002462b861b0cd619946418c7f0c6a1f323a0c36d0026007c03587bd186e1d443a08c848f73318c00680b50f760a840048c5705c20df46418c6f04ca1c6c3dc47bb86da07640048c570f761ef410182150cd631fc64186350e2e1f3462f837d070a31bc63c826505661ee23e6c1d90012315c0e5825105521a5c119881b118a200c0f28041196a30fa3dec1d9003e0d123ddc36d03b2186c30f833f0ea2080c6428013003a01ac10a8c3718fe1d0462f824906fa0e141278c6f18f20ac439587b88e83002462b863f03960a9c12880930462206c462880303c60d740ac8c3e816b00340ec80b50686186c101801f06810d0e0ec834286e7076430c861f0406007c1a440b598c6003405a81d90012315c0e5821518fe1d0462f825106860d043a88145190a30fc020835d03c2200446988251eb5003e34b865b001d0dc60048c5704a207641b987ff11a2205c1b88093186e3b941748c8318f21d7e34b8ed68e8331fc631800d0ebe02d40048c5705c20b7c64187170e8231bc13287b88e8331fc6318c830e2e30dc0ec800918ae0d0c1a0861f0ea205141258c85187e0a14141835d0e82226461747b986e61ede400833d060d1d7e0ec802506810dc60048c5704ca072c11a86b70d2e0dc47b98c82816b076415080b50d6b007401282030c360d2205ac2a103b202d4101801f00d60d2461b861f054e1eda05ac2a10c3219ac1268c830552317a006cc6303b2316c00682a1055a3c5c15782ab186e320c63c809f0d4a0e14126400d98c6002462b81cb016a23443ff837318de1ad422281e50062010400644458012315c31f8c850ea2111235ac1d90012315c127826704a209a46178c5f190202647a044458c5a1d921b9c00918ae072c1cd8265074a32142228c810c76078c0f28c87006201140a2837318f511160ec87510012315c0e5841303c232d464344138c96002462b8031008a010401e8c7b187e30bc1f785491db10e960e5863f06b2078a0f8c6930d61) (ReplayFast.packedGroup 6 0x75c55c4ef78b323bda773c5e91dcd06fe2f481be9f1b068c2d684ac9f0f059c19bc58d0bb605e45ed83369efb119425043718efa0dc22fcc1670d4514162f185d50a0a17e242dc6b31f0e216a433c867117a1f9c0b8487990f223543f1817098c7178c631474b882e3c0c21f874b10d510f63af843c9e373c6c3c240e181b603840174f7990c605c27bac4651ee7175427a849a9ee317840b281a49ed313e424d4865919a21923f8c8550fe13d9e3f787e502e13d8e3c483b318f53d7e05e802e8a671484299419d815606727adc1651eaf053c2e7875d0d453d561cd819a9ea7105c2204f3d8ba23cf27a8c15503353d36321862a9e9705940ba4317862e145409b4edf8bc20ef476f4f498bc20ee476f4ad188362b42449cf190fcd21f6449887c8fb321543ec486d82e21f943ea480f8fc2156e46c886c82f7075c407417182f6156c0b848738bce21ca642c5210b0a05543ae85cf0a69152e293854a91b702ac269811285b3149c16c48738de61e9241fc587190916ae2ef8841107e224c466887311b612bc2d5879a904322f44104f47909e05d27a0c181073e053c0cd4f3d8156066279dc4650b890e9e0aa85cf0eba0e9a40cc5cf02a20594351433d90320cf41824f318b6616d41c94f2f897a03d2640c5e319013c6e33f88c89e2f0d9c785c377107b20f4422c8d510893bae02380c69077236441d4edd8df23b62440c8d91102159a76cc77b0efa18aa76bc5e30a2216642fb4871917a21c2643c07502f132160a8817499071dd438a4c818a2e17f263fc3cf0bd21e3c2bb87a298f70cb47754c798bd20f547704c678a561712631c5d50a1617da62fc07502e5315e2f48c5698b7162427685ee8aef15dc2be8c57878e3b82222c52708891ff642a87fc987f1fdc1b38c37919a20fa617c17517b722443f2c8cd0fc92f662b387e111b2220256bc34f11b220ec1b348c1918a2302568c6f109852aa62f383cf0372170c3d1482b82ce0ec4554481d8bb6061c2f7888d11b205941da881c8fe720ac3f94aa98b1a176c0c3884b03492a9e3c6878b0c55284e1ec8d2a9233013c0ac80250195235e295878b0eb1230e2ed84e10bdd22fe1608e8c8a9f149c2eb854e916f149c2a7454b8802152a45ac465093922c632186c890f7149c2a548638336213e19f87e2909b05fc0b2833b0349212e77681749063179c1eb86f30f4d20be37c86fd0c550e9e29083a6905b1b9c375862a90572364446481d8fe60692351c5870a421a8a407c69f0491202e46c88d68ff703f40cc47ed831a17a4770839302d60d123f4c41b08b91f0e055807518511d7e43c874b91aa218a351c53502ea117e43c88d50fc5104e2f383c90f450e9e29a887b119a1fbc0cd43718cc21e821b7c6a10c550d1e44987fa867f23543f6433b83360ce63f988d90fd50cde2c685ee83cb01140f242d98bae10042a642d780f2202c46887c285ab19bc336857e859f1a9438142cd8c621e0c33b41e98f7a1d44016862a811b187c3118149068d003624c80ca800b0034633800918ae072c5ec8bdb000a318c0f4808d049e0944134826704ca317c6408c2f18de075c34f8aa301320e441c1854503c230fc0208351027a0b340f387ff11a220ac19d874b153a3212166cbdb17b20014631800918ae02341348c8104a2317c1328c6f049e075c34f839104ce30bc55183830a8a18b436741e1809e032a046c08d03c202343f48c6f03d20e9a144c099018507f63288918811b0034633800918ae0d2c04641e9859e31e40068c6706de02363f48c6e800b0b3c63c82a1001a319c0048c570396023464283530c7e1d2c144836d06ea317c0eb82d1059a0b4c61b8c5b1906018c1b1865f03fa202c40688d111a61ffc4168339000a0cfc0f4428988260a2462f800d18ce0234642874b0012315c1a982cf18f20a840e58363066e20c445c8811103a0b5c61b82db19061a5c32f82d485af024c031884b046d0a260068c67011a32143a5800918ae0d4c1678c790542072c16882cd05a630dc62d8c8306c6018c32f83371e7607f2046c00918ae0a24046862d0c7618d46408c7f0e760b5c13d869f0d910b5e144808d059e31e4150800d18ce002462b8c5f05b230dc16b8c5b08be0d8c40d88c506e1117e1678c79001a319c1ba800918ae0a24046863518fe18ec64086010542072c119875f04b631bc3518c2e86e318040e5880f03ed0b6616782d90012315c144808d0c6a31fc067821105f50b66144808d0c020b3c63c82a1001a319c0048c5703960b4c16c82db18be316c61b837506c6018c04981fd1ea208da144c2cf18f20a840068c670012315c0e586910c0e0a2462d836308be320c16982db06e2317c61b8c8106ea018c049864b0e6a07f440688d3103208c4401c24f0d91117e34886970d26317c640827b0c960c543644289859a0b6445f8c5e811b0b3c63c800d18ce023414483630827083462d4289859e31e4150800d18ce002462b81cb0512320c16982d905b6317c62d8c3706ea018c04982371036231440781f485130b3c63c82a1001a319c0048c570396197c62d82cd05ae317c61b8375012608dc40c88d3109a3d22046c08d19020dc41448c8286e30b3c63c82a1001a319c0048c5703960b4c16c82db18be316c61b841306c6018c40d889f03f90a260468c81059e31e4150800d18ce)) (q (ReplayFast.packedGroup 6 0x3d3e7a78824a037277c45e8afe9ddb322c61981091a012b0e20d84fd08b905860b08ac293931bcc3d347fb829e05d20b0c9cd139207140e38a170ff62b2c0b08eed14bd058652f81611566406c45e41619566059445e87e11aca25bc5679015079240da0aec161002e057244ec4e7015622724e4c9c920522b1a4e4c9c91399408e20186bf0935272650b81511392173c29087fb15962b1c5668acf1566176c3ba88bd0bce059c3f087e30fca3594440867f112214cc2f78429156e40e452f81c1204625ba81cc17f10563dc47a48ab5075a40de8128aa0a06b143c09947fb8ff62b0a789c01501151fee50b8f132021117e0b2817f0b0e05442e7845f0a6a21dc43f8d650fe21fec0d14f13939a173c29081c5038e05442c38acd12de297c55985e102fe059445e87750fc21f8c6b28881067e068c20a8199019e034c0558abd1e262aea776cab3117a3bb4800503380a2030a558c7b1156225b40b384f12065181604f8604822b0c0408a4f618d3e3d82808d011158d40ce0ba8bdb203d40c604c8248a05f132c3a3502d87e61712815cac7159e40a63d68acca04f0f24812c6f31df110ae2158784a047139c26e8abb157a40862328896a03f171c2f7501d8de2130a80dc7e11aca3f7455a5019879a1bfc3d350178afa06fa80ac3b901a206a2809caa70f4140463d88acca01f0ed40d3468b8c9e3e12342c6850d1618aa806c6ff1579220e44187bb07f5402e3c78392a0130bb438245ad81a616b4257500781a604424e5c0d3034527264e589c90b1a2afa4e5c5870b06272a37dc85f10111bde37d86f70c554016326840ea007055421e500182fe3b7a7ffc17f03493ff6212857e9ff716bc4344fdf9fbe068a46dc8db0e2211f27fcc6451dc63fde30d876488d311a42514ff58e9e1d927f9c09501853fc63c787a89fdf106c2614fed82fe066a7f5c2e71e1d3fa623085ae9fcf143c3a34fe580a619442084fe388221934250485580d62152456c41711593bd627b8ef49fc31fcc2f74f598caa3d627efc56309593f761d881871f2116b62d681a29fb7106c28d48b98b2a22e27ecc5990a2217fa7ebc33f03313f565ed88d29fa715e42644fd1985e17ba7e7c053081d3f360b280d302e63f2e3f28fa89f93025406348658afa06e2220c41701a611047d4445f88be14d2220c86508813f1e2cc85fa9f8b05942c9846101a6068c3fb87f911121f944388175095e12b40a58561116e1d6c38987849f87019404548ad81a622b27e0c3d51f753efe0458fbd803e05627ddc78f0f453ee643887f89f6f013c0614fb5810e101c22b4fb38d2618bc33c8fb18d66222c4514faf831a06fa7d6c04901153eae01281589f531fdc43788ac9f4f3b643d04fa58d4212fc2364fa3882a12c27d0c16702f13e7e20b84ac9f3b192c3644f9b812a032a7ccc16502fe068a7cbcd6503453e560f98228887b17341fb843d0a653e4e0b5802e9f1b1944207476d88ca130a3b3c76d0c261d9a3afcc55153e0c3221fc75f087d3c2648b8c54919b17440a888cc9e0f16642fb4ee58c8e103a22fc45f02e5316e2e985950bed1f7600887dc95a3016446cc6551f05235623084aa91a7172c7c748d180ae103a466c3f70a6621fc3e0883e919711fc2e248c58baa17da45ec167107d22ee3f2883e9173174c2fd48b3809201342a648ad8bba3e32426c5e1109922a62908f08913b176c783481d8b1a20720f4c1d903d1225e27e8ad090bb176c62d41e58c820792302c1d70c0902d631780b48d6b09e435a4293839a2172006c293001912960eb84a4834f17840d341f5839a07d242ac1d51dc907e60e681f883ef07340fb4235839e08d2118c1cf046108ce0e78232846f073c11b43fb87d60fea1fec3eb07f90fe61f583f887ff0fac1ff45378a4214da0f1c1cb03c512b62ee84ac8a6b148429a41ab8bc206aa0d1c5e1034506a62f081a88f37177c3cd44b38bba12ca258c5dd096112ae2ee84aa895f177425741e78396079a41cc85510711f1646287c490b3234c42c480191a62002445c8d311591f5e45e87d68fb723343ed4889919a232a41ac8cd106921ae46a886a9067235441945af91b216ba09fc8d9027d210e46c884290a7214c45d488790a622a242fc85310bd106644584188f8f222c3e34851917221423efc8b90fbd1836468860c80232344008488591a222ca3e8c8d10fa1183644b860c9107227430645af911216ba2b3c8850acd218644385668fb7220c2b3441990c2106209fc7db027d07ee0e681fa9f2305a40d2c5e103493e3e2c685ef8bb617ba0a3c751028e0d122a5c5970bae152a1b8c5e706e132060e38c809e3f075c78f4f3383b23cca227c66b089d3be62f38ef89de3075c778441187de10423acc52b0eb10e460eb839084070754101424583ae09122fec5e30bf917ee2f185fa8bef178c2fb45538a4e154a2a6c5270a991546293855088db0fcc236440f87de103a262c5e5098917fe2f185fe884b0fc4212424d83ae0932123c1d7048d092e0eb824a8493075c12444c78bca131a261c5e5098513262f284c88f53179c3d447a18bce1e823d2c5e70f490d260ec8348868b07641a2434183b20d0265ac1d9196906f62f481bc9dc317a477041b98bd206e20ddc5e903751e8e2f387a28f4f179c3d345058b32141246bc77b11ad2a8e0eb8aa29573) (ReplayFast.packedGroup 6 0x34c77c86ff13b5284e2df87a493e308940e289fb13e22cb2506c18f068927ee0b3816514c527c60a885cf02ba08941f383df0b56164c0e281750d461f843f18d65067e29c40ae822507ce0f7c2d581c702fe068c0cc898701fa03fc61d8783044e35522d5c1c7038a16ac4ef8b2b145e406c53789851316173c0a887e10fc605fc6b2833f034606640698101015603fc5928b1d09ea354a2d5c1c7038a16aa4dacad70fc1263e2e786a29317059c82a45ab919216ac52c8a07177a2d94829883f0fc22a644d690491aca05fc7ee81a31702034c77c86ff176523264648a4b02a626d2464c14f02aa27ea2d5d06516ca2ef45038a590b562a6243bc75706891dce0b68f92844b089452c82250ee62ef241ec0e703751dce112877316691e062ea90768ee708945038b6502a2161c2e7877317a2158454c817f1e9616ac3f183ad07720cfc579819b06220e6c1f44773844a05745038b6502a21e5c81c8b810ee616ac54c83c71a591dce3cb822502ba281c5b28151075a418c1dd8c57031a2bcc2b881bb0622039c2fd83e9135a17541d48ba5019202ac64745ff942634b22efc779065a20f22d5c1510b0e05fc425445f865a0ec47858c82885f14042fe422588be10bc112815d0b5516162c2858f13e116ae81e876713fa055469b445f936e10be2179040887b059c0b28a0c885f117c21e842f1775158643285fb0a0b15bc2b88aa8885f10bc22f87ab0a0a21945e045058f5610bc22f85fb0ade15c45548bc0885f117c5478505044a117c21e815d0b2617840a7876717762d6469b86750eea16ac61c907f082e10bc4d08ba90a0234c2282c45f044a053c2c98a8f02fe3d2c3f087e31aca0cfc7b883ad16b22e2c7a4850515ce2e6418885d11eaa0fa222fc225029e164c642887f0f82117c7a588bd14fd117e112843d02ba23242138c8510fe1f042e7875d029e164c2ff85fd0bf615bc2b88aa918ae158478d867508be059c83a81770bbe17744d585011761117e642887f0fe21f0443b85cf0eba148422f898b16c62cfc28685010bbe06043c48b4d1fd22d4a2b0c4cb084e321443f87f10f821d742c985610eea1dcc3c0845f131e400c2868b4c8bff1d740a785930b6a21943b38bf10bfe333c0bb45ff829e058c0b385fe919308943ae814f087a057453b88c902c6059c2da87670bfd29de7ab82249193321443f883910ee210c3ae8fc70bf615bc2b88aa918ae232453b8b6d16d30cb41cf836094ef1eac7b18b68935f29dc4d748658b6a16cc1e78865167529de3d589a8887b08940ae904114ee10f259dc3cf0f4529de3ae814f207517fe62b81b907b235ac1cf8b4288bf173c0a7845f02e23d0403a8b3b18ae29da21ecb59044a41040a7815d087a40ea2d5c167029e1fec5f48bd8887b0894820814f087a3f64192815d17322e2c61c89a10a2e17fc2b78571207e32042da85aaa07f01cc3c1907a8b5717440b3814f0b2604dc09c80a70b562a3c0bf8199109e1fea2d5c0cf0eea2aa462b81b901ce03a45e08b77075a2b9c5d4903f0dba13342d5507b829e057483f4c3980ea30e43c182271a654106526822502a61d740ae903b8ece34da112ca31044a10f47ec8b2d13c216145808b15163e059c466447d879e15bc3d1443d8baa4102112cb2d02ba28c44f085cf0b0a054483e8b31160210f458a907b0a0a166458f85ff117a34cc05584e909f61f8c1128b2710d6349c230872508f910f6580816702a240ec21e898700ea41fe6998227187140ee2fe85d5207541f658081510b9e059c3c186a2a0f72c544c390798b32144c2ff4f1b8b0a3c6c29a50778a1a17f283ac59300ea3e82641c169190541ce23685c490830d1c4204eef94de277c8298c7d1dde3f72838cd2b06963482641c3b11905212e0b4884b1f2110f6265850d0a022c7c21e8b26a0d7105c8354837906e0d82837c9170f9d41b6346851508b1333e3ba877316cd2de65c287ad16f92d1e5a38ccf16f239541388cc0999f0944133826519892de612c825b19a52d1e5a38e07195a097c6f94b47968e32ac1358df696a3094413482651cdd2d2e12c825d1d152d1e12a8253196127be1288267199d27ae02a89c78ca63e0a464cb470f562d2a218c58b16a110ae3d68b7882ef1484215887710fe19fc44087c1119205dc21887849383271c3d689c093d327ac3d689ee93cb27943d689e8968b2cf43d68b44887b105c21e455582ca212c7b8453780ea0cda215c5210aaa14dc83681770fc21f0444088cf085541b621684391102231c3c2506b80ea3f32829c16902ce270a5a8c5850b2627e2539ca6d0f5629ca5a6cb4d0f562d42750c2691d4141460e7825103c94136829904d069e4142834c64f05223e0a833c16702e9414e6e990531b8941965b2906397a20ef454c50618eba261a82dd0590bf21eb482d45f9976e28042fc8b5ea0bf1eb457583bb16bd41764d787ad1349416e5e08b67141217e63ae85f8a0b32cbc82bc7ad167141560b28a7ca0a70d2c6c6505186b235f2826d04d1b79413e27f85fca09b0d4c6bf504b850e05ea824cbbd16ca281c54c8af3135a161c0b3884b2029411e1e2904584720e52821c3df072521f618c829e906f21f441b50418a1617f281fc3b3190540f63ae89fca077233458f503996ca2f44503903782ce40a619683b30ef220f67b1883d06cd)))) (q (q (q (ReplayFast.packedGroup 6 0x3840c5c16b037a06ec0b6818a91933b643d340dd81ba038c0174429810a0204017418980a241a20bbc18902ee10a459748bd812a03ca214c18908522cd241fc6f108ca1d1426186830d1215e48094839954e160e3d18edd0f4914de27685368853062441c87ad16722cb43d88b311602059c21489870b0628c233fc4fd0de21d122e3c4cb09ba1d143788b268b07171c2f38151107e160c3f28b1f1122234c42e84dd162a40845934429831220e458081670eea2cb42e385210f622cc42c685db1462054441f87e10fc61f94440867f112214cc46983f5085217fc58a44138f1e104a43fc6791083221c404483983122782415c1c1078e0fa2351c5bf0935177e1e3818d07250a3e0c681ba81cb108c07284c4844b059c3f28c3702f20dac0398f94831306242ef875d051e171c4158153044a1a8c0b38a34905708944db45ff811241b22fcc5f920e20d441a68d7e8bf334a46de83571af9177e1128a4c8313089452c416b831205ac0dc45838b8e160c56045658df60fea218ce6104a239f2215c16b18ad0a3e112817714a108961128177051e28040a785f90b9e2eda112c225051e292c21e842b207a1d9c0ae87b10f5a281450489ed13fa0c941e48a76885708942e58177051e10c40bf8165029e16ac0ba87b10fc21f8c6b2867f034a32141d6842b1e92416c5bb8bbb204a2b9a215c22510820a3e5b28225051e23240bf81a120a6281c2c6884b105605d41d683b920ca2e043f28af30f1e1e9444886f30dfe234c5e684db17650a3e0bb8bc6844b05dc1128bc70aca0f8c1f2839b08560894464815d0b1a17fc69389ff0ece34dc4d6828f02ea059c5b2428f8b1a349c4ff85cb0fc61f9419f8891033e234c05384cb0e5e04e4039821320fe348c31882ab0cba0a3c1854565844a2a642158225119205dc0ae856507ce07045e3858d0bbe35444ff89ac8bbf10ac0bb82250bbe15940e08bc702ce16343fd87e51122234c26585cb07ce0e8c0b089ad10ba139c2788b93174a2f3434687f18d861d1a2b2c5df02ba05dc11288c9085615943f883e906322b141d18d2a8fe3059c2c687fb1a561f941d1889107d2234c18c8323064a25b42788ac88bbf08945b24565875a0f7c1e783c70aca2d041cf85fe8acb059c2b28bbf17922e0c2c385aa8acb059c3bc85df16ea263c41f89b50bfd10ae503822582ee10c42b2822508560f3c1e487f1151a2a0c53c81670b551fc62e78c8510fe1f043f88f41117a29d2215c1770aca08941ef83d9086205744dd83c70856173c642883910fe1f043f88f41117a2cf24a0c6350ebd10ae2158b5712822dca215c14f1a560e7c21549bb82ee26ec54887ad151926ee0bb8565044a0f7c642887f0f8220e445e8a7a9073321443f87c1117a27e2112c9bb044a0f1c4e04225844a1d74642815513ca21fc4f4883916d126ee1e783c9137e26ec4de88378eba32140aa839f065a20da557c9e7065a27b2556c67900f217363e388a68acb15940ae817707ca17340aa875d20752a06186863b1e12209a4fccc8510fe1fc40aa85cf0eba263c7a087ad02c62d1462b8a808b9b17341128bb7029e172c82d494182ce16ac8148bb88b57053c2e585aa8b9b17343c787a30aee2a3a2e6c43113fa2edc0a785cb16b22ddc0b385ab9e8e3d022b2c56513fa05dc2b28bb702ba05dc2d585650b9a0f9c557839f029e27e42188aad01f625040e44ad7897a146a560c4e71fa125065ac894112862ddc0b3878f1df206341ca81750f461a943f287b10efa1dec315889117761a24360902f11a52ab62b28aad0b992afe04c8ab1808e0312557c14f086235445db89ff155b26840e08ad693ff172c4ff8171021e04242f78f05033d27fe2e587e30fca0cfc448819f021a234a4fcc161074627f40a78d5115ae07040a7816107462edc4d085cb0152067c3f7833f0fca223c55681708b9b15940bb815d07d20c6419289f9029e34ac1d18abf0f622b022b2c177086205744ff8aaf0aca0fa418c83230b9915960ae875d0b9e0554642887f0f820f9c45e898f0aca3c6c3b38d590e562d82557c9ff190a19fc447887f0f8205542e7875d02ee057419283e9117a05c43b38ad71ab207042fc898d155b043c46949ff8b5605dc0ae89f9064a0fa4642867f111e05543ae84310ece2b5c6b581c1073e28044aa89ed203e137477c86f113ed27e650089d58f6228122e6cc8510fe1f0445e81551a560e8c5568ab1155d16ae0bb85cd0b562d5c3d68b5a8b9b05dc21885cd02ce1fec3f1867f190a2edc3d68bc08b9b27f42d5c5cf02aa416a112c9f90f5a27fa0bbc15d044a0f9c1ef81c50b5627540bb85cd15af271453f859302ce1fec3f1867f190a2a3a2e6c5ab038e05fc2e68767149605a421e8ad70b261fec0a7884b0fc21f8c1dc8d650cfe068c6428ae713422ddc0698ef90dfe2ea256bd03d13fa29de21e87750b9e055478d8d591ade27b439583b91df2281437989d08b9b16ac2e68a4b93ce21062c98165029e05d43f1867f190a2d622e6c5ab0b9a282480087f50cfe32144fe45cd82d205fc2c987fb029e212c3f183bd0cfe32145e0443d990621047ee417793aa057411283e707be16ac0e28a11136e293451a85e10b2610f43ae81530eea1a8c0bb85cd14763bdc52249f183da3b624eaca3113e227824e7c1691fba40540d189d5139e) (ReplayFast.packedGroup 6 0x168e6618e5304ce37d223ec01900363b620cfc66b10a9065e0cb85a3033d05f622a822708ad05e64f0817914e2249c494817d1669060e257859f0bdd05f60be8183079e41620c1c17d165e1ec4598817d03064162112ccef0f0633a20c1c32502fa2cbc0bb822508fa190c35f864b0c9a1b043278b1f155620c43d286f10de62c9c2678182906316cc2e1878f0aa621ec1d589190ade15c45a388311e3e06fa23ec47d107f1e943d3877d154d0896192822508fa1cfc3d28683154d11f637386eb066f3b645538b3a844b0c940be8b2f02ee2c040b3858d0d121d1c39f84cb0de6060c32986551462234c44887e502ea052c2a985510b6611f20c1c17d165e2b745808775044a3eec58583af146216340c188d2844b05f45978add16021dd40b3858d0afa1e7451885cb11a60cdc4488073044a08a41d78195161601ac7d747dd8d1a2b0a3a5c3cf01c1169e2d387da8bff014c2e3c095018916a604c80c48957229c33c447b8e8e12f439f447983aa074c114441580aa154a1fac05500b2153216cc6170032189c0ac8765116d0656101877d0cd61ea20c1c225112105e659a8b010eea05f4597858b0bb605dc4f087ad16721ec4598832502f2060c58a85970d1a19fc59381950802141c16c85ff08aa11640a58987082a01cc2e38fcc832b2c7c0ca84cf0bdd060e0c18b1f032a230a0c1c927125205a42ed81831f1e168c2ce859f030a2c9c20b87db0fee21bc7ee8f7109562c2c1d686d31df1061627b883e8307249c49484cb09aa20fc5934179924e24a449281690eea14bc44688911aca1f947ee8ac502f22c2c0a5818307920ee44fc8adc830700d47b881a90b5205fc0c2818300be1f6c0ab83ed0fb906562e48b1e82fb05dc2e9859515820f7c0e281c718b6132c0be89df15fe28bc537898b130a05fc23c8ef709f6065458e8b2507ea034c2a681a302962cf223cc98514de277c5898c7d0b2205e477787e1161235942ad90151dbe22b456d8b3715aa2c920cac17f09963bdc27d8b1d164a02ac2e8846108f6034c7cb886882fb2b040e28a71159205dc2e9859502fa052c45b875b0a9a0fd45608c5b038e07141ef874b0eea11e44c3819513621eac4e787f50fee21ac444888113ae163c33a87849103132c77b84fb13b222044ed47e7813603120cac7ab18b6132c2e98595029615341fa81c7116e07143a5898702d2110c2c987750eb61f9c3c2872b0e3a065458a84fb164d065662d84cb0ba616540a5854d07ea05a422183e71506034c7e281a30ff21f5c0898b1f1dee122451481951d151f9e62d84cb0ba616542a683f5038e07143a5898702d2110c4638d651fba40540d180d30fce2ca427d8b168fcf0f7c5858ef9164e1bfc56e447982ee2b040e281c70ba616540be814b0a9a0fd43a588b70ca2316c26583df15061f9c3fa886b112625644c18ed718c613fc4bf8f45081e26042e8846108f611e402980af0d5621f44b448938fee1f943fa886b02d21dd426589651126163c4a88c8713ba13fc4ed49518ff221c43fb85e112a125962658ef71dae13ec58d8a2d11022c8a449c4cb162228a463184ff161a2c3c440c0ab0ba23c0a3f3cedf12e11d2e62d84cb0b2a174c4e98a2512f6164c4fd87e715fa3b5c63184ff15ee2be457d8075015617443a547e798b6132c2ca85d308862bdc77b84fb15f23f1457d44438b2619d403a81791126110a0bec1771582316c0e381c507be22040be89d3144a298c4bd89fb158a05fc3f087e31aca0cfc0d18f3d01a62be427a8afa82fb1c2462d84cb038e07141ef85d30b2a2a0c4be8965141626e40b38593158a1f8c3f3833f1e3205f479e8a691dee13d45338f1514d601d47a9417d94161c240be818114ca2624539497d87be174c2ca8a8312fa05f40c3817f0f56289c51989898f1e2a441c9497d98b6071c1ef898702d21dd44be8edf02d21dd44be81a301a640547ee8a19139e2b143f1833f1e7a262453649cf939e278a50cca33144e286456a8a2a94db2c845818ad315aa2c624c4c4f5164d25f63fb87e5158a1fe443887f5067e1fdc2f084cb13623cf44ec8ef709ea275c4ed858f12a3034c20b87db0b4e12b2440cc5b0b2a174c5968b2b110225f44f189dd12a226c4631817f13b22cf44e7497d82d2164c0ba87e11aca2b244b8cfdd02d23d240d18a6d01a6260c4c4897d204a25c2536ca6d160e2ccc56c8b2315ab1bfc77c4a6d89fe2ca4582902515a922063ba8a6d12ca282c4dc8ed718c613fc0b3859314ce29a45358175015617442ee8880965716545958a709103105c3f087e311020cfc2d4819896572cac4ee89511362318c0bf900113b22cf63fa80ab0ba23f5a596c4cb13a62bf4531897b0b2627ec76b84ff02ea2bdc57d87e5082e034c7d44b2b877a164c4258ac982fe28c2562c59302e92b0645c8176952316542e98a4b0ea232d453a4a8d8c961d9202bc87b00ae22da541c3e50bf529ee1a187570eaa1e8a53cc39314ef06340e44a758eca19442a64a4b916e21ec0a2805780ae05624ffc5b30b6a0e524fcc6f30f4e1e942b7877d0b66153445b8651154d27a62ee81670eea164c20b807520ea2f5c5ec49e58a3a26fc28d49c18b8206fa4dfc59705b126f606284e90156335a4ddc59708b926d612486a50d3e1d0a4c7c04f00a61532070c16b01c125b6321822881c3)) (q (ReplayFast.packedGroup 6 0x3fda78ac6150c4a1d92210c203084219ac26446198c1e1862785c6150c3a1a3a784c013018d3c1603280ee9ddf0f344e44ee580b23d6276fc69f04993b7639987a09cff0b8c78f4e7b80aa354a734c09501dd39962b5887a8eff1d343b2860f0efd398e2ca84451f1a2ec2730c6af060602b466d4e5f814a093272dc41f0c11394e55c85c49c7f1a7c1254e3583a6075c14a4e318792335c2fd4e2f88963b92713c1450725385634f86c68c331864363445b8e9e1e52041c41f0106116a3dac6110f69210e6ac8a8c86ef210c1bb4e058c22187c3b14e0382ca272a6fac28b0d9937a62b585c49b7b179c55c80990b8a1e341254d6f8c9619342a94d598c26187c3634d558d3e091a3eec5970fb9354e3278f829a570264063446b8de211aa694c6f501d6131a271c5e508361822256c4e3082e12b233fc09f05f112ae1e483e887db0fb4255446b912e19fc2df846b0d0e3e9a691c3c91df12cde1da8b3699e71aec3154985930a1cfa678c31507d1336622d8fdb08b1335e2b78fba999f194c3b243798bce1e3c7908394845b0e741168378895b118406981a31f7212b2661c6830d122a9a657ce0f16963972642c0b7017600ba492c925190a09a41288e7a990b3a6c12e8e5e92073a1474384731d1501fe4818905005d01f603e800100fd320e1e8828e98fb1dec1a2445f830e117a0cec5d103391fee0b387fa969709445a54c3b82d2405261cc3a9208d28a62cb8fb48a4b164c7d044198b963fb209fc525027d0fb61f6841892d317544b4406f80de28a24ebc6a513ad276604c89d88b0b164c2c248978bce225a0f2c1cb03c91ad60eb86b4894b0b8425247a98eaa187c30d87050eae1ea25d8c595176115860e28560982f1df43bd8aa7105a1e92304c5270c1102862e280a11f49045603a8114982324a43ae8942981f143c24e4c0987de0fcc7b94c038b2a174c43d4c0187de0fcc2ea850d09352ffe1f783f10b32144c044845683b7076c4ac827313010e1e1c385c497e3277c14b4be99d0a34541538e6897cb140c5ef4be199e61e0c6784bdf87e60fc480e4bd98c562ee44a64bd7873e06040cd4bc991a63c147a04bc182ca16aa5dfcd2906a634825dec3c507d12ee63d889489763174c2a64b8387a63eea5bac01302b128ce04f86a514652d4e5ba8b53182209946004b5384a62d4a5bacc15180609646074b738132412c1e28aa2969b2d345b9826504e6305a5b9cc0304da30225b6c0530c9a3dea5b4c6ef0dd218aa5b1c09920952d6e3ac862a945b018c51641cd839a3c925acc8410ced2d5e0eb824b0c4200ba5a9c251180d2d366108c1504d2301a5a2c09904892d065f98bff04d22fda59fcb3f17c22f941328bde967f2cfc601826b180d2cfe133827118292cde0c38f70966701e4596c7c7100d299612a8a64933b12a44ce4b2b96f22e02594c94f0f5a2522592c6950469294e52b8a4f0f5a294a591ca5914b61eb45284b21a0ba26b236ac6d515c92c7636e8bae96372bd45758b198f5a2bca58bcb6516be1eb45b34b138d261aca588c05f00f12c3e07e805f00ed2c363a48afc930707640ff89830c4a00ba541c2df15052c260308af8960f0af4049823483f701840fd4aab8bca17a404a8aaa95b70b8456d4b058d2e08d2555c11715552c0e38b8aff8cb619e257ec063058e2be257dc06315f3197c0fc46bd8d7a18aa57bc7ad17892b6e2f285e70d4a19ac3834ad98bca179c35286610e0d2b5604f8ef095a71f144134ac98cf22b0e4438814955701940784a6394c60c12541c5e50bd2027c03580f894e7027c16f8248816300fc1fd8f37016129b601b8c5494d72a94359487f8cb621fa532c09114c921fe31a887f14cd29a634c866b0e6612f48044a67807a3152532c69705520c24531cf4f046928be0318a2e94670b9c1244a2f8cba28b615683091eda07e2300c6010c0e1aca515c079107b217c3e443cb8796070441e4a298afa1e843d18a278cd60bac10145c7808e045c2e34a258d321b1a376c6ed0842130a50cc5d708ca13dc35f8a0b8812126a4fdc4d3200d27e60a1809d005d0656035819493c7334c70382751d15277e123824d01320a7a4eec04d0c8e114420746cb8d3e193c14086ca93b737ac6dc87211bd1276613f80510195275e16982489103075c0ea81d91102398c71882ab1ca5274e00c80270185273e708827119b91f363e680c49373005c06249b1936239b470f82511d1126c64d8825304ca37f24d8ce0d04b2396a4c5c6a5206126264c48e1f19d2099c7444989931233641328cb6931309c41358e0c930b1bc428c8746930705141a4495993062564662825d196125661318958930733ac710825b1cdd26064c0825f04e237fa4c0cccb04b232e24bfc1ad013a03ba4bec02100463b624bdc97b12fa389c1368e1892fb09941348eb092f7382474882731d0525c63ec889492d313d42fb49659932096464a495984ea37da23ec6990c9e11f47c1495181363eda492ce031c5e095c70848c785a6230e3528246915b22b4461825d04b63382461ce1504c632ba456ce651bea09d4661489382ce16ae2c685aa911322244498e8104a23852449c25704ba3812444ce651ca609a46fa488191020a9415b8e34910339fc1518e3e90d3026c4c780c290ab2154657825119a1215612d82551c0920c6015802d1db1) (ReplayFast.packedGroup 6 0x5944664f67838e22e2459c0e701c2263c459813090f3053c7b381968a6b21e429a4fd38dfe284e5098fd293f702ac7ef87d313f542b600e80c48333173c0a88198a157071445c4f038ba202ac78143bf877e069a854cfdf0fd5429e37f87a4a14b09bc6394c8381ce320a45dc8bb0fdd106e2328efd0836127408b8456a0f7122c2ff42cb81a20b2a616c63320f52b0e0c6878f07aa0e5211ac65f0d2e0aec11a42938d5a3cfc7958607052521c60fc8ac30ced178601c8c2c8b4f175c200849a89671fe443887f70bc2105c06b85a70965418655c869f14ba092a7a8c51b0a961472010c021004e03ca751c52b0691385e64d80fd189102c623b80b09bd737ac6bd4e0584c637ca6f5cd9b04b6326a38fce051f3912d64d69061134111b635084b508d9166e38f859b1d7e1c2c760471f9d863b2438f8ecc969737ac5a88b4b1ca937ae7038e2104ae37da6f1c5cf1ea1378626f85569ad70abc3704861882e164c43087c1190d357635f862a9ab7174c4598e6291070fac4414d45860e209c44f8afc9a7b09241e2824a9137226c14948b79ade154c45b84970b2e3f3a208c64708212c36239843507f51c6630f86c8893f0d441aa8d8c86b31b0c24f41e7961a079a1abc3570e321c8c6f543579bc61c346f0434b9a7a0d5c6ad83590696357269ecd3d1a8a38941aa8e129a8b0d341ad8e169a7b34f469f834f1a89356e1ab8d5b06a635aa1abc35d06ae0d4475150498202326a4c0d049140d25664ac898104ee09846554b138e222c4a6b0c70f1625010e0218041008a3582021cd3f0086386a31fc63f06ba01040f34b2d80722cb403c481f902a207c11ac1f9000e08d2851c5c3037d06a606b816903513c1e2898f06990f164464350a18b92139c7c74fdf8ab635940bf8fdea13f00a400d80c68ca319447e7509d8c8a1d9284dc01f004a03ca4c9c72d0876264a5dcc143032525165dc8944a12f425c52c4b2d965a079284cc5d11739425e3d88a54a12b027c12650938f622a5a165c17f077e0b2a4b8c971022542461ea818d1f763be42be8a33037d20f6319843900fa20f41fd508f813e0912846c62f0cba10ec38f8678a11718cc0e6906987f6216440650178212312a4f1c9e320d129d605090168cff091c33f824a80b7165c02d454f8d4e092a263c5d714ea153a211c4c3098e108c077508988ee421e04780b2a10b018c15681f893c742144f1826504ce33aa4f1d08519b609c44f1508584e609d41348cd2a0d342148348cad04ee278a834c26d20d142167078cb904d63882841c2d51ff942063538246909b053c4264fe98bba17247f44c3b828605620b0c98f018205823b5c5270a561daa08ac4ef0229236e2738fe1187521ae23084d301a61744055817f03461ff43fa87f910d61f5c46d507f8f1e1e8283ec0330c5e11dc83dc43907f541de0498230a0eb0e147784e5f8502354a354c3410686007c30d82028b5b1aa412445578ab635942d641838ff2060c4388557096121ce1e6887286e71aa472f40cd85ba0e140668373049921a62938868888713bc22142d980560b624c1c145130523362c388cc8fdb400c3f64fd79fae12727e9cfd30f4d41c63a284890e7d1ff606987fd095d41b635f87469fe326fc5c943d387a63fc2834c26f19613e864e38fa11f050c3e11c830f053541961f983ef0945418e5e687af17a11a063438680a0bb162c7a546818d0218aa816c5292059416e07584f920b31194263505582ca2b1250cc46509ee128222ac68d08a91bb629385e508ca13dc3768a189e77179479d505388161532827c5e508ca13dc3768ef50d7e1ae4633504b81ae267a824c7ad1411411e24884870985410624085c4a01f216445145ad81a616b42b184b09fdf061c80744f388ca13cc7f74f4787a6160a410c5e50dda319a165c1a7059620843fc4a1994323d1a633c62b0f26319a7efc46101a63f7a0c1c7f91aca21c44468182a03b119427b901ca07f264426e8b70a01f0344807503d88ca225a81dc503203904ae096812b0e8d3e461dc817f1f21235e46b882c8a6b054429a5039803200ac0ac502f982e1e8a814c25d1b39409601b863b03cd408602a815ea03f082c6c0501b84ea36da80ac85310293e362a68f8d116d402600583929f8b0c3c7e2500782fe053c2aa500383b2075c1c74ff78d860c8414f4fed8bca119450c86ed0f261714072800a9fc70f4c77c4fdb8ade3f66326864b10f521d6027815a8ffb21d43fe81a2909f213c7a54fd78c9a1b227e8c69f0721188e31186c88a131424200849c805f01940174fcd8a1e04e27e3c16502d2279a7e2c23905293ed65268a3b07ee29127d4cfe309393e9e57280d312f13e96287849e9f4310242a94f9780d603ba203c98f0189016e20388b3131e0fd402d489991321bc427f85b10b66130c2bc87a09f27018444f8af89ef710246014f718ece16fc2d98ff508123dc27b9c5bf0b66152c2008ff51ee3192c24d49158a9a245445b4f6386fa36fa7acc5150e8d3d5e27f8c5a9e4b3d14792840e9eab1aa42364f0389a63c0a7a3c7930b893cde2b987a0888b16542224f258c9a0a5a790c595131e398a46ac64d0c86115244cc6f109fe413c44c85f69097190c34742d7839a018416b45af82ca212c7c8834d187d1576230855b0b5e157446a4f1b8c2e189c3b24f198c1e))) (q (q (ReplayFast.packedGroup 6 0x126c36180c29437188431286290c3a18545ec894a92b323e403a893683b706a40ed895892d725ac7048df904aa32ca50bcfe11ffd27ee0e388ec8413133c104486382fe218c7a549cd9b6236e24b8c17f167a3ffa2dcc5bd0b7215fa4b7c6930c761ac45528a6c92d725ac133825b1cad25ae66a8251198d246e34f8a728dcb25c42f746e38dc6181c37248db8b962f22427c84f032d236609680c891ab1b04679469d8d3a22c2454c1b105c63c1213ec27d138d21264248ae8910703fc6144867943628741fb8a1e90bf025478488bc90af06042c883f70156054445448498f5a1ec457847d596322bd23e9c6c30e851f263d483448e2b059c38a477789a627ea29ac74914d914ce0a885cf0b1e219c7a987830a6910fe2e78591087e14ca3b8c17f21523cf2376c59118bd183606984d9082e05947e58c8683570594068860d03551aae1fa89c6888301d42204687836203d2037c06f12d6420a33dc02d0036056473141a582fe106419c81a48c6f01247df460d9e5204522d2caa503c9159e2e488da8ab3172c0bf8fe11e91148e01c8c2c89671a1c83644af8a1e1b3a238ce371a1e0ae472a406d8afe01b40df442f8b1a1fea211c5d70dd90d1e1a38fdc837b06f40dd857d0b862cea1f6c31517790fae014802d032640b2199c39f074d08be44890a0839f071c21741a9959a06a40e789cd142e2b3c3d58acb02ee22e462d81c5038e132c288850b09fe297c4b78ab715762af403a89fa839f05dc0d488b9038e15840bc8acd06662acc4e68a1714be25bc21e81670b261fec0a7817f156a1f842aa8ef91aca0ee44e5900d154106a6563901120560ccc566891d12362b2c2c5832502f22734559877502ce08bc0e78a5f1df2409c20986d30de22a842b78579182e2af41dc868901ae06a40c184b309960fac55b422f939a2acc0b38179066608bc3c78c7f031a42441f2839487d723543a3433382f207ec81583c9079e073e5668ab5039e2aca11bc17f0aa908be55a85ab142d086e2ac8f16841f144462d42098b9217ba102c8d309961d0a0fdc17707be22e20e7c43d14bd053632187310d9104fe21180f4824f122c717411b80a6212203dc6471f9d00d6028811a801f00d4007826304ae098485a86ab049e18dc03d8eff1f0a19547804035801e098c12b90b5049e236401a807b0432326c85f8db480f70f8c6bd4035801e095c85a80350872049c10c807a824f04fc6bd411b9f56030a01ac00f216a00d401c811b024e04fe1118c42824f086408dc2571af601ee10e8c48806b003c12b90b5006a197409f8219216a00d432e811a806b003c12b90b500f600d4093813f9af6081c6c84127843242d403d8035023708346bb407b80f618e40078263216a093c79581271146229c42c87c707f611bc09f811b00be01e407d814d040a032464a414d8192325a09fc00f04ae42d46bd8d91046e082407d8b111891049e31c871d0cf1046e08d8c45040a310a08dc20f043635da03dc639101a40a440a403580f600d4007826304ae42d4127811b027e086c64a8cff008e049c7f9413f849e35ec64d8d01009642f203dc639001e098c34a8257039e42d4127822f05720aec15b807b02361c7433c88a310b20fec2378473027e08dc64d81291b6504fe10d8c9519fe011c0938fc88237093c6218c49185230cc028811a80f718e41f580610cf6228445188a70d5a183400888590f8e07ec2918b0d185a0ff403d807902ce0ccc3bb86af08e2161c0a681130fa61f5c2ad813f095e16941f685668cf7018431c83eb0cf619e484686af185a220c42b885f0ee21ab400887c903f601ec03c81670666044c1b38c370fa92366007825704c242d435586379b7208646d640358cba10e401c8639211607343578ac8801f23646d08639216a35e4355824f043a086410f8c472166366c6d1800f216200d44518d2500a218da46cd0b51af2016602c824f11b118de42c86369b53175c20a4637807210e41fe8c2d0a5e11bc0af802503c1003e12790b51af21aac85990b100a2366c4e38da90c6e003c3dd88a7006942fe3248f84806b081c10f8d8f1b46197421c87210cf1003e01a824f216a35e435590b3216201444e38da90c6e003c21c821f1b4542f608b8ff2a177007406150b98136030a85ac6ab1b6209a412e83e31b35046e04a811aa053216444383fb0d5e19e231ec63d193e32641308ca49b7335e46c482611afd36c66d88273205136c66d282591b9d290e32e8870809b01348024a3f932e02bc4af4999933235e41388d9c9333097c12d8d7e92c31ed436745318a6202a40568a428c7b18f46d2825f1b9d18f613b82631b3914c64cc80af12c10b061608c9904a23252160c26704aa35e211bd0b7216a093c6cd8c9b04b635ec11b80591aa508de127825b1af6193c2498d270d9e1ed46dd86991b721a446d88531147e36ec6d8825b1af6097c6d6824f0c9e124c693803b012215442b88d530096312431e864f0926349c1d5836d18ae0b0411b881b113e3cd4584800f1b2210e41058db48583005400982a1058203bc680500fa01e19f251fc9a1015202b451f50b7849e032285ac24f2166032485850b3a16609bc1318d9aa167369412a8db6a163326c6528257193142be32083fd0df71bec0f2441580b210523b9c7730afd3f7e20b84d9096114ce0a88532919b) (ReplayFast.packedGroup 6 0x2dc4416832909aa133c5b584b316dd303e6008c09099601fc3c5889316aa24ac19484d5099e20b45a484b3169d30263c78b7f11262d82600c78f09b62ffe5b8889316a92eee089878f0de224f444985ab02ca2eec0748a7e977726a43d889ac927b2dfc3d88b808607033c46988db111a26446b280e91f322a12089c0cf0b1a1e743c5878f0b6612c437f86f1097a24f446988db112a24c44978ae116fe1f6437b83010606044c0d480a701562ffc5b7493d89da13c45bf8b91073e06042718bbb074e2f32258c6d30f1616fc2d9807f0962132c27684dd09ce13c45d78b89127a2e5c2b1d023105912c62c6814f0f1e234c46d888d11222dc42ad87e50962158c0ba4bff8d8a3df20d5c3b503552f9659887b116692f7e2e5885c97933d9c0bb4bbd8d261b7a438c0630cba0ab44384b6d82322c3a59ec59512292c6671b82c71d192c3e14a8b47035125b6327896c961b0a5c5a581a8960b07b414a82970d8a0312423cfd70d990d1e1a388468a5b14b47514af185be423a574c2b5061114a60eb852b0a521a7c7a64ad5803a3bc2567c5bd1e6d2b361548b049597149c2969020959319748424ac78c6a2af632e86789577149c0bb4ab7855e2c22499c43912652ad639a86990e092aa602f810300f1297e14c81a8805f011c294852d012a00ba43ac5270a5a21d250fc5691bd1286e17186868943175c2504a178cbe2bf480a86e093f7094c675426393f6098c660826119a5098e13b82631ca927ee66d8e5d04be3a2a4edc9db04ce09bc12a8dfe93b7276c65c82511995276e12b826919551dae325876a8e07183c30887029377008c01480ee8fe71fcc7f7438983ca206475c438787120e1a160c2c11bd5264e4c98e970e3a3a624c9c70d0e263a524a2c18d201510fe7d380d120950c0e181843e927f10e41fe49398f1e3d1a49ac10f13251d2e0e0874a926700e4845483d807220f22b2c0450ac924760198b0e921f164c83348a9813e22a23c4c5910f1106f61e781bc921b0114857490b8b2a356a482c639161924061338a6691c7190447147c384ae1f0a47fc2811ec1053634c814c8bc301cc2f048fd823a41ea47dc74d213923e6172907491ef172c84c4285850a3f42052c0a51ea916b605285ac91eb2f7c03f48f397ca01fa2eecc0900fd15762ee855c91e3175c7d0437983220de2477c0bf1fed23a62c68f4a8a13175c28448e78ba63c82471c04507fd238619c819c91bf172c50b48cd808e3fca435c9e3053e06a242bc047013204a406145658c8215940f2484d80a62db424b89bb20090cf634b82a9067a08ca40cc63b18a91f0e153809316491686134826f192915d62eb90528a6717a42e285750371115631d8a6c8883276c22087110e2e379a220cdb70e1636d220bc2e715a907de1838f6d03ed086e10d8d990552363a10dc2af0546369a0e1cd931b5a0abc6e84187878e03a4147415b82d60d046df4151873e0cb41d8818702d2213411b85a1043501fe0a8807f121214cc4a6815b1652104c2b7877682b7304447c88191285054631286150eca242403f893f02a22ffc476845512963bdc496893b02d221aa0a8c909127e253403f893707de300c20b81510a4224ea0a8c585003600b40ad894b1e1619d426b8151127223dc0b281c3088226820e1c6210c2a070a0a8c8f902a21e244fd8d32882f0fbc601846f003600b40ad83ef12860fdc20b88f9038e2ad23c4c4d920d510fe054811280ff1e2403f8948882f23e44768909128624ec49b895909a6105c1fb843e8f13244c3c0c1c5158101fe03f89128eef0fbc00d802d02b23c542a8407f80fe24c44a687ad129e0f1c0c685eb0052008c63f8fc11a46070450d857d0de603cc0df45218baa320450f41c39802070c290467b801e36da299c07f12610efe06b83be8a430fbc1f9850d0baa1272256c345073101fe03f894c88c3071c3c0407f80fe11842f58a1a88c301fc49f8461129624241f78177176222e462d814b11f207140e384cb0b26244c476816510d641ac49d8ef7126d118603f8944838702fc364407f80fe070c4a4445787de0fcc25641c3927e24240e188f90b9606042c583ef07e214847c782090f5a132c26a893b129e24dc1ac84610a66066c7bc87ef00e61f9422b8f4b0ade15c448981c1155114ce0a58151137e250a290c5cb111e0cfc7a08928895b175c6074461874224720e1c8ed121224fc2e584dd11f22f24494407f927e006c01684ad00fe071c83c85171172056c47c81c3128624dc1f784cd07ee35c40a8890880ff12b449f85dd08aa287c03f88ef11e223d447988df030217442b081c508c223ec45c878911ee14841fb8a5e80ff115400d8a1f00520314256893f0a6601fc0e288fd11c6242c42b867b121d01fe00d802301160fbc01680291172056c3bb88ff00fe23841fb8075189d1dde3bb89a10f8624d23bbc3ef02a234bc64783f70156239a299c901121a24cc47481c500ea136445c8533127112b649f8ac1038e115450f867b11f224ec0b281870eee233425688fe919b233449b4777920a268449a80750eed12b625688e0956b05446974ab39cd639641328dfa838724ec48981c30f010d6628780bf06b12a9628386c30b4d2a865d889eb1805297e7fd8f0288ab0fbc1f885990a22115250fc3ef00360fcc01485d518c63bdc28585951f52)) (q (ReplayFast.packedGroup 6 0x135426d84cf045a27cc50289f5154a06a20d5c6f113a904563c7878b068601b40bc878f13ce2abc0368a070f1e27b40c08179073e044c500879f0f16170c3c385b3106e1dd44fe81150a0a06e40de816b122a058c20b80570836056478b8ccf0c96263c1d788ad13a206a416d8298822b1ec450286f313a20ebc08a415b87ca056a0b8d093153105565b88bb316aa2a2c1cf845e822716cc0368561138a1e3c4f6818102f20e7c3c58a0702aa044c4e881ab12aa3fbc3fa833f1bc606740cb89fd13ea029c2ca8c5b09ea05c2089c5b30f1605e40368155140e1e3c4f68181073e06ac089895482ab052c0aa8b3d13f906ae7b38f0713fa16141d3411380da1e747778a05203227dc3c789ed030205e41cf8561138a1b4c6f084df0fd61dc46f1819713ea27f4053859502e101b63ce86d302f21e3c0a7811300da2df42b08a8502ca06ac57090191dde2dc45bf8b811eb62b145bb87e11ece37844c841ab80da1e3c0898b7d0ac22a140bc8165029e2f245a18991077205ce4b8823716de164477b8b6a822b0f9474e406d822606ac0bc879f00da045427541718f3a1e2c2df85b30bce245420d8fd9096607f42514115934a1e3c2e183cb06062bac5af832d075e056a036c1ab022606045e3859302f20e7c1d38bb7029e1e743cf85c30f0e179c0b88bab0dfe1bc45758bc509ca2a5408a806d02c62b145af87e1065a0ebc1bb406d8b8616f4271806c822b15c42cb81bf171a033c03a886d022905c60d5811303022f1c2c98179073e0e9c5db8173029e1e7c36985c30f0e134c2688b9d152a06ec2b88597037e2e3406780751fbe203c0b841bb8f3a1e7c369878b0b7e16f42d985e7122a106c7ec84090946029c4c7819702b21fac0a08ee70ab615fc0678fa283571e740bc878b0b66179c0dd859518b62cf420d860f1fb2135c7b381ab12d2102426c41ab8302053c3ce81ab0ba23d043f787e509722ecc2c98f4b0ac22a2a25cc4fb097216e40b18ac5135a1bb45c941ab972e266c44c84fb0dfe15845d08b8715c606ac54444d78b6606ec2ca878b167a106c7ec860f117205cc3ce86d302f21e1c2f384a7096607f426984d90ac2071c26b44d98b2a16fc2de85b31dee128c4c78159003e05047fe44d7951213444cd44d3830217442ae87eb1e8113460b281810aae1ff43f5859f1e8112ce30785bd0b66015c43d801f028210147fe441b8b660b643bb879d0f161d9455380570cd205042dc440382a226320ddcbc90b6605e40b981bb0ac2100c20d85871341100e0c0839f029e1b4c3c3840309663bdc27d84d117522a3c3b88b9889a3173c2c383a71bc62ecc5d2855d0fd512ce0c0839f17162e4c2c383a6880706041cf859108062a3c1d38a98880706041cf814f02ca1e2437687e10fc6359419f8b371bc62ea437f8ae6837705741cf814f0bfa0f946b1417382f2044c2d984cb037605cc20184b318b617dc2c08599038e106c26f84d9172112ce0a78bc509be0c0c258c4d31529100e0b981bb099605e4089878d0b7e16cc2fe8bc509ae137c2688b8d134a2e7425885090b4e152c05f8f9c82e706ec089817902e62f145d584b309d2269427784e5080513be18184eb89ca2a52274c4cb09de13a45c68f73173913960a784d382a22d7a259c17909632edc1998bc688072a5407481bc8667161c0c0833282e7132c0bc85b30bfa316c2fb856d0b0216642658181073e053c2df8561038e106c20184c5019e05cc54b84ef150d05ce0b281a30fea1fdc19f87e5032e042c0b94403975e13bc5c441bb8996044c0bc814f0f3e16cc37986f103762eac57285611902316c54580f5087e05741da8cfc8377132c0bc81130b6606ec2c884d9099a100c62d8c81083706041cf89ad074e2682201c8f50f1616fc2d98947134a2e7441683290d7e1d1c323849a8377132c47a86f30dd6044c3cf81790f161e343c781bb128e2e34201882d0d02134c4d283291eb22354326864f03520eac4618459168e04941f441bb899616cc2b08ed718b606ec5c98f5b1715100e47a878b0b7e16cc4a38b9d0ac62e32181c561038226920ddc5b3152a3b5c6408a8709b2259a089c79f02f21e2c3c785c30b7e1e1c2d985cb02260c0c03f84030376058c2af8165037e24445458a85105a3d040c088db0fd63fa426584d51512408c54341bb82f2044c20186f30e1216ac181807f0f3e1e3c2e18b7115c206ec2588bbb0996135426784b28377035406b8991150a07040dd4403860616340a7879f0f1e100c2d58b7116fe136c4cf44038f1e170c0b18165037e2a5c5428c0111b50c0e3cf85c30606058c0b38165037e29fa181c6f10f1e16ac49e41138f1e044c0b18403060616ac497440382c61e3c2d589308607033c5ff84bd0de21bfc0b185710b1a053c3c5878d0f1e1bdc20188d311b60c0c448889516fe2b843f287d9022a05cc5b5868500e61fa2201c1630ae21e3c20185ab132213c45bf44038f1e16cc60484eb09ca16ac5b58b6f0806106a5ffc78f17fe12c40b18bbb1802132c03f84d5099e16ac259c78b0f1e24bc4c88b7f16d62dbc416832909652eee2c6814f133f30bc46941138f1e2eec08988d311b623ae44887e5085e2d0a089c07f02261e2c2df85b30996300460788eb133e26a441684d5099e2654811899a981f3004265807f0f161e3c6048c0f125e) (ReplayFast.packedGroup 6 0x35ec80d8c9a88a3276c228447d8d5621ea228c4e508a209d47024451995a09746604149802e052435b444b8486095c6a143d3804a005c06143a581320782024c04902b10cf63298f84860b0d0c1a0861f004a092a13ec25d1aad090e6a78d4b04d234e2119c14f0b26213a118c3e51171078e0d38c3b20e506460c883a907920c641f44191835206441e481e31bb6093c209847d1a4506461e48d810322367c1288259046106461e48d8103c6376c0c88b631942099c13882319b5e0f8c6e341e3849e06441e4800f03c6360413a8ca11316348a0f1c3c9032208c46d7800f049e0f8c6e3827703c508c6007824f04d209bc6c081e39942026412486111f0906461e49027062236bc0c881e31bb208c46ed826904de003c1368d811942371c028827d1e46377a118c191049e0f241888daf204e1b341188d8111fe367c12a8189194108c65fd878f0bce099412882671b8e367c65083810a89078e1278daf03c6376c0a688b10486367c1798251203d078e127826904de360485f8ca083230f241888daf07a6409c150879706da06446ec82311b3e08e412183051bb623fc6c081e30ffe2004356882504660c1c38b8ddc860b0a843908307104e208c44f88850466377432d8bbc84670b841738d9515923412118c2a104623d720c8c3c9032237541888daf06da08cc6cf82310ffe414419e419187920c446d783d3204e0a841b681910c8e1a3c228844b189a375c0878305104e208c48b82311b3e08e412181e3067b087c6c0419187920c446d7902705420db46ec82331b3e08c44118305060e03ec38b872d0e4206446ee8dd71bb619542448a24846708e40d441e383ca37541198dd90c6a078c62a80411a5a07f46ef83a506a63d8c6e3423383ca3754323868f0d9208ca0c8c3c91b020c446d783d3204e0a841b68d9f04a208c43ff882320a20c1c6ea872b1bb2191c0c8868f0467376c2288455189908c615086ad1e7e08c483b8233000e3414303869703f237741768d9483230f246c083111b5e367c128902706da064436686c9092e122437c8ca11bae3774086833c83231e3c1d48c39052a0644029849701890f4e37e877d07a5156e1c788770729155e03687a28a6f16fc3cf84c88a13238480044698bae11a2250c6c306b202fc28788ef05363d0c1b984a089df0ca47e644eb88ca3da2274c78f073113964ed8e0f1cba096c66d44e3849216b412381910b890e461c88e5289bf42cc85844db9aee36041b18d7c86f3091c1bc824889b315cc53a40a1814206fa222cc0311a2111226bc3d51289134e1738065097a048425c44d18e163eca25cc09f01e512ce6d98c510212328a258c63518a9117e15d82d780660b5a217c1d711f22d6a0dbc5d71e7501a603481b6883701fc38288390e01106612b8103054e1f0c7a783088807015c0ae43cb8b7e16cc50543a78f161e3441788c886ef31dc7938c52868f07540eb82f286771e2c3c6882d11910cce7f9801311790c0e0818a2e85b7004c7de422d8fe62f7a0d5c18106763fba0d3c0151f55066e1f8807f11e626ec37884c880db05e4036878f0f160d0c51b8a35065a05dc4db8a59034e294421e8a110bb61dd40b3819b0b8606ac4b1822d0ade165c3d38a3b0a6e1ec42ce8a5510c21bc4524422d80da1e3c51b819b0f1628d40bc89b714b2069c0bb877502ce241c48485b3122a052c56287e110761c541d78a2303761bcc4e48c17062a08167ec81130e7d06ee84b8a50835707041e58dbf075e288a0d3c06d146a1e3c51b81790ac2067621e8a10833701b43c78a3702f20f3c0c1ca3502ab284421e8a588227191c322887a80db05542f58183022601b40bc878f034e066c0e4819d034e05942d5814f0f1a1e3c2d98931125e2e043d8905d1eb62dfc3f28b770f4e232419488910ade3f6410241a78b1a053c3c783ad046e06720cdc58d029e1e3c0cd87b1033a059447482370b561f945a18b7f0fde0ee420c8ae1073633c20ceca8502e7224c53f4155830605e4089814f0f1e05542588b7c82ab060c0bc8113029e01b43c787871582071c0ce839f150a26440bf816502e60eb40cd90550fc235940d189cb019e284c0aa417382ca05ca0cecac100da060c0bc8113038e053c3c787870336164c1ef87a7033a05fc0b28f4b0fc235940d180cf142605544e58403132106762c9814f0f1a1e3c4888913150a29fc4b38ed903020cb43fd88370fc62a3c19f8833033a0d84544875b1ef5066e0a78b81153205445b24183822615840bc806d03060f3c3c78b7d178e0ccc5db839f128e25240a7878d0b7e16cc3d388c916be15bc7ec890f0fc60cfc7a0819711ee029c20484a283071e3c2e58183067e3d0447583cf0f1e170c2df88d309961e9c2be85790372130c0e0903e83071f8c447842f11a6132c2e185bf079e1e9c2be85790372130c0e0811596aa13744c6411380da05e408989c50ac228042e589e7022a223c2b08a01079e281c2c585c30b7e17bc26587a70afa15e40dc84c3038227dc26e8954822b1e3c4f68113138a0f3c503883713fa158450085cb03020e7c3c585b3067e066c0a589150ade1e9a089c78f13da1e1c4f383b1068e31ea036c1790f1e16fc3c386d300da044c4f68a01073e0604503858b022a27141d389fd035627dc0c189d10de627520c1c0d7076a069c3fa8183108a))))) (q (q (q (ReplayFast.packedGroup 6 0x37c2627c2b31c3230046bf4c09849e049c58680370712200441282151c6e392c726871118113136392871b1d9931263fe80c8988f0324622c12d1b9d310e0968dac986f23646d64c339a1e09a468d4c2f823a0322616ce3704d2392a614cd151a1e347468d86411625305e71b8df11c9639346858455153e2ba2608c1030611303e0f28a9f066907c674581f11d1916a62d48b0c98130cd47218d9318030b8c08e809903621f325ffcd1d12de346a381c6990e6a09ec1698d5509c61e3c38186c897f70b4c3528bde808b19040228061086a41a457c4bdf84f240c2516c0ff145d1c9e3938107055a28b418487cb0c012ef6134863b1ac20abc45588af0d5a245c57c800110312eee175841a8c0f181c0fc4bb790b6148a563c6350cba2b1c45088a30d5a20040fc800118a92b36566800318a9173601c8633155217345814aff88e61592515c0391456241240fc2a30cba19e4443881e8b772adc80a85ba95d3040c574470b8e162bfa5d8c6030c0e19e25d5c64d1f9d2ea62548a46941f287451e80d7141d2e660568a409367257c51c807513652b5625e8fea87af0f5c37989a0942b035451e80ad1429289e56a8a268a6f1bc429b4b978d3e0dcc5c5ca5d0499023604685c491d729540d486af14890a5e14b8bf106e63e2238ccbc511d62e72225c26f1a4d09f66938d2104d234d2128c6130e31090e225824304a209f25c4c1591876389a45dc00f1b9d119e2338ab91a7a22ea5bfc2671afd09d66e782751afd2dde12783aa96eb281435789f496d3099c70e4b5b9c4633b412d8e70942f149c50b4b51a02e327a5a5cc57085615c40a38056967b0c741d4882a966f08e425c4861951a160a050c6a110c20282488cdd105763672050c5e90141039623284f901ca24423c2cc611d0e10d474246739cda3abc15b8e488b1f19cc34687850b1e2e3207ecc6101fa343a34bc69700c2197c15d86df83f2405436f468b849e094412a8d7f0d16327a434c0c90bae21a258eca0b18f92c6619080bf1f992a962ca85d310f611147a286470451242e31b890a91cf16542e9898f018a069c47345bb8cbe35aa146c5bb0519275605c8aa4864f0c9c4ea493f8c6624fa4cfc78f133d0e9614183a4896300dc25848cd822e2332454c11f1151241601c8904920318d4480412780a6049a573c6eb0dce1bc403f862a88db0ab46a2428d8b6211b201ac28d00692586325896089a3196c26848839dda385c081888295cb174c2ca829f052e02642034a178136101a06ec18f001603740ff82f8858f12a41638a169567069c5058b7501e52a865688aa09167039c4ef88b2955b044c3474911912a04ca36ec6dd1221217642e8ff0954b143c79c4583931e0fd414c44c987e20fcc26443a7874e160a547cdab1b760d4c6bd4a7580fe140c2614a0d871e28341ca4a5f85c21c1a512cb1d15dd282e84d8ee693fb013c2a849fb898a01fa202c4050aa1277e0ea81d705e10c3e361830e84eb09d464f49db803a080a3b6c4f50ed90f460c683d1208927563468f588d7b1b1435e4913825a0a7a18dc31b1225021e0438228939f019425c49cb8f4a1e3484a45378a6e1e8245fcd0f117e39524ddcb191a1d26863d387a50afa428a1eacfc107aa15f47d7499f87aa06341cc499b8902123c2e246b7852e1ada4b8c45114bd066e1f9819a928f1c8c743494593be2c32489c6c10d121d1a488c0d51fbd24262d4829691d71abc0d448e18a0634a246fc3cd214d23262df85c118711fe600990ac8faf1fe43eb8110917716fc2e08392916315bc209433b867640ba456c06d10e5226635c8d5c8993132403f430f817e0c3a44ac0b91ebd061e0e0818690ef0ea484848619e761c1242ac0a9032d13663c7818d0bd20f547e084d91df1213e42788551c3e09dc65b485584e609d4674484f99ea38ac1388ec6908b0a7c14a8fd91c291b6605283868dab1b545da86d915e91b5636b86d48df71bec47148399762122c62d48379a120d7467d482f868a0d2a416c1d903a60d2a3f9c0e508ca1fca1cbc5b5072d1c5638a882d04ca099c677482d939e3a3a38ace251c2209ac65e46f995661c5412c86f88e2b1c5470e45a390aa168a407ccf906aa33823fac2ad0fe91ff60968d7e8feb3e0456447f38026007406547d980c21974556478b8c621e0c43844318f160d44218479d9a12381c1538df68f1735441288d4c885310a411447899ce20ad4686459d87e616723b8cc5d1ce21cb655b8e328e4330ac6768ab7197d1c5e2de82f28e2b2acc1298e0a8df339ac1288e868def1bb437b825904ca366a37bcd7b04a635e2376cd7f1b3a09446d644c387e20fcc261807e8d6f06a4355cb4b0d561adc129826d1bfd1ade70782611be51aae5a58b5104e632ba131c26303511a061f883f300fe140c2fb46698132092a2fbc4c314661bd42d684c48bb7338c66a82651965174604c8d3c8b3b0fc42ce807e8b9f053c69f45bd8dea01fc5b4419982fe059445d81988b73138446f45ab8266105c3a1426384c616ac2dc825513f516e62d58e6f04d6332a2d5c26d04de095c66245a1804a005c065444b889634ea2cfc2ad1c65167628184c482a3053c0a845998582161e0258d528b0b157404c84e48ac7029c272455d801e157c2ae8db68abf003c6d2455d84a23622272c4e50b4236241338ca489cb) (q (ReplayFast.packedGroup 6 0xfee15782b51a150f0e32d865f1c910f0675c836d95fa1d240f2402f805e2f4a1b2c2970f6e079440c8eab00020cd47b68af8852f39146078e4282a70abc18340b590d602d40a9874306ca3a1c7458e8d0e1e0a5c6d681190667343c82c8ba8852f11bc7038e8b1d1a3a1c3878693052e093c435836d07823fcc199805309e63a1421a8a3887833a2c3498b0d05be205c71b436d9d163a34743870f1a1e04141b6436582a61d0c05a886b189a0d947618c47021e06a405f895e86cb31340a98743016a21ac586836503521ff41e08e211c3a1a4c10a8df1055e0b1c51088171a110f06586886b016a054c3a18c4d06ca06a43fe846f006e09a4760810f078202f410a8e4b00c22adc15780451026288475c87c720b601e4523842709aa104462d8a4e8783054c43580b50e8631341b281a904d23b04087895e86db30cc82c899c86cb11bc12780bf12be043c70e8ec10d260a5a0a9c15310d6310c586886b016a054c2378e071d163a34349870d052e093c2458e850c7600dc04c83d31f6e35441b288070f7630041ff4365a04a18fc1a88e8f0f7a39f214bc63b14d611520a9c0b510d6123c240848b08de054c14b81a906ca311c1b68e1f1c361734684436d84d230cc76385cd1d710a5e435848f0902122c237824f017e0a5c7648e231d7610e42b24153989a02d4435848f0902122c237859b0352311c1b281531a12040c15a82151be2079e7c08ab682a706a4435848b08de00dc1348c331d72017c0818641042a392c55b81e7101a204c42c87c707fe01dc297815302ba359a1b2c1a9188e2d3462684cb161a21ac04c811d06ca301471086050d2637c440b85bb094e0cca1b2c1a9188e2d346268b0d10d6026401b8269183a307c60d8eb90c8218147258ab70b762034253885907f610b421b8333156e204442882af019e06a4435809905c6205c4bd869108c61b6c1258f9f06da21bc1e183c102d20d943ed460595e229cc54f818d1f11166e62680b510d6123c240848b08de2c3404c824f017e0a5c7668e230c7611543ff880910021ab43df88250c021acc348859b042a39322cdcc23184a01840fc8c5105423acc1c3824c852f093c6268b0d10d602642cd8c07180a388470d86930c721acc45587bf0d5a20a455b8ae9066a37c468482971c31166e1278c4d161a21ac04c803707121ffc40488010d5a1efc4128ab715d20cd461483fd183a30847258eb1052f2a7c16f8387036b06d414b43fd8c762c4a05ac86b161a1c4405a81a907fa166c3fe8e871c0e3a2c7468e89087600dc31d870b1146229c42c87c7120a3a140298d2b01f61f6403c8c0900be181468747fd8b36311c3fe8e211c3e3874349862f0cb610ec58188a10d5a221455b8c090c0a342415a84a90dc11ff601b82691d823b1c087843b0c6a2c0c3ec88a718121f1c554860518650ff64358c3703522c344358c4707fa387c6178d090b9a386c02987fd1a550ff60d4886b161a09a476383fd1a36173475c8053188a34aa2e6c4390b990ff631a8269006e047469580531d7210e458188a310b230041fe40b58e22093c4d98c4d016a25bc7668ec31c4618ec0878bff806e1d7a4b7cc4d049e25bc7108e1f1c3a18bc087843b1606221c414830c92df3134127896f1d823b1c21d863509622104581496f849e25ba54fc2df1f2d02d6388824f136601cc7ca80b49367381c7458e8d132625ba05ac24f0e221cfc4358c4d136602d468e81031ba204b44af40b5989a02d47108d1b1d8e2ba454f84b0816b31345ff8e1f1a122ba4412888b01692ffe6268455100220945748bfe9367093c388886b13663b2471188fd1d7610e44868c018a5e05da4d9cc4d049e1c4439f886b180226cc76386350cb612c4404888716060b3421384391d9e194475c4c0190d63134388873f161a37c416f8c4f144126ce435811d049e2c3431d8455101220044438825066a26cc2138b031b9a30047574711961a21ac04c87110e86305c64b8ca11d0e3a2c746870f185932864358711182e325c0d480610e8631346238ab710261f1c65582690d2638741638ca11a1132ae7608e21021e00dc03c8427086a01ec75c4ca1855e06a45868693102e288264bc86b049e32047438e071d163a34387896e990301846268c811d9a3b0c711810f006e115440387bb0f8e241403c8ebb084e01ea640cab7055e2034356880110460c240878e1d08aa3b0260bcc17042a38da616c0cb1482014c2398e84982f30b4626824f1902085460b4c87821e040c68b4c81989a21ac3888743042a391c087895f18ab04646c94c49824e30443714c479d9a09a471147118e2231543718c36902f197c15082e31612205c4bd485383ae1e4c2a746e3988e06a41348c488b7706a45868c811d9a2adc15785bb102a1a4442982490dc60b8c3cc897a990309a47118c7b8d2616ea62ac061024e2c341278c111c0e3a3401b83890ffe1ab457e8af91a1e0b147418c011b5930461278c7b0e4a093c63d8c551902347471182ad182200dc54f838899032adc40686ad1002208c22a8ae91a1131ee7668e21156e00dc3a4838898ab093c62a8e2318bf2adc1578f6e98ab093c586803707121ffc40086ad104a2adc6288eb318023742628c2ab060d1c463888c2d83520854604cc2d1be11c461278c09042a38dc7258e4d0e22305a604cc09042a) (ReplayFast.packedGroup 6 0x2f244c587bb0e8e142c3dfcae502ed1eee39b878998b605da217c1d700da10ba3b9c6610e023bec771476d883238ca3a4c3c9082d1c461e68aee8e1f1c943978ec08e171c943958ec682db37346c98a2f1a05020e35282e709721b84383816d010617a43338e5b1dc91b7e36f8eb68dc30b9c79746df9a2a28bc72246db99ca03fc68a46b18bd21dca356c27f13151a9e31d88708ce323c40bb442f8de201fc37586e71db210bc19d406f8de201fc37586e70bce2b9c76c8aa70a5601ba32fc07f03a628cc4f8865181ea3f0420b459f8b3e34341518d0a8c7f34646868d1b1a161a54317881e8adb0d8c2b6460581fe0ab465f459f854e167a2ffcc35054e31722f2c10f0212339a2e6c34b071a17146028bed06ba309a2ddcd091a220d4467d45a9990e31bc0838c3481b3036468145a59592387a2cdcdf11a12387c3c58e248adb19740fb42178d4a19ac52f4001842e3a2c746870d000229522b2c0171e650006000821f0e7d14ee32f86de89e71db42b689688387081c10e81b513520b1c04f84d107be0f340e18aee89a3074c77c87a5107e07b42a744cd8f5a2a6a254c03300f110b667682af197d085e216821688c719c4809445b813e2a7a1fdc3fb1c9a0ab468e44378b661e4c353845b0aa510b610f800087fb30ac0868008865f04246768ceb18f632fa163c32f185603fc61a40698bca027c25d82e3058e01a429d857e866b042467242638536098a199d0a518550cbe081810919190b1e2f282e3096e0e1c84a423590922bb210bc73f189a29520f8c9a3134e1eb44d541b5979a2bdc5e7415798ba31d462c82a3060e209c411889f1e7e08d206cc1031895033662e8c730f8630d205ac78905520a9c68e40419cda31c476384191a3100be03687a4800709a47634001816a00047458e8d18c21c34001824f008203343a18e87005e0cca066c24f10d6215c586404190d6011c5868d2b024a36b2001c0011d163a343868e070c761a4c05a8c6110d606a400184c30e863a1c066846f017e1acc457891703ca20647428041090a12546a8833310d6011c745870d18263054586809903ae01940da89f91d0617143cc806d14ad03367458e8d0e1a1a4c703886b0b8e343c1638e37019a085c74440cd9d163a34386863b0cb60ff474280cd11460b343858e8f084e1942066ce8b1d1a1c3431d888b03e1000e43580b5000231840238e8b1d1a1c343498e07161a026409480c50c7611bc24586b30b4a3a12000c0b510d62c3462680cd0e86000c06c8001188e055c70e802f20b22ea468441578002311c586886b016a03343a1800301b231341348ec1005e41645d48c32805f093c466886a800321ac58680b5019a1d0c00180d9008e11bc62681a9017e257c0008e211c4638740838d0900ca089c70f808b084e1342000c0cd0e863134001886b035202fc4af8b0d016a036402380011d86041c6e88d1d115201947598213044e3934764808b05560cba000c0cd0e863134001886b035202fc4af8b0d016a0364237802f066a18ec58988ab115e1ab448b88190002055c1098d0b020e391a19acec1020e346a017c86b035202fc023846f161a02640eb802f155610dc1098227090a12540da83351c963b1c1578ac7084e3f0a19ac63b162622ac45787bf0d5a245c4148819066a00040ab8e42836b0e1c0da40d988de313404c8c5318de31cc63a8411177a18ec6b081a918b21efc05f882912be0cd40838c6b189630d40d88a9e800702d4586886b0006093c2168411024a35fc1348dce8007033462680b510d62c340018e211c4638746298693157e045c68482c7042637c2001c0cd0e863134435800308c603647668ec31a3a12a40928dd08953041c4cb84731d7627747648a2f0426393206cc0cd0006118c3a18c4d095203ec52080891472084c11383fb07860c244138823113e221406c8e4b15f6346a06cc3fb0d26036426686e0895321ac02385a881b318ec1fd8e471a2e018c3db81e510323ad402089dd01b1118e2e3886a865f109c56340d99d7e391c6b18a43065e1e0c7624003819a313405a8c6f18e631d42318c35056a041c2548309104e208c48b87d11032000400180d888c702d443584630232312a231c0b5189a03346378c7318ea04f462c886b042a31c41fe85ff18d90ff62198afe827b18ec34982af0f6e20640008af9101a222c35840cd989a21ac066846f091604f47668e23188e3aec31d81e507833cb4404413d90d602d4586813d049e0f0442b8c528783093c4358b0d04d2215c639413d90d603342478481091611bc62680b5161a02640d480bf027a301c6028e2118a6386c34986390d661efc41483351c320e1c0da8d09056a0c1a0dac2e3036a3c1209ec0cd10d6122c2378c4d016a2c3409e8153086e084c1fe8d1b0782392a21bc21307fa392c75c82af03ca288440082e3104a0cd475843fd87fa22ac45786ad122e079440c8e450002055e1578af882a711bc435848b027a089c39f413d98e631b42d283fc819b02d4586886b0132033463a804702520312066c0b510d6033409681291895033662680b5161a21ac04c842d049e0314018804f008e014c6298c73187a31b41c4863b100a202440087df0f7e221c41283fd066a31ac0a98c59019a31941a8813d02ae0fdc385821518e110b60d48d2b008e1046629826918e5))) (q (q (ReplayFast.packedGroup 6 0x1c2406280c308de093c1e08a6c90a300dc540415398a61d0c0a98c74909321ac02980c11821210612780c28e1b1c34746481f829e27d240cc33b164112a603084a88f7f1efc5774817879e03d20f8c81714a602ac0f84811902206a240bcb9f17361eb45d1481187ce09d2404c5b31eed201e65f8c590216391a3f3ce4b1c923c8c72741b58fce06d2402c01901891ff63ae81a88d6b19b44ed824481af2fec69186b501ad1f9e3f39063178d1f9e3d587b11795035e69180d68fbf26b43d889a48f7f2bcc3d88aea8f7725dc3d889728ebb0f9c4e646e98d622292342c06b09710af634282bc837f31740df8c7484bb388c12e8e708db31a1475b82bd887631b215cc2bd05711a16219843518e1078e0f18ec68ca3350476546498cba076a15ec2bd1a160adc68642bd85860af471942b99a26390c15c8e668137026c76045f199da32fc15d8cc482c304141f081608593388c68482c91c31145e6768cb11856196c0ed45138cba18d433b884114cd144677c89ca857f1e8483f9080853b3be484087a483c7387c12e8e6c83b718d45ac84b0837f0aec62c41619222364a082c161020a393415b8e7082c3399c75982bb1c85041616282bf1c65035e2a787a481ab0a740ed40b19c8e31640828d0a813739ac12e8e1c80df01444ec80c9018a395412780950d2a226c687400180de05847458649043e02c404d806f02c23a2c00086491dee198477180f71d1e300c52c8a4d0eba05e204dc06f02c23a2c32480010cc2026c58686a500de02c40b08e8b0be6035406b807f0e0a0b941d386450c8e300c7428fb514aa144c4a340d780de02c40b08e8b0a023a1c3918a5481ab01bc0b08e8b01621efc475409b80de295452c87ab14b5018e15082e100c638da037c00103c61bcc37380b10d0a1d1c27f807f0a16144428b81611d1617cc36c80d71e8a3b64742806f19a6098c23b8651147a28744ad80d51a1d01be288850b1e8a3a1437584ff00fe2a9c37985171826305402889d9018a06fc04a809b117217c4433806f08e11b6637586f3161a21ac04c80c50026011c101822883c702c434287470a1613fc288851702c23a2c00086d91e8a3a14522847719a61eec37481e28f77288c02886ad100e0312342c00102c202c43dd873718b63a1c34682211e863184742843514751926744871d14a9018e0318a42896b12d474140b18c9205840588e8b14aa1c7410f8e888c93000458686a502c221ac0588e8b0be62c8c52a871d0e463a2474386610c920b9437f83e900fe106c09686130d0a1472324c0010162028459144b587be36b2234ce83056e1ff2095c71d1d1103f607e8cd281af19243298e891d1e1e0c52c40b1800220140008b230de21b9c095816118263a2c60a85f314461f9c669826303de197c68780d71d121d1c05888090caa07b432982491d1e11a43ef84b490131bc403f86eb0dce3b645538413049a0dcc01280a30682171446b85d98bae1d9a058c6e70de2197c68780d71d1218bc0478519084e176432a81ed1d0a285405845d98de201fc37586e71826305476c8aa70676104c59d820f049a283c2ec802508ee0d04742854311ad035e378807f0dce1a2439b8cc31db23a1c59d810112ae035c4ae47e7843e1d1c40482070fcd20263568809040e11c2404c0510de201fc7978ff3079e07b419d4807803a0254238866b040504ae000812b100b1bcc591412b80022c34352886b0be6111459186f108260f2403f812b1db11ff61038e368fcf1ab408e84708fbf1e0c57980d517651dce0828d0e8deb0d446a846d9961a21ac10b8099156208a22f9c1d303ae2c322d8cdcf1b9211cc6e54445961a1a944a2420f814a1b645c54161841e058452a821f0e15083e0b08001041e1bd437986e91646078e2f18207043e08740bb87470a4e174c2ca8aa10a22142c1fa81ed154a078c731420f82c200041078263088a07bc5e48b2283df0c9c35288f3043e08740bb87470a1e3d140f783df0792105c09841ef80da074c19d87a30ca607b40f7856f098b15445c48246888b000410782630d4a058426285e3043e05dc3a385270ba616541fa8aa109fe144428581ed1f1a11140f1cff503c50ff62f283fc898b000410782630d4a058459186f10cbe08741638962841f058400086ad041e288c103821f0b3e04743a3420f800205843568051041e2c8c37386f1040e087c3a3806d1446167c7f98f2f117a07b44be8b3a841f058410f81770e8e144428588e6837f178c2f9850b0fcd058610787730bce000458686a503ae21ac05086fd0dfe0b94173841b07d201b430981770f4615bc2be8161025a1c3c52a41618a4e21a40b081bf0392316c2e9904115c90586434824f0b6a245450b8161187502864358b0d01321a944a2898b0792104c3c783e90ade15e4333877b02ee3c3c050812d017604645c484c50b622452050c56f014225a457240a18cce15cc2be878f0bce072453b84d7014231f42eb89b8841f1dcc0008b0d0d4a075c43586f30de2251403f83c9067604ae09583e88227175c089412b882615bc1e481770d1204ac3e88c63041e239a3e8c78f14ee072458e83928ee7000458686a510d62c8c3e88a550e161c3c330812715aa1dcc3edcc0302ed1f4659180010f7721ac58680990f760b941f48177038e316c2ca85d30a16101a3ddcb0d10d6) (ReplayFast.packedGroup 6 0x1b405085c50dfe30ec4f245899c0e1bec74245358902175c2938b0d013206d42f3806d0f421e9469185c50ade0f3c5dc854c88cf175c586859f08ce198407b87b7093611947f585a9135103de20080f688cf167c2eb84b508ce126c2d380f70cc606d4242c06d0f41119e2df8465036a26a43d283cf079a03d42d4405b961a03341278099018a005c029804f086e119c28f851b00b6165c2d98551036a23ec3d088df0141119e02780530b3e1edc1c4813c886f184c322882e871319843478a2900b606d42bc85b30f460f34050413d990231d4639813d18a5033604c80c901863edc2eb805300b63fe42a940418ffa01040668129055b089c3a340cd8ffa010411387470e7e08740238709161a026442b84d302ee05e4558824f0bae141c245808b0c6e007c02185530f7a1bd42dd82ad060e209c48b889f07121692020c7fd008211bc06687470452143c245805102ee0f04127827f0e12180400343c180a20f4c0ac88f0819b087c066438b9d163a1c742878514550cce04c827f206507d67668ebb1ce218e41518695060e1f2c3594153821e0cca066c6890d06010438487fd0be62c3404c817702f2149c2eb80cd01f602fc05e850f03521a043a189b508222d3442986a5054216f41728061049625ec5c4815302360e2c37a830b104e227c0fa83631d42384a0a9c5d70936154c3a88466819b05dc2eb85270a5e2c34344846f0e1201a412780c10782033439b812702a6317c75d86fb1c45033658685f30d121a0c3a186a5086e0fbc24280cd164216a4173841715b21c1c1c3882114ee0fa2066c6890be6330c06643c18782318221bcb0d0e861a9477a87b7093601fc2df80cd16421c1c17385a8819b17cc4398871067501a604c80c31f6e014c2a98ff50f6a1d943a88d3d049629e41f440418e121ff403487470452276421780fb064e04747a2847111520c2c02088271046227c79f81cd019910be4ec805101920314127809500dd01a610f806886cb16242dc407b99861e82034c7fd161a0264034807b0e6e192412780bb0a6901ee03480fb0ffa05e458680990d1a01ec38480010e861a941b2842f049e02ec1868727104e046448b8f3507d21c2c030881110dd10be58686a5013206a448c898b1a7a104402182a100c20c2c41387c500ee32ac0a7863b1a7d0d964818785170d01a63fe817902ee2c3404c868d00f61a2438487f90192031400b801b009e10bc39b851906ca0f7c034834b070a0d02034c5271fea1ed447d87a1164201a406c4365886e21241b244379d1631847468e8300c21a4a217c24f0ffa05e40bb8b0d01321a2434185f30e861edc3ea85df085e154c1a58b21086e16d447c8341187222ac58d45df9fea1ef42ef85a91349177e17384170bbe39a23eac7fd049e1edc3a1817902ee2c3434486830be6229c217855306962c8421b85b511f20d0461c87d511573bcc155810f1d59229e3a18b0d1fea23ec3de88a71642104c4398444914f16a42fc82e7082e25fc82148a5843e04aa051c5c5070e028c7784333854639aa01fc8a506661b7c186803f104e20943e286d1114e12a421c8ec721123462453cc71145a30d2199c33304de02bc7638d1b1d720ab449948a599d233ac61588a719c922862168f8118562adc676489b81fe340a442c21f10d511ce030853a801331cc62e8c6d00121a5431c84730d65219e3db830d104e245c79a87c50e160184655881188aa38744828e1a8e4f0c9c03d80fb0e1214d439b87b7061a209c48b87c50e16018465584551a12387470d84730e4d1c2e3858c528f6f3a2c7038c611d0e3a1421a8afe8a6b1d0c29a88670f6e314a29ace070a6a3182324c1a90822219c61b87428c030a4c0fc82a105560a8c32441f980c20c1c4138825113e222c0e681f90c023b1a149ce8b1caa3a24742862f0d2a2eda037c051000e11c431f8e8b1a1e3954744806f0c5e0a4c34a8f7e8c7f226c020406f80de3a2a181c041060618fa037c06f0cba3a22003cc6118e631741518307104e208c412889f1e7e222c0668b25012a001c06281f908de18023b9c7731d0d1bd673e86f51c0d1ede3848737024e31d463682af0f6e079206cc0d91b5910462088c608a4710e480785228ffb0c943fe888504320c6440848858632026406b81b48ffb086418c87fc8e1f198425e8f0e8e17079463646ad855a3dbc564459f8e1e251c74544718b3e11c217fc3fb137504ae385812b1d15076e3a382a30556076c17f81090c921ab444288a519c519262cf8d9d1142399a17fc2ad05461d1c7798c5d186a228444241db85560bfc3a38709161a1924352888508f622843838ef31c323abc32c81da8d4f222c77446498d4e040c6848d191a3609a432446a798e6314c63886a7186922a67458c611d123a14453c62f087200e43ec44ab90d6111409684aa914b098c163847b1435228623d868691373dbc0e6488581b20fa437083c7082d214671b8e4b181221446f844b59d163184746806109690d966398c53082231d4779836490e30f24222470d989a1c3474544b58d2612d2437c0fb01321c241ef8d3d1632093c6558ad30619219e43587430a1e312231dc269006e18ec536875f1002043c4128c511d5914d6745863b1d1a1d0c287811d0196343c127853515f91a4e3498799058a14ea1e0ce8b1c0e18ec4358b0d0132)) (q (ReplayFast.packedGroup 6 0x2d605a88be819b0f3401740cb810606d2059c9a10391020e05980830ffa00041038b0d05c208543a385030956085a059c001040e0004041866b0ffa21ac58682e115b6111410a874702ee149c10187f909ee12042478217070e104c047c7d107d1020e3fe873f042a0002037ce0718c23a1459680419d0a10e4744403f8bfe3182019c5a90ee63182003c013217500063fe803f10d6087400387fd007e22147248e4b1c6e32fc137886b04c61c940008c59021205dc0bc830d104e209479a87c50da241f472280331a1601043f385491a8e053c6c9895300fa048c21d8e4680831d1c39f847b01060b9c352865f164100ce019810904de421c5548427008100fe01f80b300de023a059c227011f00fc0038e4b0ffa38dc3928c59016608a472481770a5e023c066827f18aa032a066c33d0fcd023e392808f1c8e043c4d440b3800e00fc3fe821f18b2392c71b8725161a37c44288c0908aa040c08788011b26342c723882507be23f4183829705421c3c726403f800e1ff401f8047044e1d1c094821d0165032e71b8e3304ae342c23887690f8502ce5868df1181202640bb80c50a5e11bc24586fb1c8900fe0038e4b0ffa38dc3928c59007e08a4724874702ee14bc047811d0a1e342c4ec876c811f18bc02883331c66095c34a84191a16025447e80c51c8a11bc01c885b127d00fe00387fd043e31647258e370e4a37c44288c0901f6040c0878d0b1b26391c0e488fd03621cdc01f40838a1e0c9c7a2404188de11dc7a28e44807f0a5c72640078ffa001c435821d01061ff40038263008204ac059803f011e032c09183e9036a03041e482af082e3742065c7fd000e020c02080b3007e023c0bc812b10d6098c000813907be032c1738a33082e07ac0da8a0515de1e3c0a782ab1712357a065c7fd0082020c003813907be02cc01f8263013e21ac26184d10369023e095886b01fa098a01fc7fd000e020c02080b302f204ac07d886b04c600042f98133026203341ef846f09f2023c03f803f0caa2b44127830d104e227c06586a5083619648428c351a260aac0fc40cb85f220fc1fd8234816704ac07d886b04c600043a3873f0a1e140c35280cd0196048c1738a3303de093c383830d0cb23c64413823b1b9a0b346e940838ffa001c43588a50ffa001c435821d0166020c3fe800710d6098c0bb80fd027a26a42eb83fd20ca2d441ef81b5038601b43d1877d15a904f63fe800704c621ac04180b301fa04f41f481c913520ff428d8ad7094e03b4197851103e230aa09ec3df16a226a207ecb6102f2000425a8dad1466105c1ef81eb1d060d8c73e838d171235440a78a048167020c3fe800710d6087400489a8810701043fe800710d6098c3a3873f0d4a020c27b80b309a61b8417384170972426c32f83c705b605e459087071636186c78c8ef3068a03f40ed8109044903f66a88e8f06aa39f2059c7fd000e21ac10e80410ffa1d1c04184f700fe11bc003886b000217cc0048179011e00fc32a8ad1049e20641ef816c811f00244358c611d12334c4548d0f0cba00cc568808f049e02cc3e7823b0f8a0b3448e8e8f029e07f46a840838ffa001c13180410e7e1a943a3886b01fa11ec17385190cbe05dc2cb808281fb01043fe800710d6000410e80cd8012032c01f8f4515a2109c127830d104e08ec3e281e7095232345178ce881973a2c6308e8919a622a431780331e8a109c3ec40418ffa001c4424009858e03f2003c041000e0024037c7fd025601cc000817900b7029c43c8a048013089c003c0410ffa001c02d812b001204b408e83e9027a1ff40038009025a0fa408e805b045204ac02089d908e20302004c7fd00b605dc11480510256001c0208009017e23c42eb8f85067a2b4476d84eb036a183c1e5887b0ade1e843d1870505de01ba004c7fd00b605dc114812b000e03ec02089d90196093c05b81ed00123f3c213859708ba1fa420f8153061a209c11d81e718be0c0c066811907d20bbc0da83cf01f1079e6398c710c5e2af20a9ce8b18c23a247438e550c5e423435388a2801301043fe805b025608a4065824f13b2001c07d88a9061a2094445800902a60fa408c84710c7d054e1ef85b1174103367648ec3211a3b32065c9d900a21ff47cd806f08e20bc4577405b800e01043fe805b025a04741f4821f019a1c34065813d817e01ba065c12d07d2087c066870d02f2049c07d80cb049e36b41868c11104e245c38540cd961a198417284ab059d032e58680990b42078469e861f068a1b8c37a405b843e016a037c1b501820f241e68b4508e1016e00380fb00821ff42f98b0d02ee05e402d80bf0bae06d4036837101ee126c1f985ad157224e45c1856f0225016e2cf85f300b6093c43383ef0c8e3f3c213806f027a06d405083cd074d01be7458e0718c200dc22a80611665016e58680990b3e06a42d089190196104421b805300c20e241c58c47055e079a003c0410ffa016c0958229085e0144199817708de0f04127806f000e0334245829318be07e40fa82a105460aac25e8d9d0d0e399a066c46f02560334200815303f20a8c73689351cd5054e7458e891d0e3954317908d0d2a3ec2066c46f02560a4c0fc81531351016e10f805a81831c440da405b80821ff4586817702f2149c066824f00b6175c0608467024e120429a81b50bce) (ReplayFast.packedGroup 6 0x337c00b834081fb2c84033800107d203f40fc809f05c63c7c1e38f0483f3226c6d640fd81fa334c21682e3163503ae192800504521d1400080670d3e1b3c309864b01d604bc0fc421b9d0a099c70d41f983f205e2075c325000a1d1426580ea8223334c65f878b191903ae0d4800500ce08a4075898900021a7c367864b0e2a1e0c3098073164205e450381f907be01140678531196204441ae886c83f30fa469e8015004a0d140ac834a83eb334c65f8cb119d210b456341f18fea3232052c4b70149001610f8227000907be70381611a1e3a1401e81e520de421a085c10d01fe345a022c2f9008a2c6a07eccd319da32fc2368c8c81d7026477540e3980a304c1338be2800b00140da404587f60372002c0010c86019c38487390e761a0c346852902ee05e4022824f050e1b0c0348b2102720f7c0e0800516363bcc06e80e31c9a0acc72140e398be0aac75940dd9c6e3a341628e82800b04cc03480fd049e14bc1508fc501d6038c002842501ba0c2c4138917113e3cd4085840f11a2005c1a0816f06961dfc29f857f181a30945848bd482171c2c2f0810b08ea10d41fc410b9c8a2c2475d40dd9c6e381c7468c611d062c240308799101a14ec400860314cd01a60f780691d0e1794637406982160434630404580ce075c000869f098605dc38481a90d9e11bc03480fb03e22cfc09c813301fa0f7c04f867f02f6214c15081f5008a102c06e848283eb0c2c13388271be2388c7c98c52808b011471b41f195462d8c5b983ed02320be2034c00100ce1a7c0eb84c30d9e175c23781a91642070c1f4867f0f2629dc0348b3f100e138c24182a103de01140868b68808b381c7468c611d0e0114742406980021a7c36785d700d107be66985e51855070e34f8b731a7a027c004412383ea048a0b0ce8508ea3a1a03dc4391d7d019e03d821d00cd055e0558a5482473a343898e8880f705840338001057e055c3cb81f903ea01ec07d8189038607ba03dc2bf02c2055c3cb81f903ea01ec033800103e2062410d81230f7d07e671b8e551d1a318474487130d2d07d638d872b1d9107be15480fc8387070c38d8e7104aa33b20dfc0610c0d055e03d81b4824706fc08481058fbe26a203dc067043a019c0e981230002193c03d8a7502c21e5c38482bf0e8a143c0c4829704fd01ee033821d03de048c0b087970e12086c0fa807b0212317412a815680f7058438481230f2e07c4000806703de01ec0fa82c70e8a25e40e1810503520f3c0cd81f8858f11c4004897880f707bc0b081230002019c39c84c300f507be000818900cd048e384816100ce048c07d81ef057e1d1408e81210a2a143c7a280fd058e070c154c30d02ae209c44f82a91c9a39c476482a303990b1e71b8e551d1a3184744804108bd0afe10f80668553299439641c383860c2c413889f0e4209543b8412380ce087409141b181522c8a091c2a902c22c8409181b1163617c408481be83630584590812305e60f7c5a84123824636b40d88b1a85770ff46308cd302163a1a154c1610002019c14880511fe607ba14bc6bb05273b64242427f843607d40d486cf03860954348827e80f71e5c384864f03a6088403d81f50d221aec0d481c30436095413fce331ce211cc62e421b99da32fc6628697185507d60fa8e3683f3193c0e986c30d763b640fc87a109762a9c20e8518842f010463041c3824617c412a827e81fb334c4508cbe80cf05840e181f1005e019c10d87be80cf05845878067038600bc1f483cf1a462b3c2f3800114ea085c07e850f0d72121c05c84990e8a01ec03685c50056064a07ec1c301fa00be1ef802e81fb05840008b0f00ce085c384817901fa096a10bc96d0c8604a43a241c3838606d2002ce871c8e3b0c002871b18bd070e0338161161e07bc08c81c3042d09fe71982af1ce1085e0b08b0f00ce07bc08c82171636086e10d812284df351c1578d6884b72c3c367861f0f6a08d648c85a1105d085e0b08b0f00ce07bc08c83e9078a05e4000811712da1c2410b80fd849e03f210bc6cf1232168430f87b506920d2a0f7c47105ea2c6a0e1c8ef027f1bb40d4406780ce070c0b08b0f000207c40f7848709221efc2388105012a0f3c09f41ef82c2070c0f88067161e1efc2388105012a0f3c3e641e78f7625d2058c5c70451019e0b081c300022c3c03386b90d7e1b0c2488745098607ba033c1610386000458780b103ce171c3a280470992032435d86c100ce111c0fc8027156107e676c846280cf14640458a1300ce25f429b41e7844e02c60b081c303e200043848797161e08a44b68739098602c404a80c90d76079a058c47112f202c42d481f59caa3a3434b8c6083e30f3417941ef93a601ea0f3c80500f73b6403d41c3836a05840e18b1b020a048c1ef821a8387058400082f303861b0c0d481db87be1bb20e1c161161e1c24064824f01fa06c61ef82f281fb36b46e88d931afe367462f80fd189618d41138dcc82c30c9418881610f7d054e1f0812a827b387c674825b1cd904ae4cc8c9e824738dc72a82bb1d1903f61548307104e208c48b8f3f1599032e16e8a2681431d3466740838d6a0afa000c0fd0ffa2c340418001019605e4036812301422c3403681231a461e844a286a90cda1dec308820305b61d941a5412385c20f343d2410396a236b207ec2070001)))) (q (q (q (ReplayFast.packedGroup 6 0x4a61e48b8881df0874077409d808a00140008699008e04a427c87050cce104c23f848d0922179c0bb8527025e0fa43cf8b970b8a2c3c1e7821d0262027407c801f032504be1ef8556825300040028045008e03f40908229025e0214094817907d22c3c1e48ef1004a0d040ac8d5902a72a341a541218d32193c36340fd8d3219844258705097a3bf43dc40ef8d960624238800903cd011e1888001000a01141e686ff0dfa05841f480fd02a601340bc817704522d845028073008e175c07789a90242029c43c8a5482432c3c173806681df0f3437f86fd02c21a64077806d13be1e8c7ed841a808f08a4039804d140a1a6436686c71742093c32680471352048429287e5112242845e24047809a03ec0778125008d054e1e686ff00fe190c1d3810b82f23c6c81c882c81fb01141e683e90002001437f810b01fa1234097851d08a6054a0b0c69903a6193c20d415380fe0f340bb8fd91ea23c6c1d340fd8002001402283cd0dfe03f403f896d08f20e9a085c001000a01141e683e90dfe1a64363851b025e25b207ec6ff00fe1a64321814d0f720e9c2488e3481df0b9c08b8b0e81d7212c260859702f9038e026804781fa011a058ce471cd60adc756409182a60ae2040c0e31b9a1cac6d6404d809a1cbc3948e88809b3a1c3958ebe808b06d400080450d82093c00287330e621cd434c80eb0162020407d804d0502087409c83df01de024458d810b1c660a94721410b85460aac73340918e120c34413889f04760a84377810b02c205b47198e4718b20244531843b176105b60e6865d18d607dc166836318ee07a463241619cda39246388091037e298a085ccbf19d2073461540ef9d123a1c72a8c61087611a40b6404d810203ec0008005008a03ac05886c3049e1ccc39887350e1208a4044811f02ee013429780ef061a209c48b810b022224046bf41119c3e079475b410b9962079467240ef81ba1622040c001000a1cd402280eb01621ccc5908069043a03ac00080050e6601140588735164201a403286c3049e1cc4384829505ce105c04f8b1b01de0f1c59180810202043472382ab1d59040665f82ab19c502066698e83010202ac82f8ba681631b0c3988735052202c2075c001008a1b0c12780050e661cc439a870901d6019c590804702660224026821d01fb07bc18686df104e245c0f28df11c3e1fd4684406780ce042c08040eb8002011412780050e621cd4384828708e22c6c17883df01c737346818dad0d5a364a040c0fd19a5018e6fb8e6d0c6a2ffa022c00102c2161c022404799a632fc0f88ce8808b05840d48001000a1ccc39887350e121a640238b47167e038c0eb8a33018205dc0758085010204d41ef80450c963fd454687510d9e175c8049060808b011408880631c6e343c74182c3163503ae00080050e6a1cc40bb81a9008e2d1c51981610e661c2434c81b10bae070c2d68249093a100407541c380021afc002873503522d1c51980e3167e1ccc39887090d321bbc17283e900c63dc40f48a7920c1018e4c48b47008a1c5408887830c62018c68741b1964206a4367864b03620112023c00500021cd40b081a903ea000400281770d3205840e18047018603ac0d389be83eb04941f48b730dd9070e36786130c9608d40bc41618352000400287330e621cd4384869902c2193c0c482bb0d9e11bc5908177206a3e0c568852f0bae10545198031093a3c6425f87070542070c3c281f5057a39ac12a8ce683eb39b412a8ce8838705b41858827113e3cd41fc8c6d1c8a073475b416d9c6e334c74482d718c1058600080050e6a1cc411440dd82c2334a022c045131103061f883f313f5019e06e8c8c800b000403380051a46030478f83cd0f4e1e942b785b302ee1ddc7ec81c2818307d40338001000a05b40eb84c905fe07e40918aef01820be20fcc643107e0f343df41f580ce000434f800502da348c0fa86c103f2070c78f807f203215bc3bb817683f30004033869f000a05b469181f50d82075c264829283eb19fc1e6824683871a7c0eb8ed9107e41fc73f41019a1e0404743416d800a0004033869f04f6348c188824682432f0c50185c909ce3e1a002c00503690446133859a81bb334c0838ce6808b044438a4005800a0004033869f008a193c14080dd0e8a12bc00280dd0e8a0004033869f008a0a0432786cf091a11fc248907116420874140864f0d3e040c0e181770cfe397c2498a7707ea154c7fa8a1e81bb0864022c0050002019c34f81d701ba1afc36181a9064a1d14838850f0a0e13dc248847f091a01fc59f822902ee03ac69e8e3f07d2011453b806518ce3eb478c855281d7007478940dd8e12001400083250e8a08a4075824f01ba03ec28a812f024201340b68e371c0e3a34687836d1d0903f671b8e070a263a2206ec00101d6019c143824f064a001411487450e122c840bb817901fa0f7c022809f00ca07d406e81f901e62c6c27e8fad164609bc055881e83f3027c293824f03ae0a8411c81f906860d043128755002e3f0c0e4844708a61ac20fcc307104e245c0fc89011be238642b68e1283f33b247248eaf1d3e0f0c1b181f681bb0114032824f1c6e381c7468e8901ba21fc2898b1b084e1e0c11c8fad01163a3c2b286f483eb0114032824f19a633b465f842d03ea338c1e181f71636109c1b182390116) (ReplayFast.packedGroup 6 0x10e12780fb061a209c3e280431636080c02d8f19106e347a021c52701f608047e2842506820d2c04885bb0efe14fc02f857f00ee053c5f74037806e00e4042882705920c3410b890c807b18cc33e86770872196c63a403799ca386c75b803d1d090046033859d000a00043998213026604dc0088037040e1ccc33581d502f20f7c10180870fe60cec78e40378002019c3998005042604cc00881370e6219ac2ce80fb049e1b040008b63000a084c103870903aa0f7c101833b00ba01c416d8b1b109a010c3ce8be9010201ba008c00100ce1ccc00282130266081c398866b0d32167438481d5054207fc37982e105d605e40bb852f0a4e2c8c00881a913621be404386cf092e1b640d480fb0c561b3c23780b9017a225401b874f0eae022403181dd00fa209c1858e8f06a639f203ec23b1e6a19f41fc87831d79018e70d8e250f06148a01bc46f16a615140a48c3b0862024470d8d3f029e20f2008c1770a5e05e40ff82a1042604cc103859d0e1203ec0ea824f0d821b0c46a80bb190a02dc09d8085109a3c942bc84270022245c3e2807d0e9e1d5c04480371d1212c470340378612208c79f8063011e00dc2588aa91a31023e6848e191c260dd483b408998a631dc1a98c6480fb093c0bc81ff03aa01f40058c388023206c41383091d12381c6878e5518c23a0c0e58037012612c402f8b070ffe182c008407d8426081c48b87c5011207a40fe85bb011e024403e84b10b9d02466298c3d06a23192047ce1f18e200dc58840898476245c3ac89830ca219f43c18e25096231da042c039104e0c246878c6100be01ba01cc9171e6a1c2c08884b11c3600e449f40818c821d7a03dcd19054e39b201ec03d1281019e0028001036a019c10a82130246033457780b516c600bc0984067800a00040da8213040e0854335869903aa05e403387050406007c01180e51ab2210c1a282db0695019e0008699000a0b841758067161e0fa432680a7025a11640268b9114aa281436c887900f63ad2033c66b03aa1bfc5dd405b856a0ac47594047840e2c3a022c207168d008610380058002001402280470de61bc402d80670102008436086bf10bd00860228005008e1bc4379808100021ccc02d80f5004223d43758699066d02060008005008e1cd402286f300ce2d8c238808500b61ccc378808103521be404488e51242137448f40898002011c0338085000a1cd40408179010e01143798b630e6606a447a81db0675021e309864b0d7e08d2040c001008e001439a80450de6019c5b1847112460114002804700021cd4360824f0e621ccc47a833b07be0202042c045000a011c000806700b61ccc47a86eb0bce1a640e9864f00a20a445738aa70d9e14ac24c90b880cf016c0228005008e1bc437980010e6a02140438b0f139e000400280470e6a021c587805b008a1bc4379869900ce091c20983c9011d019e0028001008e1cc439a8087161e1ccc0eb804511ea1bac37886f30bce1a6412786c10d8602245538ed90676083c58781d711ea019c379841302ee038c7788543004a0d0446b4087843a02160238001000a1cc439a822900020014023873300b6011447a86f10de6074c327833b102e001400080470e6a074c02286990e6623d43278ed900b61bcc20982c70502230a02dc0050002011c398873500b606241148125022e000400280470e6a1cc40c480450de62d8c051813e80b7011c0228001000a1ccc47a87310e6a1a6402d80850452047c043408583a6193c10e8ed9025e04e202dc047008a0004002873311ea1bcc39a8699026604d4042805b161e05dc1ef812f03ae01b419d856f0c9a192c36084c480b7000400280470e6a1ccc02d408998162f9c6098be318321cac516405b843a04ca023c001000a011c02d808917f60a2c6fa8497029a12443df83dd044619cc05884590e520af45c8408980b6011c0228001000a1a6418c81a90d9a1b24307864f156a11943df8089108e175c0bb40898bce12f424680910e06231c2b98412810f03f4587406587a6064a02dc089010e011c022800500021efc06e8105013a037c0bc81770a4e175c032849701d60134114807300b62952075c6990cc203ac3824065961e01a420b8a33013e01941e4878f166e3c141f481ad1e75037e00086990c9e1b24148821d00d1037634c80dd02ee149c2eb80df03ae2d8c07780fd07be03dc362837881fb0fa43a4813481ef04bc08f80c11db103be2eb82290266198407b88b51fd5037e2388b0f022e02fc0a6822881bb1a640e9864f0d9202fc0bb821d027204bc2b787771db102260448087008e011400080050d321ee436387bf020a0134326864f12da2e8404e85c7161e037420b83c902ae040204ec47116c6019a044c0fb010e011c0228001000a1a64077809d0452021404490050c321b343df8705049e03f408b80df023e2c3c1f483c91de103f62388b6301c503be00080050d321ee2051c24f010102760908000810f02740008005008a011c07e8699010e11bc2448491091a11fc0bb852f0a4e03bc1148b0f09a61efc08280a306f2093c2c486db0c0a1bec68440a38bce1e7c05140ef82ee087447f8105058e040c25e8f2f07be2acc4f24087813a00040028045008e03f434c851f15ae05dc2cb80ef0452021c22686c71ab21efc5468fd908e215442d981a71de2)) (q (ReplayFast.packedGroup 6 0x20e1d5800103520e8c1d08b0a80e301c42f580830b1a022403683cf0162063404780b3029e041404e809103520ea461c84d7010a02543d88b6102ee1fec04387e5045e2e8204ac58d16ca02545e640b380e2022403680b117ca023e1e788731676023c3d240b181120f3c03680830b1a01c459d87a502f202c405988730de205dc05280b516862dbc3fd8bdb214102d646d8893022902ce2e5809d1e8224f2058c99111262632052ca0b0ef615f42b785d70146015c16d81a702b207f454680f3131e270425140a38ade1dec48a409d8b1a172c3f7833f0fca223c3fd8f8f09e22d82044c0830b1a01c42e585eb011206341e3807b029e01dc590805d0ff61f8c3f2833f112202447c790a1035213741d4900302ee027459487ad176a108c5d3409d929a2e942118bb280bb01745b340978f5a2eca04ac4f11faa1fea044c08300e201ec03b80890127053c2e585eb01261eb45bc818111b60e7c7bc84ed09ba01cc0bb8b950fba2ed2049c14f0b1a17ac5c0818111b60e7c44e84cb09da00045d28b9307561a3418f87f0811317ac59040838112020c4c0806d10e62812048c3a310a9020e0448083078e01c44c0806d16761e94502808f8ef61bc45058345133e21dc26b40898f62281a043c527036d021650587c8810727b44c0806d079e27842f5839f0002281c55789e70f62281443989d1075e056a038c07100da07041e7816b0102219459d81bd0a0a1e943be80e701d21c143da805702ed02061e781c102d601b447988730652219459d81bd0a0a05dc3bd80db032a015c16c8ccf11f610a203ec3a3000101c603b85cb03820ca403d89810b1a053c03883c71906315c4158b3d051e058c1cd81a901b605d43f187e5067e22440cb8f8f014e132c09c89b50b3242ca038c0710f5a2e0481b8b6480f7415c59a40778bd606d2038cb6711262e12031c0bf00c501be2678bb480cb025c0324043862a010a022c321008900fe13c803e80d716dc146406986421282033c7b116c9018e35e829e80bf1b545128bce80bb1eb45b2404d803a2c8a023c4950235011628787d2807b0c5401e40438de60f341a3803d8de621cc1e689c9074e16cc01e40418b2e101201fc09901ad00e6461829c806f29244b18a3b0c1a26da019c14f10c500c60bf8508805f1b747dc83be8043281c50487ab14090076118817680232ebc3d58bb480131eac54d4005893e37141ae8d7c800300041068004800300141098031005e00840088005001201ac000801d012a08540bc819f04061d1430d84911e32031400b804f105d0076018802f0e1200840088005001201ac0008b0f12362a0c78f868508b6093c36086c3078e063400e821502f205dc1f48ef916461d141018f190a4e06bc59080a509fa0b5401c85c50b9a0e34468808900662e1c055803719d100ce0198041021233a201cc53d0a7219441bb8033170e02ac01bc2250a2d00ce0208439066900c6017802100220024002800100662c3c08e8030806701ac48d8f1f013e2cf407c8503006308540cf8744805f00bc002800900d6004401888bd0002080c337819f208e1862018c009005e046408e80fb002200045b18021000a01ac10a8177009a080c297866f109a1bb401c8827061a381c3c2890d1d0900be0108011001200140008b0f1e3e06d40cf8d22803b29a4378806916410046002821300220014100800905d20bb40ea8001042a081c0bc81770a4e00740da85e70f4e1e942b7857d0af216cc2df85c30eee3f643a9401d8012001416f8b0f05d20fa417680010e8a124446c80010012001416f8b0f05da1d1424880950a5e048c17483e90542093c00e859711fa03142038039002e013c4ff882706820c1c37a401d8922146407681c88023001400482e905be0fa41038b6c801300141098005041a00c4008800100122d8c00e80b512f22c6c06c83df01650076018800100122d8c00880050d3219ac00e87310e6600cc4bc803f0086080c038884d08b22fa421c8994803b04140198491005e1b1c3dc864d19b2165c0bb40098062004400281d50002002402284c9164204144bc8d230bce02d401b83730d3e020c12687450d821b0c00e802506763b642108203079e05dc28c866f02de1822022c009002200140008b21020a011c02281a8808f1bc403f81d50d820cec1e4804680b721644124045894a0112023c0cb008d010e03d8e88806f19941058203161e007476f403186220014109800500220754000803700862c84019800901b21ccc24883df00620bda021c6f310e60f3426487a7107e16cc0bb803d8ade081201bc011000204140da803300120f342488fd30a3500c614380c8805f124428f4011800a083401880670022001410a87450a1e081c0008179005e04b41f48b73010e096a017c1770a5e019c01881a90022001410a87450a1e084c103870901f600044c48b4702621a7c01783df0d9e2c8c326864b0e2a1e0c01b803d1146221c42c882900860c2c164805b04ce3232021ccd31c0e02bc471403784363392018c24f00ce004400282150e8a14542878213040e1c2407d800102ee14bc0188287175602d4042403182ee14bc0bc800100ce1b041278011000a08543a285030a2a143c10982070e1203ec098802f07be07045918037081e23440098017006205bc0218e070dea35443de835d1d1d) (ReplayFast.packedGroup 6 0xbc51b832d00e22c8c1e7806d14f61e8c3d288730ade1df43bd86e714461ddc1d788811b7e0cec46a83e503da2fc2038c071146d02260178084810f00bc12781bb007a02140bb8179006e2f1c0b3814f0a5e01a40828ac50fc60cfc419819701562df4196836106be2f145ce875b0df6152c2218b8c810b26dc01e8a00810726bc4d6407b96f22dea038ca59033a28c2037c00100d32df41cf8b2e80cf2df457583af16bd017676c8fba808b1d5465a403780ce2d7a017c04503f605dc62d8f670ba600bc1d48a9121560e3c11c823f00f6296452d87ab1422295476b84ff006d0116017817716460f240228089037501161e3831902ee0ea43c784d715860f4411e823f00ba175c038806f03822cec2b7877b18fa20c465a81ed00d201142a840718f1e01c2037c1770752135c3c783d100ba175c561823d078e400c2f48527063231e42bb828f0fda01bc2b8857b028e18946ac86e903d601a44fe829e80bb1e3c1e3818d0bd205dc29385c500ba070459d87a509b20f5425f80a480bb2d2c0bb402f805e017404183c703f62a52041c02f00ba0c640bc817707520fa404185950ba63d9c5488c5b038a0e3c11c823f00f6002476b8c6309fe242c54c89c514fe298454d8967150e2a2c1dd89e880132a5c0048a9881070c641d490031402053c54a8bc716be063459e81670eea243c3f087c11076202c4678083036a021411c8c39071e156c3c8832b004a005c1b48b0503e61c5a042cbcb036a2f1c5af877500022c6c82f836706d60cac1a783930b1e1e1c3c8879b0da60abc39f8a8d1d25020e59e89a5031a0ea43c7808f09ae1e947dd8ac307aa0f443df8bc5010a31f411e8301010e12f400b89bd173901ee2ca87770ba60ea480183190ac21e3c04480830f4a3eec78c8705014201ec76c40718102023a037c78f0fda061c3d4402f80ba05e41d4802f079207ec038402f834201740bc8177075201bc04480710ba63d9c5488ed718b60e3c27f8239005e053c0b2817f087e068c3fb87e51e962b142c88b92805f05fc50489d112aa27cc01789f680e300040bf807081130ea48018319204e066c19d808906361b040f68f670a162b92037c05d02f205dc1d4806f036a00842ca8f671522053c1c7822b047206d40488bd115e62f344d686d706020b2a048c16502fe26bc56287e10fc6359419f8f991e7a10fc068896915c501be1d4900306321e3c3d28fbb0ade1df43bd8777141a08e411f8f0f0c5607b403d8a0100de2f1a03dc5d31ece25a47ec8ae480e32f2c5e38b5f14020ef43bc85930b5d01be2c98b5f00f62baa02ec07100ba0eb41e480b902f226042c6900680bb01c42f583a9200601742d985b5187201bc04e8089017101be1d4805d1e620cac2d985b51872400c03885eb02f201bc04b80898336024a037c5eb00ee019c3df8fbb02d23e441dc876f187d01761d4900300e217ac0448f1500ba027404980b880bb022478a83a9200601c42f5831902f20244049898100ba0fa42c6814f200e23a41dc81c9077a1f9457a830f112223244708ba700de234a049c31906760fa418d86c103da244c0e4409181123c6478a83a9200601c42f5831902ee01dc3c783e91f7607242b7877b014602840318b89009e2112044c07102ee0ea404880890171024603885eb063205e40bb83a9012202241f481c90126292c1c78239012f260402e8b1b0b1a01ea049c3a90b02165c4c0805d200e1fec1dc83bd0fca2bd45ca8891061e234c2708ba681230ea40bb807701131e3c458808394960cc402b407b8772401a022c5d71e6227fc3de823d002e0314048864b008901a6034840d00a60112034c0c501221934022c295053e08fc363403d816202d401e804500e2172c2f5807b0f2e01b4439819b0126020c18f80970b1617bc03480890412138421e8b27162a249c235406980d22d3a04bca07166a224c5b240938b9622344478d65067e3f74059407b80f62f044c040899f8e172c4f38adf076a2074267892b125a2d9c05b846b16a900f6022817700e22a14498892f16de2e042c5893d16861eb40b48b85007a2b841dc85670ab20d944c884cf16d60ca42358b7080d32c7c0a889f4808b05dc03885eb0bae011405880690112179c03683eb125e2e042c58083127a21cc18f8b4315c2156426e818516e102260448069816201140bb85d700e202ec04987970bce01b443983eb00d2032c59a8b01045a162c58a8559207a1374593406982ee172c05e814b137e01a421e8096812702ec022807b0126260205dc0b1008a05dc2e58be5073e019c1d8843d1fba05a46b281a5111a052c42e4097969208b456f406982ee2e4c5e8822d00862bca022c0b1016a01144c88955130e05444c640458bd6020c36181770bae02fc1ac8a190802011404b8088808b0d642008409017e115c361831f0a1e1d1c2eb89d5008a010c0348ef10532074c110833b07b62c6204bc0bb00f6260404b84d511b502d6058893d17ca02d40338151140902c603880b11509032e4948b3900862b7205ecbd7073e1fac0d58d651fba2b7a04bc097176902ee5c987ad172902e62668a98816f2d241b28b4e816b1ec405a8be500ce054450340b580e229bc4e1889314f902ce4f38f41160102c60388a7102e6271204ec07102e1025617e86e48123242414f406780ce2d82044c5eb1655))) (q (q (ReplayFast.packedGroup 6 0x260108a55005e06a404180a9001205fc0bb8ef70b2a316c4b484cb00222e3c5d6807500590046008860d172100263c0800881072f24041400b8aa205da003c0070186002c04c839481c305dc0bc824f154200041d1839d146d02561308e56810f021c6e78d7f04d236b202ec02f035200cc194809500660ca401781a907ca01742c280da80bb017406fc01d02f22c8c0a780dd9302280202ec033065200bc0d483e500b9036e0178d23204e1b9c124405d89ca246413e401b80360172021c01b0085036600d883e81af006c44c40d380360cea068c01b209d002e00d800a819b006c07040cb8036062a063c01b1db1031600d850f0bae149c7f640c1816a05da05fc6170c4502f605e8e2b04b239da05ec27304c237f202bc01b00ad000e05e8e1f00063a2205ec0bd04ca09cc74a40bd9c5609b470640bb805e174205bc02f0d9d02d62eb8a8d0aa502ae147853303663b82046c52d0119024e70082711999019e0498274806700cc00e80ab0ca6019c0da80b3803600341e487b500b9019e1f280330156019c017833d03520f8c26f80ad805e271c00a87b5049502ae03f83d9015600cc0178ad1003a05dc0da8cd70aa102ae1f28033003a00bc249861300fe06d41e4806d1f76348c65a856f01560e641d28a3307c608744418131020902ae02a85b5031e01bc0af40a585560b5a019c033003a2f945974033803a06d4052807f003a06ec47b83e300ce0e6c01781a907ca31fc2b180ab0e322dd40198170815701fc1f18067005e06a4652855d074a0df413e83511b85029603f80a50792348c1f1806707ca00bc0d4855d06fa129426d40a5803a00da050c93d16f9027601781a907c602561f2855c81230f94272408b952e1abc544407f805e0eaa033c02f0d9900ae1f28027805e024200cca3f01522e62006c927005e06a431381d703a6075430b81d900ce24ac03f800d12d6168c045836306a61d944f78e3c801b019c08586270032009c30b81770eca00ac0069039116d022e0eb81d303aa07644b585a306c637bc6f68255195101fe1ec810a805700bc0d481d703a600ac00c81d9111224941aa81590485019e1f1810a805b034c3eb8e02805316cc351402384e237f200dc94d00ce01fc1f7801b0c4200a430e8615004600b42ca8c5b0ba602944b4850109f62ab44a586c7127623b449b80c50116256433a8c30805b188431286290c3a18545ec894b00fe006c1f986210c4a00b431483f1005218540118b29129200bc0d4903b203a2b9c2c5909f11da027449d86cf0992348c2e480ad019e2d5c04a80a0814b019c7ab807e80cf00bc0d480a5003a01fc00d86210c2a019c28081cf038e030426185d51f3628cc367863c80cf00bc052801d00fe0fcc31083f10c2a019c27f85210bee1b3c84f832504c5019e476802f0352029400e86210c2a252c36485dd1276427c03382191cc1029601781a90c4a18543b1807f07de006c1f98621005a18a41f880290c3a008c5ec8949129a252c4a18b290f5a02ac81d889715ce031c367893b11da24dc69180ad07ee2d5c5f080a5014102c6121888906aa2492055c07f07e240744a740a58e7a23d2050c02f0352006c30a8f8308a1022604488ba80cf06a4310802901aa278c0338248813b2524273893a801f003c6e78d9d0d1636b204bc2832061024e049827304e23292049cc9504ee3622048c1a907c60b02047c75d0d5500ce2c68032811319ec129855e810f021c13282731b6d021e6bd826d1b1102162258c8e8103326c64f8265192901ee568850f1f4a1d1c3448f8480e3278c14486aa80df2b4423e406b8bae3f62034c99912ca04aa033c2d305a21322031ca5114b61ebc52a40578f1e002c1ca402f805e019c0bb81791ece018c02b806b007a23dc034808100f628045af9037179501a601e806916fa28040a7808680d73d9c03880811645015e03381771ece00bc02b83e5038205e4037807080af018c03381771ece05e418e802f010a01ac01e8069011200040da850510ca06f41ec806d0eee0b6445980db02d61e943d1874b1de2015c3bd8860811301a40a788f716fa021e043859310c62a52043cb5d02a22a4a038c183146d018e033831d005e02fc031850f0d8601c458c83e50b560a6a038c0630d86019c287831d0559018e03381771ece0c74017807107ca0f7c0e08063036901be01e806e80c702fc71a85d70a4e179c03687a30f4a0fac3be877b0146018c0d38bb903da0dba038c02f00ce05dc7b3806b007a01c41ec806e80e300bc033817902ee3d9c042806b00e200f42eb831d036a00dc03681510f461e942b7877d0ef61ddc16c86bd152a06f43a584170b0501c601e8b7c80d7019c0bb8f670375019e033817718b607ec0bc808700e200bc0358b43117207144f38b6716ca053c0c0859314fe0edc2aa408780ce05dc62d81fb02f201c400e802f152201ac043839f065a3a741d983b11172071454d408793da2e148558b81029e164c54283bd046d01c651a806702ee05e40178a37117207140aa406b8b2a174c16c87770a4e00742f1856100da1e8c3d280a3034e2ee42e286a100d611fc76c848103da21f2033c06716be023c51a80678112021c0178071012205e45be9037065a2f2c034806d10e600041ec83e514f6019c6df409180e2023e017803c80e305e40bb8087063e) (ReplayFast.packedGroup 6 0x113c7868137032201cc09181bb006e065c3f7883506c20d8c0b9872f1b2d048e0bc801d0736281443c81ba8243348c1ab80768237050c1e2839881eb1a6c3ca40ed86fe20e2063cef71eea13d462d8fe4815b3be43d18699018d0236287805c8113056c044826104e63802044c25d02b500fe0468132805b203c6494019822200b400c801d0112057c435402d815a00b407680f4805b02b401680bf003200bc00e83e7007e273207ac461015a00b405f8019005e007403840ed809e036641c8176817f01440c940ad80320074044811110d500b6016808987ce2b02016c111005a14343088019005e00742f386b70176059c1f4878f0bea055c0bb402d8baa0064017801d118a17f42b4856f07ce0f7c20987a30b8600a4404865501ea1ada00cc017010202b400c80891ef605da00cc017010200bc2ea801d0bf638c42fe85690ade124400c864f005a1e9c1f480ed00d100b601785e707ba0f340168b0e815b005c040802f0c96022445c811a811300bc1ef80bf02ca0362032c0650a89006640181650f1a1e8200bc0ad07ce02b400c808907ca2c3c32783df0326038409080170f7a0e3a010c3e707ca2c3a00cc0ad005e006401083e5005e048c08b80f70256027c1eb4123838a02be017813d02f10066057869f005e0064079c64b0c9a1f6a057c0ad015e072205bc2d3059d02be34f80ad011202dc32786430c9602bc1f283e7024600ba057c64b0c9e18b40568089005e0084384832907ca0f7c38a8a59174a281c54c807d015e06643b085db16ca23041de88dd0f6502b6056869f005e0064326864b0c86193c31680210e120224079817916ee0df400283e3151e069c0a882a102c6099c6c18d871b1a1e0c0c580fb0616209c11d867d1f1610cc6c587331b09062e298802e82c7329c64a8353193903ce056869f005e0064327808900c200bc1928020815b03cc05680e1005e03cc0c540ad805e03cc0448069011203cc01781630c9e064c0c68765015906363278193002e0d12056c0ad071e0f740c64193806200ba090c02f13fe063407e40f3805e0f641f1819301fa04840098177002e105430f869b0b6a0d1407941938112009a090c121005d024e0498b5a831b2c3c20a81768317022403440938126097c12c8cba830b0f241c74153805e04f600083a3164502260178163031202240a6817901920d140a9410b8df21ca44d84089811200bc0a68163068a0f9401780c9031200140bc40898f6a03fa007c089001d026e04d810b04c209cc6fd410b9cea09647144023827a008c12f810a82bf00bc5e490b682b739e476682591c59051e67b8ecd04e238b2085c259196d00b60858387005902f605e81e282471c543c189888243193c00c4111805e05540bb402d8216044452e802c8047008c664408981120484135826504a635e40c48c988243366c12f8259193606246bd411f82be184c65a410782b600ba080c101005d03fe08f802e815b16cc1cb40818a161e2203cc0ff00f2322c0868d0080f3041c824406180c202041358b7e80c302046d682711af5012e0e68815110e204c3e3865d00c218cc21c89330cf2398403c401381060f94009814707b2087c05681230096005400e86531fea1ed45bb80b30732004409082e70e7e110403b41218262061a056c3e5015903ce1cc8b76815b02b42ec8120815b051c00981230096333c0b0816309de2ddc3a786531ed61dac00a80b3015a03cc1ec839881e700740a8821f0e8a0b9c0c340ad82fa15ac03781768027048c0258015002601640a385b50b82170c0568285199e1d340b18161093a3b74399850f09ee061400e83d9040e0bcc079818791062c820c2c01d14ee2dda056c185070202b20c2c14707ca137a0c1c183074904561c1811483070a1455183830a8906066df8d8106a234b20bfc5410ecd05ee0bd8d84800b00145df8d3682fb1234465417b9a620d446e041759b0a37041a98de481ff36cc65180ff1a0d05ce71d87231c7105c65f98beb06a22fe209cc37d027105be5f98bf704ce2f720b6c2f506f60be2089c6bf02263f9a0b5c0c70f4502560b580951d22094c739409584da02520b5ceb11cce095c74140e181c200ba0b4c3a116f901de03b8008800f093c0034167849e19a20b2c24f03a1058e1278740817f093c05f407b849e01ea037c24f00dd01c61278070805f00bc0d44047849e011a01cc24f00710196127806482c3093c128415f849e124a0adc24f0ce105661278fb682af093c4344155849e2a820a8c24f02f5053612785a08293093c4a84147849e0cf209fc24f09c504ee12783d28273093c1824133849e0e42097c24f168904ae1278e3e824b093c34e4123849e271a090c24f12c1047e1278a9c8237093c38f4119849e3e1208bc24f21210456127854e8223093c840410b849e16b2081c24f11e104061278f9c81fb093c6a940f9849e39ea07bc24f1aa903d61278dbc81df093c4c540ed849e231a075c24f13ad03a61278a3281cf093c7f940e5849e26d2071c24f13d5032612789188187093c0f0408b849e2ae2041c24f1ec901d61278eda8063093c7c1402d849e0912010c24f0d99006612786ce8023093c1244009978a2f24017800901922954008801d035200640108c9f038a1b34675808b179e2e840188b608043295401781a907462cc2008cbc91351)) (q (ReplayFast.packedGroup 6 0x34c51a860f0c260c9405288ad000a00e451183af012900c6017803d02d100ae002800101420e840dd4027800a1bda00ec00500cd006e002808e802b00140434013800200160028013003a06d2009c015005e0014019807f02ee104c2b78048800b0f8c00a8005005e004c00d80fc800b00bc1f18015005600140138034800b0f941f1800509bd00ae1f283e3000a137c1ec83e3002a004c02c8005023201440bb8613020e154c0a6807f0b6616d4256402780f6032200ac3e5000a00bc1f1855d002e0f641f280370062013400a802702ee124424c8487116e3dc4055807e802b005c01d802b092e12640bb80a702f2053c01b8031003a0e6c2a68581002a08cc43185cb178d00ee018801d01b900de1f2802f004e013c01b81a7108100de01d8017004e124405383e3007e052c01b8031026e033c00e839b1646005406e819706723e6201fc3e5007e009e0028026807f00bc006804f07ca0f64066806e8077001404e402b800a00aa01bc3e307ca00bc00282c100e600c40bc801d0736029c06e8879164500c601783d9001a01b403f87a30ade00c400b80ad00d605da018c3d900da1e8c3bd856f00fe0f8c01885e7000a05e44b880370276055c63e8767016100de02e84c702ed00c6002806d07c60f643d1807f0ade1dec02284e90b6a063c201837f151a25c200dc0171b5205da002c02f07c600141428017003602645b184870932125c02d8115143e00c401d80370a9900ee00280170036121c24c82850132045402d80310ed617140c4817902ba0f940b84031802e121c24c8a1f092e062443d815d0075006e00d815d000a006c07c83e502de001400b85d70a4e006c07c83d907ca0104142869f02f2007401f848302fa04fc01b887b0ade1e8c547816302ea06d408681011641006e1f28005008205dc09c80470062006a023c005002e004c6d48e5e80830e0c03f403182e205e200dc69f07b2005c2eb8d6f0036149c09c83e5050a05e400e839b090605f42a685710b0206e40c0817b16462c5c00a80dd01be0ef443185ed1795006e006806d02d5005605c8a94800b01fc00a80050026024200ac00500261ed43b3838306f6026404b83e5006e005442090b70aea15bc13e8fbb01bd005602e85d7002a028c3d1401581be09f2002c37d002a006c04f80e901220f94002811d0e860482002c17902b2001200dc015012200541be81790062026400d83830702030c43a815902ba175c1f28227026e266c0938e6480370f94020801509ca0dec1c08383002a014c352800d003a02640618875009606d42f3801b008e195a029c01d1df2017a020c01506fa00ee0bc803187ca001200ac02f043e0f8c038803101d20052018c02f0e7e00cc0bb8da90205005603883e507c600bc10f821d00b20df41bd8179003a014c00a8099006200ec0988177020e01040198085130a037a029c07107ca0f8c017821f043a01640bb85510aa6165c2eb803313b2022c098805280e30f941f1802f043e08741c1838100ea2b2c0bb81a70022022403880e9026204dc1d2899b0ad60122038c01d00e10226017801d0666014c44180e900e33f8c02fc73f0369014e00e810501b62c82025c02f06fa05e43a3808d00960012011c64b00a5000e0018ac08013005c24885d50bf9000e001802f02ee055400e80810112005c04d4003805e05dc0aa81c5000600645e4801d0bd6002462d808900e2005c0b0816500a613cc2448093161e02d438983e105b6069c01180f104220bec02f407182ee16542e9802f02aa00745e483e700e102260bb8bc9005e04ec07690b680e301c44c7886a80a71a7c4014003822203cc00186470c8a1f6a001c611003200bc5e480b7216e02043078053018e1c0405485eb0012007404483e700050226017872b0e26264c044831117bd02de054801d0135014e054801d0cae014c04dc3e710d5014e00c8bc9005e00742f58053216e01c478880810916026c05e8729001102a63078bc9005e02a432b80b7216e125424585fc816f00bc00e886b109e0c9400e80d510d6006401785eb001202dc389871d028d02a645c8766814b035c00b408b8e8e007407d851908f6220a03cc6bf01a501be07380ca80b70df4095403b807600b201fc37d011600fa025c4e50b0a0562024c5d700dd00ee021821f040e016c01d804b19123b547288ed300923b4202dcd751ae635b46208d4908720424052404b80760d547538ea91c823a9463480498556012a021ce9b1aae0d547404037806e0c5401780130ece0f9438485270a5e3c640fe817f02f20034150807f05b6069c021804f06fe03240ac8141028a11bc07d8113018a143c3b28ff50e9a046c02481830afe1d0c3a3842505ce112418b404997e62fdc5fe81df03ba0c2c02d83fe8087069c16d807f006e0c5401780130ece010c1f285470a4e07f43da800d09ca192c07f8ff505820e04068810100f217a4215817d009205e400e839b1646037459080a90966326c087887880f303c418a83e5003a01e4109818680f301fc18a801d02da1ccc03c8b20820300bc277850f026a03a41138744806f1ed40808037005e0f941f1801309c900de1bf8037027600ba01bc04f18760dfc3da81010ece151c2938f1903fa052c01780e3029a0f941f184eb00fe029c0808179003a0e6c3ad855d16820e0c4cd812105ce) (ReplayFast.packedGroup 5 0xc00480010012000c018802f000a0f1408c8613000e27640a683450059001e017800900b205dc0028189000e0c4c0018031078a002c0968051005201340814005801200bc00280990022184405f40058006001400180310792002402881d300a6007c02d800300620f2463e8fba8013000c0038323006200bc0048019078a05e4009800d001e0f7c013400f878a00bc0a88385034e0f7c020400d800e00bc01e8047002a026409680e4801300140bc80310f1e00340178fbb1df2013c0dd877b0efa22b402580a501de011a003c01b0006003c1ef83e70012075c003801d008e005c03c8004803b000c0048099003600c406d80048037002401780030062006c08b81b48037000c0e4800f801e006c02480030061006e560800f001200bc01883c50482002c0758d230369004e0bc804f00c5003e009800f0012001c017801d02a205840118179004a0d1401f4013801e001c017832500ad003e001800f001200bc0778d230009003e0048007005e03dc097801c80130024018801b001e1e3c0da400f805e001c007801700420024015801b02c22aec0098037092e12640a480448057001c01a802e80130084003800f005e002401a4021800e003c00b802f003605841f383df00422aec0218033006200ac07a81c500c900ce01780070042003c00d83e7002e126401c83df00aa00ec01980d914ed01560218abb0b861e3c092805d00ed011606080168037003c00b808100621afc00d83df008a017c002401b800e00bc1928026801f001c00d802e800f00bc00380550432018405f86110176003a030c3df000d006600c83c90061015600081fb000f000c0008055005e074c02880070f1e000c002405f8f1e02b2000c2190001001600280ae80bb0014085405b800a061202bc00500c1015600280e0800f00140034053800a015a027c00500f901360028b88809700145064049800a0fb2023c00510d501160029002808700145a94041800a17e201fc005209900f600286b6807700141ca402d800a0e3a005c00507d100060bb800b000205e2005c005005e01640188083023e002c45880ae80030014017803b000200f41d18031007e00b402a8b230f1e04a2016c02d04d6010a01fc0050062194c05980ae807b09dc136803d19a20d341a78c9101c6337201ec26d04ee020c08f8cdd06b6324201dc005005e0164018801701f202d42eb85530e9a05e4209815280630014000803b006228da01dc005000200bc1ce81788073001458784910d6d00de5fa825917e5003e002800e806b00140344033800a2d4c55d81488057001400c8001005e00ac0188a37120e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29780 : (runProg 6 (evenMask 217) (s29780,get4 s29780 0) p29780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h84 h92 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u96 (R u92 (R u84 Z1444 84) 92) 96)
  have u90 := (R u96 (R u92 (R u84 Z1450 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1456 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1457 84) 92) 96)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z969 84),(R (R (R Z5049 u62 62) u76 76) u126 126),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1768,Z6300,Z1768,Z1768⟩,⟨(R u49 Z2490 49),Z7420,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3716,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1128,(R Z5257 u91 91),Z1128,Z1128⟩,⟨Z1973,Z6870,Z1973,Z1973⟩,⟨Z2660,Z7639,Z2660,Z2660⟩⟩,⟨⟨Z357,(R Z4160 u78 78),Z357,Z357⟩,⟨Z1211,(R (R (R (R Z5596 u62 62) u90 90) u91 91) u126 126),Z1211,Z1211⟩,⟨Z2084,(R Z7056 u16 16),Z2084,Z2084⟩,Z2834⟩,⟨⟨(R u45 Z628 45),(R Z4831 u90 90),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1500,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1500,Z1500⟩,⟨Z2242,(R Z7299 u16 16),Z2242,Z2242⟩,(R u64 Z3057 64)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3540,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1031 84),(R Z5111 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u107 Z1827 107),Z6588,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2516 113),Z7457,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1148,(R (R Z5429 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1993,(R Z6924 u16 16),Z1993,Z1993⟩,⟨(R u113 Z2718 113),Z7701,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z386,Z4402,Z386,Z386⟩,⟨Z1243,(R Z5631 u90 90),Z1243,Z1243⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7173 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2853⟩,⟨⟨Z724,(R (R Z4892 u62 62) u126 126),Z724,Z724⟩,⟨Z1527,(R (R Z5833 u62 62) u126 126),Z1527,Z1527⟩,⟨(R u45 Z2300 45),(R Z7325 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,(R Z5168 u78 78),Z1082,Z1082⟩,⟨Z1862,Z6760,Z1862,Z1862⟩,⟨(R u49 Z2532 49),Z7518,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z292,Z3845,Z292,Z292⟩,⟨Z1164,Z5495,Z1164,Z1164⟩,⟨Z2041,Z6959,Z2041,Z2041⟩,⟨Z2773,Z7783,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4686 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1301 u90 90) u91 91),(R (R Z5660 u91 91) u124 124),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨Z2197,Z7197,Z2197,Z2197⟩,Z2889⟩,⟨⟨(R u96 Z811 96),(R Z4932 u76 76),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R Z1594 u32 32),(R (R Z5862 u62 62) u126 126),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u109 Z2326 109),(R Z7347 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1104,(R (R Z5233 u62 62) u126 126),Z1104,Z1104⟩,⟨(R u45 Z1892 45),Z6820,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),Z7579,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z331,(R Z3980 u78 78),Z331,Z331⟩,⟨Z1187,(R (R Z5540 u62 62) u126 126),Z1187,Z1187⟩,⟨Z2060,Z6988,Z2060,Z2060⟩,Z2810⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z4765 u78 78) u124 124),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R Z1330 u28 28),(R (R (R Z5703 u62 62) u91 91) u126 126),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2222 43),Z7258,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2972 u62 62)⟩,⟨⟨(R Z904 u20 20),(R (R (R (R Z4989 u62 62) u76 76) u90 90) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u96 Z1659 96),Z6056,(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7384 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1018 84),(R (R (R Z5056 u62 62) u76 76) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1774,Z6336,Z1774,Z1774⟩,⟨(R u49 Z2499 49),Z7426,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3733,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1136,(R (R Z5290 u62 62) u126 126),Z1136,Z1136⟩,⟨Z1981,Z6879,Z1981,Z1981⟩,⟨(R u84 Z2667 84),Z7655,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z365,(R (R (R Z4184 u62 62) u78 78) u126 126),Z365,Z365⟩,⟨(R Z1224 u20 20),(R (R Z5605 u90 90) u124 124),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2088,Z7073,Z2088,Z2088⟩,Z2840⟩,⟨⟨(R u109 Z657 109),(R Z4837 u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1507,(R (R Z5800 u62 62) u126 126),Z1507,Z1507⟩,⟨(R u43 Z2247 43),(R Z7303 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3551,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1038 84),(R (R Z5118 u78 78) u90 90),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1838,(R Z6715 u16 16),Z1838,Z1838⟩,⟨(R u113 Z2520 113),Z7475,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z261,Z3800,Z261,Z261⟩,⟨Z1152,(R (R Z5440 u90 90) u124 124),Z1152,Z1152⟩,⟨Z2006,Z6932,Z2006,Z2006⟩,⟨(R u113 Z2726 113),Z7723,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z392,(R (R (R Z4464 u62 62) u90 90) u126 126),Z392,Z392⟩,⟨(R u96 Z1247 96),(R Z5637 u90 90),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7177 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u64 Z2857 64)⟩,⟨⟨(R Z749 u16 16),(R (R Z4899 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u96 Z1547 96),(R (R Z5841 u62 62) u126 126),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u45 Z2308 45),(R Z7330 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3598,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1091,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1091,Z1091⟩,⟨Z1873,(R Z6767 u16 16),Z1873,Z1873⟩,⟨(R u113 Z2552 113),Z7534,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3859,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1168,(R Z5503 u124 124),Z1168,Z1168⟩,⟨Z2048,Z6966,Z2048,Z2048⟩,⟨(R Z2782 u126 126),Z7788,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4704 u62 62) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1306 u91 91),(R (R (R Z5678 u62 62) u91 91) u126 126),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2201,Z7211,Z2201,Z2201⟩,Z2893⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z4960 u76 76),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u96 Z1602 96),(R Z5867 u124 124),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u45 Z2331 45),(R Z7363 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3671,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1108,(R Z5239 u90 90),Z1108,Z1108⟩,⟨(R u109 Z1925 109),Z6835,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2613 113),Z7598,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z335,Z4020,Z335,Z335⟩,⟨Z1191,Z5577,Z1191,Z1191⟩,⟨Z2065,Z7004,Z2065,Z2065⟩,Z2817⟩,⟨⟨(R u43 Z531 43),(R Z4800 u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1384 u28 28),Z5721,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2226 107),Z7262,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨Z908,(R (R Z5001 u76 76) u91 91),Z908,Z908⟩,⟨(R (R u96 Z1675 96) u128 128),(R Z6169 u16 16),(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7389 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1022 84),(R (R (R Z5071 u62 62) u78 78) u126 126),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1781,Z6416,Z1781,Z1781⟩,⟨(R u113 Z2507 113),Z7432,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3760,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1140,Z5302,Z1140,Z1140⟩,⟨Z1985,Z6905,Z1985,Z1985⟩,⟨Z2681,Z7663,Z2681,Z2681⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4246 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u96 (R u84 Z1232 84) 96),(R Z5621 u90 90),(R u96 (R u84 Z1232 84) 96),(R u96 (R u84 Z1232 84) 96)⟩,⟨Z2092,Z7119,Z2092,Z2092⟩,Z2844⟩,⟨⟨(R u109 Z664 109),(R (R Z4857 u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1514,(R (R Z5812 u62 62) u126 126),Z1514,Z1514⟩,⟨(R u43 Z2251 43),(R Z7308 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨Z35,Z3559,Z35,Z35⟩,⟨Z1063,(R (R (R (R Z5125 u62 62) u78 78) u90 90) u126 126),Z1063,Z1063⟩,⟨Z1847,Z6726,Z1847,Z1847⟩,⟨(R u49 Z2524 49),Z7490,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z269,Z3817,Z269,Z269⟩,⟨Z1156,(R (R Z5451 u91 91) u124 124),Z1156,Z1156⟩,⟨Z2021,Z6937,Z2021,Z2021⟩,⟨(R Z2756 u62 62),Z7772,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z400,(R (R Z4548 u62 62) u126 126),Z400,Z400⟩,⟨Z1261,(R (R (R Z5648 u62 62) u90 90) u126 126),Z1261,Z1261⟩,⟨Z2175,(R Z7182 u16 16),Z2175,Z2175⟩,Z2867⟩,⟨⟨Z758,(R (R (R Z4908 u76 76) u78 78) u90 90),Z758,Z758⟩,⟨Z1584,Z5849,Z1584,Z1584⟩,⟨(R u109 Z2315 109),(R Z7336 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3610,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1096,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1096,Z1096⟩,⟨Z1879,(R Z6773 u16 16),Z1879,Z1879⟩,⟨(R u113 Z2556 113),Z7562,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z308,Z3866,Z308,Z308⟩,⟨Z1177,(R Z5510 u90 90),Z1177,Z1177⟩,⟨Z2052,Z6971,Z2052,Z2052⟩,⟨(R Z2786 u126 126),Z7813,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z472,(R (R Z4738 u76 76) u90 90),Z472,Z472⟩,⟨Z1315,(R Z5686 u91 91),Z1315,Z1315⟩,⟨Z2205,Z7229,Z2205,Z2205⟩,(R u113 Z2928 113)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4977 u62 62) u76 76) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1612,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1612,Z1612⟩,⟨(R u45 Z2338 45),(R Z7367 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1112,(R (R (R Z5245 u62 62) u90 90) u126 126),Z1112,Z1112⟩,⟨Z1949,Z6851,Z1949,Z1949⟩,⟨Z2626,Z7602,Z2626,Z2626⟩⟩,⟨⟨Z348,(R Z4056 u76 76),Z348,Z348⟩,⟨Z1195,Z5583,Z1195,Z1195⟩,⟨Z2069,Z7017,Z2069,Z2069⟩,Z2821⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4813 u90 90),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1468,(R (R Z5736 u62 62) u126 126),Z1468,Z1468⟩,⟨(R u107 Z2230 107),Z7272,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 Z3002 43)⟩,⟨⟨(R Z934 u90 90),(R Z5023 u76 76),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6227,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2472,Z7402,Z2472,Z2472⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R (R Z5102 u78 78) u90 90),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1807,Z6582,Z1807,Z1807⟩,⟨(R u113 Z2511 113),Z7453,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3767,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1144,(R (R (R Z5310 u62 62) u124 124) u126 126),Z1144,Z1144⟩,⟨Z1989,(R Z6919 u16 16),Z1989,Z1989⟩,⟨(R u113 Z2708 113),Z7682,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z381,Z4339,Z381,Z381⟩,⟨(R u96 (R u84 Z1238 84) 96),(R Z5625 u90 90),(R u96 (R u84 Z1238 84) 96),(R u96 (R u84 Z1238 84) 96)⟩,⟨Z2097,Z7140,Z2097,Z2097⟩,(R u64 Z2848 64)⟩,⟨⟨(R Z693 u16 16),(R Z4880 u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1518,(R (R Z5826 u62 62) u126 126),Z1518,Z1518⟩,⟨(R u107 Z2273 107),(R Z7317 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3570,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1070,(R Z5161 u78 78),Z1070,Z1070⟩,⟨Z1853,(R Z6748 u16 16),Z1853,Z1853⟩,⟨(R u49 Z2528 49),Z7506,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z277,Z3823,Z277,Z277⟩,⟨Z1160,Z5484,Z1160,Z1160⟩,⟨Z2028,Z6942,Z2028,Z2028⟩,⟨Z2763,Z7778,Z2763,Z2763⟩⟩,⟨⟨Z405,Z4628,Z405,Z405⟩,⟨Z1278,(R (R (R Z5652 u62 62) u90 90) u126 126),Z1278,Z1278⟩,⟨Z2192,Z7189,Z2192,Z2192⟩,Z2878⟩,⟨⟨Z773,(R (R Z4924 u76 76) u90 90),Z773,Z773⟩,⟨Z1589,Z5856,Z1589,Z1589⟩,⟨(R u109 Z2320 109),(R Z7340 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1100,(R (R (R (R Z5190 u62 62) u78 78) u124 124) u126 126),Z1100,Z1100⟩,⟨Z1886,Z6797,Z1886,Z1886⟩,⟨Z2575,Z7572,Z2575,Z2575⟩⟩,⟨⟨Z323,Z3881,Z323,Z323⟩,⟨Z1181,(R Z5517 u90 90),Z1181,Z1181⟩,⟨Z2056,Z6977,Z2056,Z2056⟩,Z2797⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z4755 u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1325,(R (R (R Z5696 u62 62) u91 91) u126 126),Z1325,Z1325⟩,⟨(R u43 Z2213 43),Z7236,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2942⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4983 u76 76) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 (R u92 Z1652 92) 96),Z6006,(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z7372 u16 16),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3399⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3708,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1124,(R Z5252 u91 91),Z1124,Z1124⟩,⟨Z1964,Z6857,Z1964,Z1964⟩,⟨(R Z2651 u20 20),Z7627,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z352,(R (R (R Z4116 u62 62) u76 76) u126 126),Z352,Z352⟩,⟨Z1199,(R (R Z5590 u90 90) u91 91),Z1199,Z1199⟩,⟨Z2079,Z7032,Z2079,Z2079⟩,Z2828⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4824 u62 62) u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1490,Z5742,Z1490,Z1490⟩,⟨(R u107 Z2238 107),(R Z7294 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z959 u20 20),(R Z5042 u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1753,(R Z6252 u16 16),Z1753,Z1753⟩,⟨Z2483,Z7415,Z2483,Z2483⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z988 u91 91),(R (R Z5051 u76 76) u124 124),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1769,Z6304,Z1769,Z1769⟩,⟨(R u49 Z2491 49),Z7421,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3719,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1129,Z5262,Z1129,Z1129⟩,⟨Z1975,Z6871,Z1975,Z1975⟩,⟨(R u84 Z2661 84),Z7652,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z359,(R Z4166 u78 78),Z359,Z359⟩,⟨Z1217,(R Z5600 u90 90),Z1217,Z1217⟩,⟨Z2085,(R Z7059 u16 16),Z2085,Z2085⟩,Z2835⟩,⟨⟨(R u45 Z631 45),(R Z4834 u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1501,(R Z5751 u124 124),Z1501,Z1501⟩,⟨(R u43 Z2243 43),(R Z7300 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u64 Z3063 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 (R u84 Z1032 84) 92),(R (R (R Z5113 u62 62) u78 78) u126 126),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨(R u107 Z1828 107),Z6590,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2517 113),Z7458,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3794,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1149,(R Z5432 u90 90),Z1149,Z1149⟩,⟨Z1994,(R Z6926 u16 16),Z1994,Z1994⟩,⟨(R u113 Z2719 113),Z7703,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z388,(R (R Z4414 u62 62) u126 126),Z388,Z388⟩,⟨(R u96 (R u84 Z1244 84) 96),(R Z5634 u90 90),(R u96 (R u84 Z1244 84) 96),(R u96 (R u84 Z1244 84) 96)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7174 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u64 Z2854 64)⟩,⟨⟨(R Z746 u16 16),Z4894,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1536,Z5834,Z1536,Z1536⟩,⟨(R u45 Z2301 45),(R Z7327 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1083,(R (R Z5169 u78 78) u124 124),Z1083,Z1083⟩,⟨Z1863,(R Z6764 u16 16),Z1863,Z1863⟩,⟨(R u113 Z2549 113),Z7531,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3847,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1165,(R (R Z5497 u62 62) u126 126),Z1165,Z1165⟩,⟨Z2043,Z6960,Z2043,Z2043⟩,⟨Z2776,Z7784,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4688 u62 62) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1302 u90 90) u91 91),(R (R (R Z5661 u62 62) u91 91) u126 126),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨Z2198,Z7198,Z2198,Z2198⟩,(R Z2890 u128 128)⟩,⟨⟨Z812,(R (R Z4934 u76 76) u124 124),Z812,Z812⟩,⟨(R Z1596 u32 32),(R Z5863 u124 124),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨(R u109 Z2327 109),(R Z7349 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3653,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1105,(R (R Z5235 u90 90) u91 91),Z1105,Z1105⟩,⟨(R u45 Z1904 45),Z6823,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2603 113),Z7580,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z332,Z3984,Z332,Z332⟩,⟨Z1188,(R (R Z5564 u62 62) u126 126),Z1188,Z1188⟩,⟨Z2062,Z7001,Z2062,Z2062⟩,Z2811⟩,⟨⟨Z512,(R (R (R Z4766 u62 62) u78 78) u126 126),Z512,Z512⟩,⟨Z1371,(R Z5704 u91 91),Z1371,Z1371⟩,⟨(R u43 Z2223 43),Z7259,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R Z905 u20 20),(R (R Z4990 u76 76) u90 90),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u96 (R u92 Z1662 92) 96),Z6066,(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7385 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1019 84),(R (R Z5060 u78 78) u90 90),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1775,Z6366,Z1775,Z1775⟩,⟨(R u49 Z2500 49),Z7428,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3756,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1137,(R (R Z5296 u62 62) u126 126),Z1137,Z1137⟩,⟨Z1982,(R Z6885 u16 16),Z1982,Z1982⟩,⟨(R u84 Z2670 84),Z7656,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z366,Z4220,Z366,Z366⟩,⟨(R (R Z1226 u20 20) u32 32),(R (R (R Z5606 u62 62) u90 90) u126 126),(R (R Z1226 u20 20) u32 32),(R (R Z1226 u20 20) u32 32)⟩,⟨Z2089,Z7086,Z2089,Z2089⟩,Z2841⟩,⟨⟨(R u109 Z659 109),(R Z4845 u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1509,(R (R Z5805 u62 62) u126 126),Z1509,Z1509⟩,⟨(R u43 Z2248 43),(R Z7304 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3553,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,(R (R Z5120 u78 78) u90 90),Z1042,Z1042⟩,⟨Z1840,Z6722,Z1840,Z1840⟩,⟨(R u113 Z2521 113),Z7479,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z262,Z3810,Z262,Z262⟩,⟨Z1153,(R (R (R Z5441 u62 62) u90 90) u126 126),Z1153,Z1153⟩,⟨Z2017,Z6933,Z2017,Z2017⟩,⟨Z2734,Z7769,Z2734,Z2734⟩⟩,⟨⟨Z393,(R (R (R Z4506 u62 62) u91 91) u126 126),Z393,Z393⟩,⟨Z1254,(R (R Z5640 u90 90) u124 124),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7179 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u64 Z2858 64)⟩,⟨⟨Z750,Z4900,Z750,Z750⟩,⟨(R (R (R Z1570 u78 78) u90 90) u126 126),(R (R Z5845 u62 62) u126 126),(R (R (R Z1570 u78 78) u90 90) u126 126),(R (R (R Z1570 u78 78) u90 90) u126 126)⟩,⟨(R u45 Z2309 45),(R Z7332 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3601,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1093,(R (R Z5180 u78 78) u124 124),Z1093,Z1093⟩,⟨Z1875,(R Z6770 u16 16),Z1875,Z1875⟩,⟨(R u113 Z2553 113),Z7535,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3860,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1172,(R (R Z5504 u62 62) u126 126),Z1172,Z1172⟩,⟨Z2049,Z6967,Z2049,Z2049⟩,⟨Z2783,Z7789,Z2783,Z2783⟩⟩,⟨⟨Z459,(R (R Z4716 u62 62) u126 126),Z459,Z459⟩,⟨Z1312,(R Z5679 u91 91),Z1312,Z1312⟩,⟨Z2202,Z7215,Z2202,Z2202⟩,(R u49 Z2902 49)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4961 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1606 96),(R (R Z5868 u62 62) u126 126),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u45 Z2333 45),(R Z7364 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1109,(R Z5240 u90 90),Z1109,Z1109⟩,⟨(R u109 Z1930 109),Z6848,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2614 113),Z7599,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z336,(R (R Z4042 u62 62) u126 126),Z336,Z336⟩,⟨Z1192,(R (R Z5579 u62 62) u126 126),Z1192,Z1192⟩,⟨Z2066,Z7005,Z2066,Z2066⟩,Z2818⟩,⟨⟨(R u107 Z551 107),Z4805,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1385 u28 28),(R (R Z5723 u62 62) u126 126),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2227 107),Z7263,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u84 Z921 84),(R Z5007 u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6172 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2435,(R Z7392 u16 16),Z2435,Z2435⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 (R u84 Z1023 84) 92),(R (R Z5089 u78 78) u90 90),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1782,Z6458,Z1782,Z1782⟩,⟨(R u113 Z2508 113),Z7435,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3763,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1141,(R Z5304 u124 124),Z1141,Z1141⟩,⟨Z1986,Z6913,Z1986,Z1986⟩,⟨(R u49 Z2682 49),Z7665,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4248 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u96 Z1235 96),(R (R Z5622 u90 90) u124 124),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2093,Z7137,Z2093,Z2093⟩,(R u64 Z2845 64)⟩,⟨⟨(R Z665 u78 78),Z4872,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1515,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1515,Z1515⟩,⟨(R u43 Z2252 43),(R Z7311 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1064,(R (R Z5126 u78 78) u90 90),Z1064,Z1064⟩,⟨Z1849,(R Z6732 u16 16),Z1849,Z1849⟩,⟨(R u49 Z2525 49),Z7492,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z270,Z3818,Z270,Z270⟩,⟨Z1157,(R (R (R Z5452 u62 62) u91 91) u126 126),Z1157,Z1157⟩,⟨Z2022,Z6938,Z2022,Z2022⟩,⟨Z2757,Z7773,Z2757,Z2757⟩⟩,⟨⟨Z402,Z4592,Z402,Z402⟩,⟨Z1270,(R Z5649 u90 90),Z1270,Z1270⟩,⟨Z2177,(R Z7183 u16 16),Z2177,Z2177⟩,Z2869⟩,⟨⟨Z761,(R (R Z4917 u76 76) u78 78),Z761,Z761⟩,⟨Z1585,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1585,Z1585⟩,⟨(R u109 Z2316 109),(R Z7337 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 (R (R Z3286 u32 32) u62 62) 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1097,(R (R Z5187 u78 78) u124 124),Z1097,Z1097⟩,⟨Z1881,Z6784,Z1881,Z1881⟩,⟨(R u113 Z2557 113),Z7567,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z309,Z3868,Z309,Z309⟩,⟨Z1178,(R Z5513 u90 90),Z1178,Z1178⟩,⟨Z2053,Z6973,Z2053,Z2053⟩,⟨Z2787,Z7828,Z2787,Z2787⟩⟩,⟨⟨Z475,(R Z4747 u76 76),Z475,Z475⟩,⟨Z1316,(R Z5689 u91 91),Z1316,Z1316⟩,⟨Z2206,Z7232,Z2206,Z2206⟩,(R u113 Z2930 113)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4979 u76 76) u90 90) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1613,Z5994,Z1613,Z1613⟩,⟨(R u109 Z2356 109),(R Z7368 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3392⟩⟩,⟨⟨⟨Z141,Z3686,Z141,Z141⟩,⟨Z1113,(R Z5246 u90 90),Z1113,Z1113⟩,⟨Z1955,Z6852,Z1955,Z1955⟩,⟨Z2628,Z7608,Z2628,Z2628⟩⟩,⟨⟨Z349,(R Z4088 u76 76),Z349,Z349⟩,⟨Z1196,(R (R (R Z5584 u62 62) u124 124) u126 126),Z1196,Z1196⟩,⟨Z2076,Z7020,Z2076,Z2076⟩,Z2822⟩,⟨⟨(R Z587 u16 16),Z4821,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1471,Z5738,Z1471,Z1471⟩,⟨(R u107 Z2233 107),Z7274,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z936,(R (R (R Z5027 u62 62) u76 76) u126 126),Z936,Z936⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6236 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2476,Z7411,Z2476,Z2476⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1027 84),(R Z5106 u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u107 Z1815 107),Z6585,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2512 113),Z7454,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1145,(R (R Z5312 u62 62) u126 126),Z1145,Z1145⟩,⟨Z1990,(R Z6920 u16 16),Z1990,Z1990⟩,⟨(R u113 Z2712 113),Z7683,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z382,(R (R Z4362 u62 62) u126 126),Z382,Z382⟩,⟨(R u84 Z1240 84),(R Z5628 u90 90),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2099,Z7141,Z2099,Z2099⟩,(R u64 Z2849 64)⟩,⟨⟨(R Z694 u16 16),(R (R Z4881 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1519,Z5828,Z1519,Z1519⟩,⟨(R u45 Z2297 45),(R Z7320 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1071,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1071,Z1071⟩,⟨Z1856,Z6752,Z1856,Z1856⟩,⟨(R u49 Z2529 49),Z7508,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z285,Z3825,Z285,Z285⟩,⟨Z1161,(R (R Z5486 u62 62) u126 126),Z1161,Z1161⟩,⟨Z2029,Z6943,Z2029,Z2029⟩,⟨Z2764,Z7779,Z2764,Z2764⟩⟩,⟨⟨Z406,(R (R Z4644 u62 62) u126 126),Z406,Z406⟩,⟨Z1279,(R Z5654 u91 91),Z1279,Z1279⟩,⟨Z2193,Z7190,Z2193,Z2193⟩,Z2879⟩,⟨⟨Z774,(R (R Z4925 u76 76) u91 91),Z774,Z774⟩,⟨Z1590,(R (R Z5858 u62 62) u126 126),Z1590,Z1590⟩,⟨(R u109 Z2322 109),(R Z7341 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3320⟩⟩,⟨⟨⟨Z87,Z3635,Z87,Z87⟩,⟨Z1101,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1101,Z1101⟩,⟨Z1887,Z6800,Z1887,Z1887⟩,⟨(R u49 Z2576 49),Z7573,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z328,Z3883,Z328,Z328⟩,⟨Z1184,(R (R Z5518 u90 90) u124 124),Z1184,Z1184⟩,⟨Z2057,Z6978,Z2057,Z2057⟩,Z2801⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4760 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1326,(R Z5697 u91 91),Z1326,Z1326⟩,⟨(R u43 Z2214 43),Z7239,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2946⟩,⟨⟨Z883,(R (R Z4984 u76 76) u90 90),Z883,Z883⟩,⟨(R u96 Z1654 96),Z6008,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7373 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3401⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3710,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1125,(R Z5253 u91 91),Z1125,Z1125⟩,⟨Z1965,Z6863,Z1965,Z1965⟩,⟨(R Z2652 u20 20),Z7628,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z353,(R Z4120 u76 76),Z353,Z353⟩,⟨Z1200,(R (R Z5591 u90 90) u91 91),Z1200,Z1200⟩,⟨Z2080,Z7044,Z2080,Z2080⟩,Z2830⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4826 u90 90) u91 91),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1494,(R Z5744 u124 124),Z1494,Z1494⟩,⟨(R u107 Z2239 107),(R Z7295 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z960 u20 20),(R (R Z5044 u76 76) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1754,(R Z6262 u16 16),Z1754,Z1754⟩,⟨(R Z2484 u128 128),Z7417,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1016 84),(R (R (R Z5052 u62 62) u76 76) u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1771,Z6314,Z1771,Z1771⟩,⟨(R u49 Z2492 49),Z7423,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3721,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1130,(R (R Z5266 u62 62) u126 126),Z1130,Z1130⟩,⟨Z1976,Z6872,Z1976,Z1976⟩,⟨(R u84 Z2664 84),Z7653,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z360,(R Z4168 u78 78),Z360,Z360⟩,⟨(R (R Z1222 u20 20) u32 32),(R Z5601 u90 90),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2086,(R Z7060 u16 16),Z2086,Z2086⟩,Z2836⟩,⟨⟨(R u45 Z633 45),(R (R Z4835 u90 90) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1503,(R (R Z5752 u62 62) u126 126),Z1503,Z1503⟩,⟨(R u43 Z2245 43),(R Z7301 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3076 u28 28)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3546,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 (R u84 Z1033 84) 92),(R (R (R Z5115 u78 78) u90 90) u91 91),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1833,Z6592,Z1833,Z1833⟩,⟨(R u113 Z2518 113),Z7459,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3795,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1150,(R Z5435 u90 90),Z1150,Z1150⟩,⟨Z1995,(R Z6928 u16 16),Z1995,Z1995⟩,⟨(R u113 Z2720 113),Z7708,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z390,(R (R (R Z4461 u62 62) u90 90) u126 126),Z390,Z390⟩,⟨(R u96 (R u84 Z1245 84) 96),(R (R Z5635 u90 90) u124 124),(R u96 (R u84 Z1245 84) 96),(R u96 (R u84 Z1245 84) 96)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7175 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u64 Z2855 64)⟩,⟨⟨(R Z747 u16 16),(R (R Z4896 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1540 u32 32),(R (R (R Z5835 u62 62) u124 124) u126 126),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u45 Z2305 45),(R Z7328 u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1089,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1089,Z1089⟩,⟨Z1866,(R Z6765 u16 16),Z1866,Z1866⟩,⟨(R u113 Z2550 113),Z7532,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3854,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1166,(R Z5500 u124 124),Z1166,Z1166⟩,⟨Z2044,Z6962,Z2044,Z2044⟩,⟨Z2779,Z7785,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),Z4696,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z5662 u91 91),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2199,Z7200,Z2199,Z2199⟩,(R Z2891 u128 128)⟩,⟨⟨(R u96 Z813 96),(R (R (R Z4935 u62 62) u76 76) u126 126),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u96 Z1600 96),(R (R Z5864 u62 62) u126 126),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u109 Z2328 109),(R Z7351 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1106,(R Z5236 u90 90),Z1106,Z1106⟩,⟨(R u109 Z1918 109),Z6830,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2605 113),Z7584,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z333,Z3994,Z333,Z333⟩,⟨Z1189,(R (R Z5570 u62 62) u126 126),Z1189,Z1189⟩,⟨Z2063,Z7002,Z2063,Z2063⟩,Z2812⟩,⟨⟨(R u43 Z519 43),(R Z4771 u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1378,(R (R (R (R Z5705 u62 62) u91 91) u124 124) u126 126),Z1378,Z1378⟩,⟨(R u43 Z2224 43),Z7260,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z906 u20 20),(R (R Z4997 u76 76) u91 91),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u96 (R u92 Z1663 92) 96),Z6068,(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7386 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u92 (R u84 Z1020 84) 92),(R (R Z5061 u78 78) u91 91),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1777,Z6368,Z1777,Z1777⟩,⟨(R u49 Z2505 49),Z7429,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,Z3758,Z194,Z194⟩,⟨Z1138,Z5298,Z1138,Z1138⟩,⟨Z1983,Z6892,Z1983,Z1983⟩,⟨(R u84 Z2673 84),Z7657,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z369,Z4224,Z369,Z369⟩,⟨(R (R Z1227 u20 20) u32 32),(R Z5617 u90 90),(R (R Z1227 u20 20) u32 32),(R (R Z1227 u20 20) u32 32)⟩,⟨Z2090,Z7098,Z2090,Z2090⟩,(R u64 Z2842 64)⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4847 u62 62) u91 91) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1510,(R (R Z5809 u62 62) u126 126),Z1510,Z1510⟩,⟨(R u43 Z2249 43),(R Z7305 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3555,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,(R (R Z5123 u78 78) u90 90),Z1044,Z1044⟩,⟨Z1841,Z6724,Z1841,Z1841⟩,⟨Z2522,Z7483,Z2522,Z2522⟩⟩,⟨⟨Z263,Z3811,Z263,Z263⟩,⟨Z1154,(R Z5449 u91 91),Z1154,Z1154⟩,⟨Z2018,Z6934,Z2018,Z2018⟩,⟨Z2744,Z7770,Z2744,Z2744⟩⟩,⟨⟨Z394,(R (R (R Z4508 u62 62) u91 91) u126 126),Z394,Z394⟩,⟨Z1255,(R (R (R Z5641 u62 62) u90 90) u126 126),Z1255,Z1255⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7180 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2859⟩,⟨⟨Z752,(R (R (R Z4901 u62 62) u124 124) u126 126),Z752,Z752⟩,⟨Z1572,(R Z5847 u124 124),Z1572,Z1572⟩,⟨(R u45 Z2310 45),(R Z7334 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3608,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1094,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1094,Z1094⟩,⟨Z1876,(R Z6771 u16 16),Z1876,Z1876⟩,⟨(R u113 Z2554 113),Z7536,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3861,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1175,(R (R (R Z5506 u62 62) u124 124) u126 126),Z1175,Z1175⟩,⟨Z2050,Z6968,Z2050,Z2050⟩,⟨(R Z2784 u126 126),Z7791,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z463,(R (R (R Z4724 u62 62) u124 124) u126 126),Z463,Z463⟩,⟨Z1313,(R Z5683 u91 91),Z1313,Z1313⟩,⟨Z2203,Z7218,Z2203,Z2203⟩,(R u113 Z2921 113)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4964 u62 62) u76 76) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1607 96),(R (R (R Z5869 u62 62) u124 124) u126 126),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u45 Z2334 45),(R Z7365 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1110,(R Z5243 u90 90),Z1110,Z1110⟩,⟨Z1939,Z6849,Z1939,Z1939⟩,⟨(R u113 Z2616 113),Z7600,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z346,(R (R Z4044 u62 62) u126 126),Z346,Z346⟩,⟨Z1193,(R Z5581 u124 124),Z1193,Z1193⟩,⟨Z2067,Z7006,Z2067,Z2067⟩,Z2819⟩,⟨⟨(R u107 Z556 107),(R Z4810 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1466,Z5724,Z1466,Z1466⟩,⟨(R u107 Z2228 107),Z7268,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R u84 Z922 84),(R (R (R Z5010 u62 62) u76 76) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6198,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u64 Z2449 64),Z7398,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u84 Z1024 84) 92),(R Z5095 u78 78),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1784,Z6460,Z1784,Z1784⟩,⟨(R u113 Z2509 113),Z7440,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3764,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1142,(R (R Z5305 u62 62) u126 126),Z1142,Z1142⟩,⟨Z1987,(R Z6917 u16 16),Z1987,Z1987⟩,⟨(R u49 Z2688 49),Z7678,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4337,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u96 Z1236 96),(R (R (R Z5623 u62 62) u90 90) u126 126),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2094,Z7138,Z2094,Z2094⟩,Z2846⟩,⟨⟨Z688,(R (R Z4874 u62 62) u126 126),Z688,Z688⟩,⟨Z1516,(R (R Z5816 u62 62) u126 126),Z1516,Z1516⟩,⟨(R u107 Z2269 107),(R Z7312 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3153 u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1065,(R (R (R (R Z5136 u62 62) u78 78) u91 91) u126 126),Z1065,Z1065⟩,⟨Z1850,Z6739,Z1850,Z1850⟩,⟨(R u49 Z2526 49),Z7501,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z272,Z3820,Z272,Z272⟩,⟨Z1158,(R (R Z5462 u62 62) u126 126),Z1158,Z1158⟩,⟨Z2025,Z6939,Z2025,Z2025⟩,⟨(R Z2759 u62 62),Z7776,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z403,Z4600,Z403,Z403⟩,⟨Z1275,(R (R (R (R Z5650 u62 62) u90 90) u124 124) u126 126),Z1275,Z1275⟩,⟨Z2178,(R Z7184 u16 16),Z2178,Z2178⟩,Z2870⟩,⟨⟨Z764,(R (R (R Z4918 u76 76) u78 78) u124 124),Z764,Z764⟩,⟨Z1586,(R (R Z5852 u62 62) u126 126),Z1586,Z1586⟩,⟨(R u109 Z2317 109),(R Z7338 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1098,(R (R (R Z5188 u62 62) u78 78) u126 126),Z1098,Z1098⟩,⟨Z1884,Z6786,Z1884,Z1884⟩,⟨(R u113 Z2558 113),Z7569,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z310,Z3875,Z310,Z310⟩,⟨Z1179,(R Z5514 u90 90),Z1179,Z1179⟩,⟨Z2054,Z6974,Z2054,Z2054⟩,⟨Z2795,Z7844,Z2795,Z2795⟩⟩,⟨⟨Z478,(R (R (R Z4749 u62 62) u76 76) u126 126),Z478,Z478⟩,⟨Z1317,(R (R (R Z5691 u62 62) u91 91) u126 126),Z1317,Z1317⟩,⟨(R u43 Z2211 43),Z7233,(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4980 u76 76) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1614,Z5996,Z1614,Z1614⟩,⟨(R u109 Z2357 109),(R Z7370 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3394⟩⟩,⟨⟨⟨Z159,Z3688,Z159,Z159⟩,⟨Z1114,(R Z5247 u91 91),Z1114,Z1114⟩,⟨Z1956,Z6853,Z1956,Z1956⟩,⟨Z2645,Z7619,Z2645,Z2645⟩⟩,⟨⟨Z350,(R Z4092 u76 76),Z350,Z350⟩,⟨Z1197,(R (R Z5586 u62 62) u126 126),Z1197,Z1197⟩,⟨Z2077,Z7027,Z2077,Z2077⟩,Z2823⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4822,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1477,(R Z5740 u124 124),Z1477,Z1477⟩,⟨(R u107 Z2234 107),Z7283,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z957 u20 20),(R (R (R Z5034 u62 62) u76 76) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1731,(R Z6244 u16 16),Z1731,Z1731⟩,⟨Z2479,Z7412,Z2479,Z2479⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3522,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 (R u84 Z1029 84) 92),(R Z5107 u78 78),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u107 Z1818 107),Z6586,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2513 113),Z7455,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3773,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1146,(R Z5418 u90 90),Z1146,Z1146⟩,⟨Z1991,(R Z6921 u16 16),Z1991,Z1991⟩,⟨(R u113 Z2713 113),Z7697,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z383,(R (R Z4364 u62 62) u126 126),Z383,Z383⟩,⟨(R u96 Z1241 96),(R (R Z5629 u90 90) u124 124),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2100,Z7142,Z2100,Z2100⟩,(R u64 Z2851 64)⟩,⟨⟨(R Z695 u16 16),Z4885,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1524,(R (R Z5830 u62 62) u126 126),Z1524,Z1524⟩,⟨(R u45 Z2298 45),(R Z7323 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3248⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R Z5165 u78 78),Z1076,Z1076⟩,⟨Z1858,Z6755,Z1858,Z1858⟩,⟨(R u49 Z2530 49),Z7510,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z286,Z3830,Z286,Z286⟩,⟨Z1162,(R (R Z5492 u62 62) u126 126),Z1162,Z1162⟩,⟨Z2032,Z6944,Z2032,Z2032⟩,⟨Z2770,Z7780,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4666 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1280,(R Z5658 u91 91),Z1280,Z1280⟩,⟨Z2194,Z7191,Z2194,Z2194⟩,Z2885⟩,⟨⟨Z775,(R Z4926 u76 76),Z775,Z775⟩,⟨Z1591,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1591,Z1591⟩,⟨(R u109 Z2323 109),(R Z7344 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3322⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨Z1102,(R Z5209 u90 90),Z1102,Z1102⟩,⟨Z1888,Z6809,Z1888,Z1888⟩,⟨(R u49 Z2579 49),Z7574,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z329,Z3889,Z329,Z329⟩,⟨Z1185,(R (R (R Z5519 u62 62) u90 90) u126 126),Z1185,Z1185⟩,⟨Z2058,Z6980,Z2058,Z2058⟩,Z2807⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4761 u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1327,(R (R Z5699 u91 91) u124 124),Z1327,Z1327⟩,⟨(R u43 Z2216 43),Z7246,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2962⟩,⟨⟨Z900,(R (R Z4987 u76 76) u90 90),Z900,Z900⟩,⟨(R u96 (R u92 Z1656 92) 96),(R Z6040 u16 16),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7374 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3412⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3713,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1126,(R (R Z5255 u91 91) u124 124),Z1126,Z1126⟩,⟨Z1967,Z6864,Z1967,Z1967⟩,⟨(R Z2653 u20 20),Z7634,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z354,(R Z4124 u78 78),Z354,Z354⟩,⟨Z1201,(R (R Z5594 u90 90) u91 91),Z1201,Z1201⟩,⟨Z2081,Z7045,Z2081,Z2081⟩,Z2831⟩,⟨⟨Z618,(R Z4827 u90 90),Z618,Z618⟩,⟨Z1497,(R (R Z5745 u62 62) u126 126),Z1497,Z1497⟩,⟨(R u107 Z2240 107),(R Z7296 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z962,(R (R (R Z5045 u62 62) u76 76) u126 126),Z962,Z962⟩,⟨Z1755,(R Z6268 u16 16),Z1755,Z1755⟩,⟨(R Z2485 u128 128),Z7418,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u92 (R u84 Z1017 84) 92),(R (R (R (R Z5054 u62 62) u76 76) u124 124) u126 126),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1772,Z6316,Z1772,Z1772⟩,⟨(R u49 Z2495 49),Z7425,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3724,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1131,(R (R Z5283 u62 62) u126 126),Z1131,Z1131⟩,⟨Z1979,Z6874,Z1979,Z1979⟩,⟨Z2666,Z7654,Z2666,Z2666⟩⟩,⟨⟨Z363,(R (R (R Z4182 u62 62) u78 78) u126 126),Z363,Z363⟩,⟨(R (R Z1223 u20 20) u32 32),(R Z5604 u90 90),(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨Z2087,(R Z7062 u16 16),Z2087,Z2087⟩,Z2839⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4836 u62 62) u90 90) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1506,(R (R Z5794 u62 62) u126 126),Z1506,Z1506⟩,⟨(R u43 Z2246 43),(R Z7302 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R (R Z5116 u78 78) u90 90),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1837,Z6594,Z1837,Z1837⟩,⟨(R u113 Z2519 113),Z7464,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z247,Z3799,Z247,Z247⟩,⟨Z1151,(R Z5439 u90 90),Z1151,Z1151⟩,⟨Z1996,(R Z6930 u16 16),Z1996,Z1996⟩,⟨(R u113 Z2725 113),Z7714,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z391,(R (R (R Z4462 u62 62) u90 90) u126 126),Z391,Z391⟩,⟨(R u84 Z1246 84),(R (R (R Z5636 u62 62) u90 90) u126 126),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7176 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2856⟩,⟨⟨(R Z748 u16 16),(R Z4898 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1541 u32 32) u62 62),(R (R Z5837 u62 62) u126 126),(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,⟨(R u45 Z2306 45),(R Z7329 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1090,(R Z5174 u78 78),Z1090,Z1090⟩,⟨Z1870,(R Z6766 u16 16),Z1870,Z1870⟩,⟨(R u113 Z2551 113),Z7533,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z296,Z3858,Z296,Z296⟩,⟨Z1167,(R (R Z5501 u62 62) u126 126),Z1167,Z1167⟩,⟨Z2046,Z6963,Z2046,Z2046⟩,⟨(R Z2781 u126 126),Z7787,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4702 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1305 u90 90),(R Z5676 u91 91),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2200,Z7206,Z2200,Z2200⟩,(R Z2892 u128 128)⟩,⟨⟨(R u96 Z823 96),(R Z4936 u76 76),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u96 Z1601 96),(R (R (R Z5866 u62 62) u124 124) u126 126),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u45 Z2330 45),(R Z7362 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3656,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1107,(R Z5238 u90 90),Z1107,Z1107⟩,⟨(R u109 Z1924 109),Z6833,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2612 113),Z7597,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z334,Z4016,Z334,Z334⟩,⟨Z1190,(R (R Z5575 u62 62) u126 126),Z1190,Z1190⟩,⟨Z2064,Z7003,Z2064,Z2064⟩,Z2815⟩,⟨⟨(R u43 Z522 43),(R (R Z4782 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1383 u28 28),(R (R (R Z5707 u62 62) u91 91) u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2225 43),Z7261,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z907 u20 20),(R (R (R (R Z5000 u62 62) u76 76) u91 91) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u96 (R u92 Z1668 92) 96),Z6134,(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7388 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1021 84),(R Z5065 u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1780,Z6404,Z1780,Z1780⟩,⟨(R u113 Z2506 113),Z7430,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3759,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1139,(R (R Z5301 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1984,(R Z6901 u16 16),Z1984,Z1984⟩,⟨(R Z2675 u124 124),Z7658,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z372,Z4232,Z372,Z372⟩,⟨Z1230,(R Z5618 u90 90),Z1230,Z1230⟩,⟨Z2091,Z7109,Z2091,Z2091⟩,Z2843⟩,⟨⟨(R u109 Z663 109),(R Z4848 u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1513,(R Z5811 u124 124),Z1513,Z1513⟩,⟨(R u43 Z2250 43),(R Z7307 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3557,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1045,(R (R (R Z5124 u78 78) u90 90) u124 124),Z1045,Z1045⟩,⟨Z1844,Z6725,Z1844,Z1844⟩,⟨(R u49 Z2523 49),Z7484,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z267,Z3813,Z267,Z267⟩,⟨Z1155,(R Z5450 u91 91),Z1155,Z1155⟩,⟨Z2020,Z6935,Z2020,Z2020⟩,⟨Z2750,Z7771,Z2750,Z2750⟩⟩,⟨⟨Z397,(R (R Z4546 u62 62) u126 126),Z397,Z397⟩,⟨Z1258,(R (R (R Z5645 u62 62) u90 90) u126 126),Z1258,Z1258⟩,⟨Z2155,(R Z7181 u16 16),Z2155,Z2155⟩,(R u64 Z2860 64)⟩,⟨⟨Z755,(R (R Z4903 u62 62) u126 126),Z755,Z755⟩,⟨Z1583,(R (R Z5848 u62 62) u126 126),Z1583,Z1583⟩,⟨(R u45 Z2312 45),(R Z7335 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3609,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,(R Z5183 u78 78),Z1095,Z1095⟩,⟨Z1877,(R Z6772 u16 16),Z1877,Z1877⟩,⟨(R u113 Z2555 113),Z7537,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,⟨Z1176,(R (R Z5508 u62 62) u126 126),Z1176,Z1176⟩,⟨Z2051,Z6969,Z2051,Z2051⟩,⟨(R Z2785 u126 126),Z7792,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z471,(R (R Z4732 u62 62) u126 126),Z471,Z471⟩,⟨Z1314,(R (R (R Z5685 u62 62) u91 91) u126 126),Z1314,Z1314⟩,⟨Z2204,Z7223,Z2204,Z2204⟩,(R u113 Z2924 113)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4966 u76 76) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u96 Z1608 96),(R (R Z5871 u62 62) u126 126),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u45 Z2336 45),(R Z7366 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1111,(R (R Z5244 u90 90) u124 124),Z1111,Z1111⟩,⟨Z1943,Z6850,Z1943,Z1943⟩,⟨(R u113 Z2617 113),Z7601,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z347,(R (R Z4052 u76 76) u78 78),Z347,Z347⟩,⟨Z1194,(R (R Z5582 u62 62) u126 126),Z1194,Z1194⟩,⟨Z2068,Z7007,Z2068,Z2068⟩,Z2820⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z4811 u62 62) u126 126),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1467,(R (R Z5730 u62 62) u126 126),Z1467,Z1467⟩,⟨(R u107 Z2229 107),Z7270,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2999⟩,⟨⟨(R u84 Z925 84),(R Z5011 u76 76),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6200,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2457 u16 16),Z7399,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1025 84),(R (R (R Z5100 u62 62) u78 78) u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u43 Z1789 43),Z6480,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2510 113),Z7442,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3765,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1143,(R (R Z5308 u62 62) u126 126),Z1143,Z1143⟩,⟨Z1988,(R Z6918 u16 16),Z1988,Z1988⟩,⟨(R u49 Z2694 49),Z7679,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z380,Z4338,Z380,Z380⟩,⟨Z1237,(R Z5624 u90 90),Z1237,Z1237⟩,⟨Z2095,Z7139,Z2095,Z2095⟩,Z2847⟩,⟨⟨(R Z692 u16 16),Z4879,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1517,(R (R Z5821 u62 62) u126 126),Z1517,Z1517⟩,⟨(R u107 Z2270 107),(R Z7314 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3569,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1068,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1068,Z1068⟩,⟨Z1852,Z6742,Z1852,Z1852⟩,⟨(R u49 Z2527 49),Z7503,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z276,Z3821,Z276,Z276⟩,⟨Z1159,(R (R Z5479 u62 62) u126 126),Z1159,Z1159⟩,⟨Z2026,Z6941,Z2026,Z2026⟩,⟨(R Z2760 u62 62),Z7777,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z404,(R (R Z4616 u62 62) u126 126),Z404,Z404⟩,⟨Z1276,(R (R Z5651 u90 90) u124 124),Z1276,Z1276⟩,⟨Z2179,(R Z7186 u16 16),Z2179,Z2179⟩,Z2872⟩,⟨⟨Z767,(R (R (R (R Z4919 u62 62) u76 76) u78 78) u126 126),Z767,Z767⟩,⟨Z1588,(R (R Z5855 u62 62) u126 126),Z1588,Z1588⟩,⟨(R u109 Z2319 109),(R Z7339 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1099,(R Z5189 u78 78),Z1099,Z1099⟩,⟨Z1885,Z6787,Z1885,Z1885⟩,⟨Z2574,Z7570,Z2574,Z2574⟩⟩,⟨⟨Z320,Z3880,Z320,Z320⟩,⟨Z1180,(R Z5515 u90 90),Z1180,Z1180⟩,⟨Z2055,Z6976,Z2055,Z2055⟩,Z2796⟩,⟨⟨Z484,(R Z4751 u78 78),Z484,Z484⟩,⟨Z1324,(R Z5693 u91 91),Z1324,Z1324⟩,⟨(R u43 Z2212 43),Z7234,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4982 u76 76) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1618,Z5997,Z1618,Z1618⟩,⟨(R u109 Z2360 109),(R Z7371 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3395⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3707,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1115,(R Z5249 u91 91),Z1115,Z1115⟩,⟨Z1962,Z6854,Z1962,Z1962⟩,⟨(R Z2650 u20 20),Z7623,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z351,(R Z4100 u76 76),Z351,Z351⟩,⟨Z1198,(R (R Z5589 u90 90) u91 91),Z1198,Z1198⟩,⟨Z2078,Z7031,Z2078,Z2078⟩,Z2827⟩,⟨⟨(R Z589 u28 28),(R Z4823 u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1489,(R (R Z5741 u62 62) u126 126),Z1489,Z1489⟩,⟨(R u107 Z2236 107),(R Z7293 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u43 Z3015 43)⟩,⟨⟨(R Z958 u20 20),(R (R (R Z5040 u62 62) u76 76) u126 126),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1742,(R Z6248 u16 16),Z1742,Z1742⟩,⟨(R Z2482 u128 128),Z7414,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 (R u84 Z1030 84) 92),(R Z5109 u78 78),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨(R u107 Z1819 107),Z6587,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2515 113),Z7456,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1147,Z5423,Z1147,Z1147⟩,⟨Z1992,(R Z6923 u16 16),Z1992,Z1992⟩,⟨(R u113 Z2714 113),Z7700,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z384,Z4394,Z384,Z384⟩,⟨(R u96 Z1242 96),(R (R (R Z5630 u62 62) u90 90) u126 126),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2101,Z7143,Z2101,Z2101⟩,Z2852⟩,⟨⟨(R Z697 u16 16),(R (R Z4887 u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1525,(R Z5832 u124 124),Z1525,Z1525⟩,⟨(R u45 Z2299 45),(R Z7324 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R Z5166 u78 78),Z1077,Z1077⟩,⟨Z1859,Z6758,Z1859,Z1859⟩,⟨(R u49 Z2531 49),Z7514,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z289,Z3842,Z289,Z289⟩,⟨Z1163,Z5494,Z1163,Z1163⟩,⟨Z2038,Z6950,Z2038,Z2038⟩,⟨Z2772,Z7782,Z2772,Z2772⟩⟩,⟨⟨Z429,(R (R Z4668 u62 62) u126 126),Z429,Z429⟩,⟨Z1299,(R Z5659 u91 91),Z1299,Z1299⟩,⟨Z2195,Z7193,Z2195,Z2195⟩,(R Z2888 u128 128)⟩,⟨⟨Z776,(R Z4931 u76 76),Z776,Z776⟩,⟨Z1592,(R Z5861 u124 124),Z1592,Z1592⟩,⟨(R u109 Z2325 109),(R Z7345 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1103,(R (R Z5220 u62 62) u126 126),Z1103,Z1103⟩,⟨Z1889,Z6812,Z1889,Z1889⟩,⟨(R u49 Z2588 49),Z7576,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z330,(R Z3976 u76 76),Z330,Z330⟩,⟨Z1186,(R (R (R Z5530 u62 62) u91 91) u126 126),Z1186,Z1186⟩,⟨Z2059,Z6983,Z2059,Z2059⟩,Z2809⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4764 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1328 u28 28),(R (R (R Z5700 u62 62) u91 91) u126 126),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u43 Z2218 43),Z7257,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z2971 u62 62)⟩,⟨⟨Z901,(R (R (R Z4988 u76 76) u90 90) u124 124),Z901,Z901⟩,⟨(R u96 (R u92 Z1657 92) 96),Z6044,(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7375 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3417⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3715,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1127,(R (R (R Z5256 u62 62) u91 91) u126 126),Z1127,Z1127⟩,⟨Z1972,Z6869,Z1972,Z1972⟩,⟨(R Z2654 u20 20),Z7635,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z356,(R Z4156 u78 78),Z356,Z356⟩,⟨Z1204,(R (R (R Z5595 u90 90) u91 91) u124 124),Z1204,Z1204⟩,⟨Z2083,(R Z7053 u16 16),Z2083,Z2083⟩,Z2833⟩,⟨⟨(R u45 Z622 45),(R Z4830 u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1499,(R (R Z5748 u62 62) u126 126),Z1499,Z1499⟩,⟨(R u107 Z2241 107),(R Z7298 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u84 Z968 84),(R Z5046 u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1756,(R Z6280 u16 16),Z1756,Z1756⟩,⟨(R Z2486 u128 128),Z7419,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29780 ok29780)
