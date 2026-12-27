import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s38987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 6936723447322287325198) (lf 57349)) (node (lf 90068884532266470469812234) (lf 112161125400640) (lf 8781713142954398154832) (lf 90068884532266470469812234)) (node (lf 12249124504285802504260) (lf 8264979101420431556638) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1925227) (lf 9371954912317672259668) (lf 1925227) (lf 1925227))) (node (node (lf 79174032212100) (lf 3359067) (lf 1062940782262845478) (lf 79174032212100)) (node (lf 62125695672337) (lf 1135039060579942512) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353741) (lf 139646432968744) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718443) (lf 129757338665068) (lf 17114718443) (lf 17114718443))) (node (node (lf 88520417992841) (lf 837759150552727568) (lf 7231970443788607258660) (lf 88520417992841)) (node (lf 105015911211163) (lf 8855274904083629555728) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843417) (lf 8855446056262632734764) (lf 1843417) (lf 1843417)) (node (lf 2072821) (lf 1062965523153518652) (lf 2072821) (lf 2072821))) (node (node (lf 1548437) (lf 1135014319085289502) (lf 8560226092389193351210) (lf 1548437)) (node (lf 125908377247941) (lf 1135001672419213336) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 954875276826345536) (lf 1990885) (lf 1990885)) (node (lf 1148555359906676926) (lf 8707610875103090622472) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1597575) (lf 3195187) (lf 7674701296663068655630) (lf 1597575)) (node (lf 59927477755949) (lf 139646432993344) (lf 59927477755949) (lf 59927477755949)) (node (lf 61028197556239) (lf 7822338308443889827870) (lf 61028197556239) (lf 61028197556239)) (node (lf 59930564993069) (lf 950362884595482632) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 11611021451) (lf 3178857) (lf 1062946279820984368) (lf 11611021451)) (node (lf 32439284424723) (lf 954842291477086224) (lf 32439284424723) (lf 32439284424723)) (node (lf 1728659) (lf 1135020364117164072) (lf 1728659) (lf 1728659)) (node (lf 62129856716849) (lf 950352991003951142) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 1008913528579162128) (lf 8781695104366632828964) (lf 1204243)) (node (lf 1423205656064114732) (lf 9298059812248247402512) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1728667) (lf 139646432968758) (lf 1728667) (lf 1728667)) (node (lf 2023657) (lf 1099008065611399276) (lf 2023657) (lf 2023657))) (node (node (lf 8191210140627843072142) (lf 138549404860456) (lf 8707718983484380266544) (lf 8191210140627843072142)) (node (lf 1646665) (lf 123151745286168) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 1144037459110920256) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 8560081958509419560968) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 6494019607249497178132) (lf 11074084997)) (node (lf 11879669927) (lf 954875284275494988) (lf 11879669927) (lf 11879669927)) (node (lf 53331750412365) (lf 9298239963929923944478) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091621) (lf 1004417075643023374) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 17043571204107) (lf 3342703) (lf 936856485370658884) (lf 17043571204107)) (node (lf 1548453) (lf 9297870661063897497616) (lf 1548453) (lf 1548453)) (node (lf 680007) (lf 837764092986343468) (lf 680007) (lf 680007)) (node (lf 132507192074417) (lf 950373881993625642) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1745045) (lf 10939269144) (lf 8707709970787567370278) (lf 1745045)) (node (lf 69823350956087) (lf 9371900831738748370960) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832804045) (lf 954865381221597242) (lf 14832804045) (lf 14832804045)) (node (lf 17114816699) (lf 7674512142180183867400) (lf 17114816699) (lf 17114816699))) (node (node (lf 55528357437477) (lf 107214866432054) (lf 7674701321951836094524) (lf 55528357437477)) (node (lf 119311039013061) (lf 1135023662652096536) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443547845) (lf 9371900862525073948744) (lf 16443547845) (lf 16443547845)) (node (lf 3326223) (lf 7674701293364533772296) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355786375) (lf 3457357) (lf 846766900637040676) (lf 13355786375)) (node (lf 12819161231) (lf 1135020368882270286) (lf 12819161231) (lf 12819161231)) (node (lf 53331750363153) (lf 131948911968296) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 122606687879206) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 3383707) (lf 6494019616045590200356) (lf 13892706439)) (node (lf 11437512784544503480342) (lf 774698305040252944) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1826967) (lf 7600959372857044434988) (lf 1826967) (lf 1826967)) (node (lf 16846348531) (lf 1062965522348212272) (lf 16846348531) (lf 16846348531))) (node (node (lf 1302683) (lf 878296495940796446) (lf 8560081977201117233194) (lf 1302683)) (node (lf 4362575921) (lf 102258474024984) (lf 4362575921) (lf 4362575921)) (node (lf 123709622460577) (lf 9298113878533520130106) (lf 123709622460577) (lf 123709622460577)) (node (lf 1139548161054703836) (lf 6493992579054663139336) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 126455045701766) (lf 918841538850160698) (lf 8781713131959281877052) (lf 126455045701766)) (node (lf 5302231115) (lf 774706000950558750) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 8855446073854818779212) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 9003074032256896827400) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 90119) (lf 3162411) (lf 8707628892800135020558) (lf 90119)) (node (lf 12550758539) (lf 116559171977280) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323589) (lf 900806791725056030) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 9298240000213807661152) (lf 16040960235) (lf 16040960235))) (node (node (lf 109960827576454) (lf 3318163) (lf 801734202898137130) (lf 109960827576454)) (node (lf 62126769446929) (lf 1144052854756982908) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178546321) (lf 1008916274136809512) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114718415) (lf 950352990869733412) (lf 17114718415) (lf 17114718415))) (node (node (lf 114909770817679) (lf 107212047908880) (lf 8781496945983028166692) (lf 114909770817679)) (node (lf 9224227824150620029098) (lf 918813493921579024) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 679963) (lf 9372026947921477763116) (lf 679963) (lf 679963)) (node (lf 139104664461525) (lf 1098994320172548156) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1302559) (lf 107213926793256) (lf 9003074050948594499626) (lf 1302559)) (node (lf 8412670170696942895236) (lf 131948911968280) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 1144026463994478656) (lf 1990887) (lf 1990887)) (node (lf 8523849825) (lf 6936741458422261956616) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1335443) (lf 3359031) (lf 747685509006147604) (lf 1335443)) (node (lf 130304007577771) (lf 927851487487967304) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644900102929465358) (lf 9371864810638310735902) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 59930162339885) (lf 950373879711924232) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 13758734475) (lf 3309929) (lf 1062947379332612146) (lf 13758734475)) (node (lf 11289920813158002606098) (lf 1143993478645219344) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102762089264516544363790356) (lf 1135023662652096552) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584194641) (lf 950367284655325222) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013723795) (lf 1134996725959720976) (lf 8560054953404329705510) (lf 12013723795)) (node (lf 12685107373) (lf 8265060158517142978576) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956932425629850) (lf 1135020364117164086) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1908953) (lf 6272532570977943535624) (lf 1908953) (lf 1908953))) (node (node (lf 15100813457) (lf 878304193461829676) (lf 8560226095687728234544) (lf 15100813457)) (node (lf 48933166948361) (lf 954873077803057176) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693637) (lf 7600977402648716738632) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 7010564463514253410312) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1613957) (lf 3260741) (lf 6936768486617095995412) (lf 1613957)) (node (lf 12819243175) (lf 1135019269370642508) (lf 12819243175) (lf 12819243175)) (node (lf 62127843434569) (lf 837764092583575592) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091565) (lf 122606285127700) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 43432789794827) (lf 3178869) (lf 1071984265401319528) (lf 43432789794827)) (node (lf 2007205) (lf 837748699420753936) (lf 2007205) (lf 2007205)) (node (lf 974871) (lf 8264979109117012951084) (lf 974871) (lf 974871)) (node (lf 132507057660081) (lf 1098994318964588586) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3691192343) (lf 112163272884248) (lf 8707718977986822127654) (lf 3691192343)) (node (lf 69823216705567) (lf 9298239956233342550032) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810637) (lf 1144016568389730362) (lf 1810637) (lf 1810637)) (node (lf 2072701) (lf 738678308946083848) (lf 2072701) (lf 2072701))) (node (node (lf 10773348921001831055364) (lf 112163272884278) (lf 9002866895261339729980) (lf 10773348921001831055364)) (node (lf 128106595131529) (lf 1144037459110920216) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 9298239987019668127816) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 7674728314962298044424) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3440975) (lf 1044925284241702948) (lf 11208417415)) (node (lf 855780697633505422) (lf 1080980471888609364) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912858317001) (lf 900822184887795752) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503521126143666995278) (lf 122607358967856) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 26939175854089) (lf 3178881) (lf 8560054952304818077732) (lf 26939175854089)) (node (lf 33539064487979) (lf 8264916043329066860560) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076798002143725928598) (lf 9298059827641410191404) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007157) (lf 1098994319367241776) (lf 2007157) (lf 2007157))) (node (node (lf 10671579283) (lf 107212987432990) (lf 7010609518202224869418) (lf 10671579283)) (node (lf 581699) (lf 123151745089560) (lf 581699) (lf 581699)) (node (lf 1013431976714698912) (lf 9371954898024021098554) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9335178535360133824700) (lf 7674584199774221926408) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 26940786663433) (lf 1008908582051905594) (lf 8560226103384309628990) (lf 26940786663433)) (node (lf 15772262603) (lf 8264916051025648255006) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040712) (lf 9372026965513663807564) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440927) (lf 765699907113009166) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 6936777490517815869454) (lf 1106053)) (node (lf 26941055131685) (lf 131952334995520) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738501) (lf 1008893184392560670) (lf 14832738501) (lf 14832738501)) (node (lf 16846282987) (lf 950340894362599432) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171595) (lf 3473761) (lf 1044928582776586282) (lf 1171595)) (node (lf 11216124835161333661712) (lf 79167521751056) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8855378520966094717072) (lf 927853678659469352) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7584211053) (lf 950362886474530852) (lf 7584211053) (lf 7584211053))) (node (node (lf 11879587985) (lf 918841536031588368) (lf 8560145024297365651492) (lf 11879587985)) (node (lf 9224227823600260169882) (lf 1080943082922835984) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810643) (lf 1080966172666970166) (lf 1810643) (lf 1810643)) (node (lf 7986896951) (lf 1062965523690389572) (lf 7986896951) (lf 7986896951))) (node (node (lf 10551960982613777367054) (lf 13086752808) (lf 7231970450385677025328) (lf 10551960982613777367054)) (node (lf 98531217785703672605851654) (lf 1008908577555300376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 1135020364117164096) (lf 1925315) (lf 1925315)) (node (lf 8523620417) (lf 8560054936911655288840) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1409359877) (lf 3178813) (lf 855771900063236116) (lf 1409359877)) (node (lf 15906218155) (lf 1080973872671359048) (lf 15906218155) (lf 15906218155)) (node (lf 131405666967695) (lf 9371873817837565493278) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016382146554406048989228) (lf 1098994316682887176) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1679505) (lf 3244397) (lf 1044938478381236284) (lf 1679505)) (node (lf 16308920467) (lf 6862900443329807499280) (lf 16308920467) (lf 16308920467)) (node (lf 8117540287063797563540) (lf 1144037459110920232) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584161841) (lf 950356289807319082) (lf 7584161841) (lf 7584161841))) (node (node (lf 46730922074131) (lf 1143993478645571600) (lf 7674638259462424887334) (lf 46730922074131)) (node (lf 16980091053) (lf 7822347307946563190800) (lf 16980091053) (lf 16980091053)) (node (lf 8389402717) (lf 1135030259721961526) (lf 8389402717) (lf 8389402717)) (node (lf 8389615675) (lf 8559928836122088685576) (lf 8389615675) (lf 8389615675))) (node (node (lf 352291) (lf 927848737165393964) (lf 8781695110963702595632) (lf 352291)) (node (lf 99135754527527676485877828) (lf 1144024264971190296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 9298077857433082495048) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 7010609499510527197192) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3375433) (lf 8560136008302017871892) (lf 1105927)) (node (lf 16040583345) (lf 954876383787122766) (lf 16040583345) (lf 16040583345)) (node (lf 62127843434513) (lf 927836086473162792) (lf 62127843434513) (lf 62127843434513)) (node (lf 130307497500845) (lf 950362885400789012) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 87420906365063) (lf 3342709) (lf 6272640672762163413028) (lf 87420906365063)) (node (lf 16443220117) (lf 927820693310341136) (lf 16443220117) (lf 16443220117)) (node (lf 1777863) (lf 900814488306450476) (lf 1777863) (lf 1777863)) (node (lf 8892402629997261095088) (lf 1004407182319927344) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671546503) (lf 123158389325848) (lf 9002947947960004640806) (lf 10671546503)) (node (lf 12819325087) (lf 774706000279355416) (lf 12819325087) (lf 12819325087)) (node (lf 1040479) (lf 9371846811632964010042) (lf 1040479) (lf 1040479)) (node (lf 8389500989) (lf 846764700003172360) (lf 8389500989) (lf 8389500989))) (node (node (lf 1026915284114751620) (lf 131954482479158) (lf 8781532987974186729532) (lf 1026915284114751620)) (node (lf 128107668906121) (lf 774706000279437342) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 8265069198701746569292) (lf 6912794663) (lf 6912794663)) (node (lf 3227925) (lf 9002893888271801679880) (lf 3227925) (lf 3227925)))) (node (node (node (lf 40133315338247) (lf 3375445) (lf 765703206855852070) (lf 40133315338247)) (node (lf 1071961176731336846) (lf 1144030866671910996) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 123709085573321) (lf 1144016568389681192) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194347) (lf 122608164274236) (lf 16175194347) (lf 16175194347))) (node (node (lf 1225023080250851336) (lf 79169333690384) (lf 7231916400593078714404) (lf 1225023080250851336)) (node (lf 105016045559979) (lf 79169132609552) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973385241) (lf 9371864818334892130348) (lf 5973385241) (lf 5973385241)) (node (lf 1675407238955302996) (lf 1098994319501459506) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 12550627467) (lf 918841536971112478) (lf 8707709972986590625834) (lf 12550627467)) (node (lf 1613893) (lf 94561624227864) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 918844280247222336) (lf 942181) (lf 942181)) (node (lf 8523735103) (lf 9002749773083725561864) (lf 8523735103) (lf 8523735103))) (node (node (lf 57727649128485) (lf 1135009371618508858) (lf 9003056047545201262654) (lf 57727649128485)) (node (lf 1679437) (lf 837756396002263070) (lf 1679437) (lf 1679437)) (node (lf 13282160193960214593576) (lf 8855446074954330406990) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3178789) (lf 1062937482520002574) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 8560136005003482988558) (lf 1597573)) (node (lf 59926403964965) (lf 138546787147840) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 8265042151815214858270) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 1004393985495842824) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403045515) (lf 3162467) (lf 855780696961564720) (lf 10403045515)) (node (lf 16174686381) (lf 79169132363792) (lf 16174686381) (lf 16174686381)) (node (lf 696403) (lf 1144026463994478632) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 1004417077119418404) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114909770817673) (lf 954852740864573456) (lf 8560226089090658467876) (lf 114909770817673)) (node (lf 68723570860077) (lf 7600959357463881646096) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056415) (lf 116553870213174) (lf 2056415) (lf 2056415)) (node (lf 2023655) (lf 1062977070374420584) (lf 2023655) (lf 2023655))) (node (node (lf 105014166282383) (lf 123156241842216) (lf 8781496952580097933360) (lf 105014166282383)) (node (lf 15503843527) (lf 109955995140120) (lf 15503843527) (lf 15503843527)) (node (lf 1597603) (lf 1135023662652096576) (lf 1597603) (lf 1597603)) (node (lf 7584096321) (lf 6567833598545164107784) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 6936714443421567451156) (lf 4630683653)) (node (lf 15906250925) (lf 1144024267454660680) (lf 15906250925) (lf 15906250925)) (node (lf 8781650092566125265038) (lf 9371900839435329765406) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873069) (lf 1004399483456716814) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13758734469) (lf 3211631) (lf 882809991307231294) (lf 13758734469)) (node (lf 1466517) (lf 7600770206279531741200) (lf 1466517) (lf 1466517)) (node (lf 729171) (lf 94562295398444) (lf 729171) (lf 729171)) (node (lf 132507192107241) (lf 1004406082405629994) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1243039678052057092) (lf 13086556184) (lf 7010609516003201613862) (lf 1243039678052057092)) (node (lf 35738356244535) (lf 9371873810140984098832) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 1144052852273938486) (lf 15101305045) (lf 15101305045)) (node (lf 16980599019) (lf 6272559592575707807752) (lf 16980599019) (lf 16980599019))) (node (node (lf 1400995) (lf 1135001675037114412) (lf 8560136024794692288562) (lf 1400995)) (node (lf 128106595147973) (lf 1144026463994478616) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 9298086864632337252424) (lf 15638241445) (lf 15638241445)) (node (lf 3227913) (lf 8707709954294892953608) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3539273) (lf 747687708834709540) (lf 4765048839)) (node (lf 16040419495) (lf 1080977173353726030) (lf 16040419495) (lf 16040419495)) (node (lf 62128917192781) (lf 1135001672419213352) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 1098994317488193556) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671480971) (lf 3219847) (lf 7674593222366639472676) (lf 10671480971)) (node (lf 65425170161703) (lf 1134986279256391696) (lf 65425170161703) (lf 65425170161703)) (node (lf 2023635) (lf 1008900880973955116) (lf 2023635) (lf 2023635)) (node (lf 1990771) (lf 950373882396278832) (lf 1990771) (lf 1990771))) (node (node (lf 1261056275853262868) (lf 138551552344088) (lf 6936768498711723900970) (lf 1261056275853262868)) (node (lf 139650796044446) (lf 1080950779503951896) (lf 139650796044446) (lf 139650796044446)) (node (lf 2089183) (lf 9298086856935755857978) (lf 2089183) (lf 2089183)) (node (lf 139105067245805) (lf 1062937482117349384) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10847144904496058220550) (lf 102265520652346) (lf 9002947960054632546364) (lf 10847144904496058220550)) (node (lf 8560262138234951729288) (lf 954849988058611742) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 8265096220299510841420) (lf 15638257831) (lf 15638257831)) (node (lf 3375385) (lf 9002947931467330224136) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 855775199403425830) (lf 40134926082057)) (node (lf 26941055115281) (lf 1135030264486920288) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085573265) (lf 116553870213160) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735759) (lf 116012436684880) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9731956873) (lf 89619861667856) (lf 8781442902787499622436) (lf 9731956873)) (node (lf 103916399583387) (lf 837748699823554576) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272277) (lf 8265096202707324796972) (lf 15101272277) (lf 15101272277)) (node (lf 139104664576213) (lf 1004417078730031164) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1319061) (lf 1008913529518686238) (lf 8560145027595900534826) (lf 1319061)) (node (lf 97926681115943859833552900) (lf 927836086473162776) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876611) (lf 1080973869248479296) (lf 876611) (lf 876611)) (node (lf 140204578824383) (lf 7010510420318724866056) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 32438613270539) (lf 1144016568389754938) (lf 8781713136357328388164) (lf 32438613270539)) (node (lf 100344827939109294114947140) (lf 1134993975837900830) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145189) (lf 9372026966613175435342) (lf 16175145189) (lf 16175145189)) (node (lf 3309861) (lf 6936714440123032567822) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3260711) (lf 8707610878401625505806) (lf 90117)) (node (lf 10994736881380117200906) (lf 112163272884288) (lf 9003074071839315427408) (lf 10994736881380117200906)) (node (lf 14027432139) (lf 8855274911780210950174) (lf 14027432139) (lf 14027432139)) (node (lf 7449976939) (lf 9298239993616737894484) (lf 7449976939) (lf 7449976939))) (node (node (lf 900799099506311300) (lf 3391835) (lf 1071947981517602854) (lf 900799099506311300)) (node (lf 35737416572945) (lf 1144046257687216240) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085556881) (lf 918844280247222312) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773452495) (lf 134154579869812) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 97316511015049) (lf 878304191582781456) (lf 7674692301558441803812) (lf 97316511015049)) (node (lf 138001528610987) (lf 9297996761853464100880) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777865) (lf 9298167914032467279916) (lf 1777865) (lf 1777865)) (node (lf 16443547861) (lf 1062952873400983612) (lf 16443547861) (lf 16443547861))) (node (node (lf 1810581) (lf 1144003926154002462) (lf 8707800044979138199594) (lf 1810581)) (node (lf 8412670172896167502018) (lf 1144008871808172056) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 1008918473160097856) (lf 1876163) (lf 1876163)) (node (lf 1148553160883421374) (lf 8781397851398063046664) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1204363) (lf 3227955) (lf 7674728318260832927758) (lf 1204363)) (node (lf 59927477723173) (lf 139651063988288) (lf 59927477723173) (lf 59927477723173)) (node (lf 61028197523471) (lf 8265060166213724373022) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930637) (lf 1004406080123928584) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13758505099) (lf 3211625) (lf 1071953479075741744) (lf 13758505099)) (node (lf 63225878470707) (lf 1008885487810838544) (lf 63225878470707) (lf 63225878470707)) (node (lf 1744981) (lf 1144027563506122792) (lf 1744981) (lf 1744981)) (node (lf 7584194665) (lf 1004399485067329574) (lf 7584194665) (lf 7584194665))) (node (node (lf 3422724115) (lf 1080953530431176720) (lf 8781713118765142343716) (lf 3422724115)) (node (lf 1423205656265465900) (lf 9371846788543219826704) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 2056395) (lf 1135017065582231606) (lf 2056395) (lf 2056395)) (node (lf 16443580633) (lf 720654014831771656) (lf 16443580633) (lf 16443580633))) (node (node (lf 8191210140077751713934) (lf 138551552344104) (lf 7674728336952530599984) (lf 8191210140077751713934)) (node (lf 40136939708425) (lf 131948912050200) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 1135039055815114816) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 8707655911099364409352) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 6936741465019331723284) (lf 13221568645)) (node (lf 12819243179) (lf 1008918479804039244) (lf 12819243179) (lf 12819243179)) (node (lf 62127843434573) (lf 9372026940224896368670) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823949) (lf 1062965520066510862) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 43431850270731) (lf 3441009) (lf 1062957274937262148) (lf 43431850270731)) (node (lf 1548437) (lf 9371657637358869921808) (lf 1548437) (lf 1548437)) (node (lf 679959) (lf 7379535393577343860780) (lf 679959) (lf 679959)) (node (lf 132507191877809) (lf 1044951123436044330) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295408773) (lf 13086752792) (lf 8781496947082539794470) (lf 14295408773)) (node (lf 69823350956063) (lf 8855446040869469945872) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980353237) (lf 1008908577555349562) (lf 16980353237) (lf 16980353237)) (node (lf 16846315707) (lf 8559955857719852957704) (lf 16846315707) (lf 16846315707))) (node (node (lf 10773096719422698307588) (lf 10939269174) (lf 8560145037491505184828) (lf 10773096719422698307588)) (node (lf 128107132035269) (lf 1144030862041055256) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 8855446071655795523656) (lf 16443547813) (lf 16443547813)) (node (lf 3375377) (lf 8560145008904202862600) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134610055) (lf 3539277) (lf 855774099891798052) (lf 10134610055)) (node (lf 16040583335) (lf 1144027568137027662) (lf 16040583335) (lf 16040583335)) (node (lf 62127843385361) (lf 138546787041320) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574799) (lf 116009886548010) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892837519) (lf 3441023) (lf 6936741473815424745508) (lf 13892837519)) (node (lf 1531963) (lf 7379472327789397770256) (lf 1531963) (lf 1531963)) (node (lf 2023623) (lf 7822320301741961707564) (lf 2023623) (lf 2023623)) (node (lf 16577880243) (lf 1062972119417978928) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 837759151492251678) (lf 8707655929791062081578) (lf 1269907)) (node (lf 1441187619047702576) (lf 4295295000) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1013431976714764496) (lf 9371900854828492554298) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1139548161054703804) (lf 6936714436824497684488) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 26940786663461) (lf 927843788759089210) (lf 9003074060844199149628) (lf 26940786663461)) (node (lf 7181279307) (lf 6862963501421172195358) (lf 7181279307) (lf 7181279307)) (node (lf 9076870068535266164902) (lf 9298167931624653324364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522841) (lf 6936642382528994508814) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 155655) (lf 3195179) (lf 6936768483318561112078) (lf 155655)) (node (lf 15772115115) (lf 116561319460928) (lf 15772115115) (lf 15772115115)) (node (lf 14027432133) (lf 918821190502973470) (lf 14027432133) (lf 14027432133)) (node (lf 16846266603) (lf 9372026976508780085344) (lf 16846266603) (lf 16846266603))) (node (node (lf 109960827576452) (lf 3375457) (lf 846770199171924010) (lf 109960827576452)) (node (lf 11215908654132547092496) (lf 1144052852273938499) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 132506252353681) (lf 1080973869248479272) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372026984762366017742) (lf 1004396186398179364) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805715081) (lf 900799095143686160) (lf 9002857874867945439268) (lf 10805715081)) (node (lf 9224227824150620029082) (lf 927820693310537744) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 614427) (lf 9372080991117006307372) (lf 614427) (lf 614427)) (node (lf 16980549861) (lf 1044957721847988286) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551960965571011592206) (lf 10939187240) (lf 6936777509209513541680) (lf 10551960965571011592206)) (node (lf 8412670172895966150788) (lf 138546787041304) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 954876376337989696) (lf 1892547) (lf 1892547)) (node (lf 8523849793) (lf 7010528434717234380808) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1597587) (lf 3424567) (lf 765699907515662356) (lf 1597587)) (node (lf 11611234469) (lf 954873085252239432) (lf 11611234469) (lf 11611234469)) (node (lf 100949364644900102929432590) (lf 8265069173412979130398) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 1004417075240370184) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1187973) (lf 3342697) (lf 855787294031331388) (lf 1187973)) (node (lf 11289920815357025861650) (lf 711647908646338576) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102762974726248130400632852) (lf 1144030862041055272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194609) (lf 1044957720237375526) (lf 7584194609) (lf 7584194609))) (node (node (lf 12013756563) (lf 1134986279256612880) (lf 8707628905994274553894) (lf 12013756563)) (node (lf 139100906021037) (lf 8855355968876922372112) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810525) (lf 1080980466318344246) (lf 1810525) (lf 1810525)) (node (lf 135256306680024) (lf 6493893499862860808200) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 123156108132496) (lf 94568939257900) (lf 8707800048277673082928) (lf 123156108132496)) (node (lf 57729259970569) (lf 1008916274136809496) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 7822338331533634011208) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 7674647250169005228040) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 7674638249566820237332) (lf 11074183301)) (node (lf 11879637135) (lf 1144026466477916236) (lf 11879637135) (lf 11879637135)) (node (lf 44535523123217) (lf 94562295316520) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057627309) (lf 950350790772703252) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 43432789794823) (lf 3228021) (lf 1099005863165591656) (lf 43432789794823)) (node (lf 2007189) (lf 79169132494864) (lf 2007189) (lf 2007189)) (node (lf 103367511432038938879508502) (lf 8855274919476792344620) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132506789224625) (lf 950357389721616432) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080563219) (lf 113260637044760) (lf 9002866883166711824422) (lf 2080563219)) (node (lf 69823216672799) (lf 9372026932528314974224) (lf 69823216672799) (lf 69823216672799)) (node (lf 2072797) (lf 8265042167208377647162) (lf 2072797) (lf 2072797)) (node (lf 8389615677) (lf 747685508200841224) (lf 8389615677) (lf 8389615677))) (node (node (lf 10773348923200854310916) (lf 123156241842230) (lf 7674728343549600366652) (lf 10773348923200854310916)) (node (lf 128107668971721) (lf 1135039055815114776) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944167) (lf 9372026963314640552008) (lf 7449944167) (lf 7449944167)) (node (lf 3490065) (lf 8560172030501967134728) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 1062939682751217700) (lf 13356032135)) (node (lf 1071961176731369638) (lf 1135023665269669972) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 123709085573325) (lf 1008908577555300392) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503584177088541573198) (lf 116010423418930) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 44531361898505) (lf 3244417) (lf 8707628904894762926116) (lf 44531361898505)) (node (lf 67624059232299) (lf 8855211853688846254096) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777753) (lf 9371846803936382615596) (lf 1777753) (lf 1777753)) (node (lf 1675407238955417700) (lf 1099000916437008432) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10671579275) (lf 900809546275553310) (lf 7231970447087142141994) (lf 10671579275)) (node (lf 1614019) (lf 131948911853592) (lf 1614019) (lf 1614019)) (node (lf 1013431976446263456) (lf 9298239979323086733370) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1139544861982818492) (lf 8560027915313891016712) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 57727649128487) (lf 1008913531397734458) (lf 8707800055974254477374) (lf 57727649128487)) (node (lf 15772278987) (lf 8855211861385427648542) (lf 15772278987) (lf 15772278987)) (node (lf 13282160193960349040680) (lf 9372081008709192351820) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473695) (lf 792721504877281294) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 7010609502809062080526) (lf 1138821)) (node (lf 33538393350187) (lf 131954482479168) (lf 33538393350187) (lf 33538393350187)) (node (lf 15906480325) (lf 1080950779504230430) (lf 15906480325) (lf 15906480325)) (node (lf 16040943819) (lf 116009215262728) (lf 16040943819) (lf 16040943819))) (node (node (lf 1269899) (lf 3490145) (lf 1062942981286101034) (lf 1269899)) (node (lf 11216124835161333628944) (lf 774698303697911824) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8855446076609906966672) (lf 1008918473160097832) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856946257) (lf 1004406082002976804) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14027071633) (lf 927831143100301328) (lf 8707718976887310499876) (lf 14027071633)) (node (lf 1548349) (lf 1134986279256588304) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 1144016568389681206) (lf 1810635) (lf 1810635)) (node (lf 8523800631) (lf 1098994320709419076) (lf 8523800631) (lf 8523800631))) (node (node (lf 86441664369572064459407374) (lf 109962102112296) (lf 7674692308155511570480) (lf 86441664369572064459407374)) (node (lf 13893181639) (lf 1080966172666970136) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 1144027563506122816) (lf 1925283) (lf 1925283)) (node (lf 8389533793) (lf 8707628889501600137224) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 2483101701) (lf 3244349) (lf 1062937482922655764) (lf 2483101701)) (node (lf 11879686309) (lf 1080973874818842696) (lf 11879686309) (lf 11879686309)) (node (lf 8781650092566125297862) (lf 8265096195010743402526) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016824868412175078228012) (lf 950340894765252622) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13758734481) (lf 3309933) (lf 1062952876890751036) (lf 13758734481)) (node (lf 1089973376418857106) (lf 711647910256951312) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002018649834406036) (lf 1135039055815114792) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129454063665) (lf 1004399485335765034) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46730922074117) (lf 1144021517400522768) (lf 8560081975002093977638) (lf 46730922074117)) (node (lf 2072765) (lf 8265069165716397735952) (lf 2072765) (lf 2072765)) (node (lf 6241820749) (lf 1144037459110920246) (lf 6241820749) (lf 6241820749)) (node (lf 8523833403) (lf 8707502788712033533960) (lf 8523833403) (lf 8523833403))) (node (node (lf 417827) (lf 1008900885470511148) (lf 8781713125362212110384) (lf 417827)) (node (lf 99135164195684672269221896) (lf 954875276826345496) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709733) (lf 9371864833728054919240) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 7231970428395444469768) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3408201) (lf 8707709960891962720276) (lf 1006706695)) (node (lf 16040468623) (lf 1008919577168183374) (lf 16040468623) (lf 16040468623)) (node (lf 53331750395977) (lf 954857684640038952) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 950373880517230612) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731956871) (lf 3252619) (lf 6494001601647080685604) (lf 9731956871)) (node (lf 16443023509) (lf 954842291477217296) (lf 16443023509) (lf 16443023509)) (node (lf 2023641) (lf 918828887084367916) (lf 2023641) (lf 2023641)) (node (lf 1085498367919390896) (lf 950367285326413872) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 86871553228934) (lf 131952334995480) (lf 8707908129171172032550) (lf 86871553228934)) (node (lf 17114325179) (lf 86865713807384) (lf 17114325179) (lf 17114325179)) (node (lf 778271) (lf 8855355991966666555450) (lf 778271) (lf 778271)) (node (lf 8389369917) (lf 882793497022201864) (lf 8389369917) (lf 8389369917))) (node (node (lf 1368103) (lf 138549404860470) (lf 8560226102284798001212) (lf 1368103)) (node (lf 8560262142083443769540) (lf 86865713889310) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 8855365009061525962828) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 8560226073697495678984) (lf 3277077) (lf 3277077)))) (node (node (node (lf 22541666230281) (lf 3391829) (lf 792724804620124198) (lf 22541666230281)) (node (lf 1071961176328683662) (lf 1080987066810892384) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132505178595529) (lf 109955995140136) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735783) (lf 116011228725310) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1225023082331250702) (lf 734173610343907344) (lf 7674638258362913259556) (lf 1225023082331250702)) (node (lf 138001528627387) (lf 954842291477331984) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510288969) (lf 8855364991469339918380) (lf 6510288969) (lf 6510288969)) (node (lf 16980549875) (lf 1004407183125233724) (lf 16980549875) (lf 16980549875))) (node (node (lf 1319067) (lf 927848736225869854) (lf 8781496949281563050026) (lf 1319067)) (node (lf 46734412161093) (lf 837764092583575576) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 927851479636181056) (lf 876647) (lf 876647)) (node (lf 115457101795695841518534718) (lf 6272640657369000624136) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57727112224777) (lf 1135014320964337722) (lf 8560226106682844512324) (lf 57727112224777)) (node (lf 59928551710789) (lf 86865714003998) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145191) (lf 9298167932724164952142) (lf 16175145191) (lf 16175145191)) (node (lf 3195173) (lf 6125057700878335901710) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3244337) (lf 8707709957593427836942) (lf 1138823)) (node (lf 59927477723179) (lf 138551552344128) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523139655) (lf 8855337962174994251806) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224444023324234301610) (lf 950352988990685192) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 3195235) (lf 882802294725836848) (lf 11476885643)) (node (lf 16174686353) (lf 900799095143333904) (lf 16174686353) (lf 16174686353)) (node (lf 1745107) (lf 954876376337989672) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 1044957720103157796) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114910844559497) (lf 954870333050617872) (lf 8707800041680603316260) (lf 114910844559497)) (node (lf 68723839311917) (lf 7822320286348798918672) (lf 68723839311917) (lf 68723839311917)) (node (lf 1826971) (lf 123151745286198) (lf 1826971) (lf 1826971)) (node (lf 17114783987) (lf 1071984268823871592) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191075032088930599054) (lf 123158389325864) (lf 9002857881465015205936) (lf 8191075032088930599054)) (node (lf 13893165191) (lf 112155286831128) (lf 13893165191) (lf 13893165191)) (node (lf 8929278100447367282850) (lf 1144030862041055296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1729451534465237056) (lf 6936768480020026228744) (lf 1729451534465237056) (lf 1729451534465237056)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 7674584206371291693076) (lf 4630814725)) (node (lf 15906218149) (lf 1144024269602144328) (lf 15906218149) (lf 15906218149)) (node (lf 8781650092016033906830) (lf 8855446048566051340318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127639757) (lf 950362884998135822) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1679533) (lf 3244399) (lf 936853186835775550) (lf 1679533)) (node (lf 2007219) (lf 7822131135164449013776) (lf 2007219) (lf 2007219)) (node (lf 729159) (lf 1008900880973873196) (lf 729159) (lf 729159)) (node (lf 132507192107217) (lf 950363986388828202) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1243039678253408260) (lf 13086670872) (lf 7231970444888118886438) (lf 1243039678253408260)) (node (lf 35738356244511) (lf 8265096187314162008080) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305037) (lf 900822184887844922) (lf 15101305037) (lf 15101305037)) (node (lf 16980598971) (lf 6493920521460625080328) (lf 16980598971) (lf 16980598971))) (node (node (lf 1466531) (lf 1135014320024813612) (lf 8707709977384637136946) (lf 1466531)) (node (lf 128107132035271) (lf 1135020364117164056) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 9371873840927309676616) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 8781496930589865377800) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3375437) (lf 765702107344224292) (lf 9597689991)) (node (lf 12819193999) (lf 1135020364117164067) (lf 12819193999) (lf 12819193999)) (node (lf 53331750395921) (lf 1144008871808172072) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368015970476) (lf 116009483894820) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 113810124955787) (lf 3416479) (lf 8560036937906308562980) (lf 113810124955787)) (node (lf 11437260579116744491030) (lf 1143993478645350416) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728663) (lf 1080958476085624876) (lf 1728663) (lf 1728663)) (node (lf 7852679219) (lf 1004417077924724784) (lf 7852679219) (lf 7852679219))) (node (node (lf 1261056275853262856) (lf 139648916504600) (lf 7010555475006696325162) (lf 1261056275853262856)) (node (lf 35738356260913) (lf 1134993975837704216) (lf 35738356260913) (lf 35738356260913)) (node (lf 1826975) (lf 9371873833230728282170) (lf 1826975) (lf 1826975)) (node (lf 139104664527069) (lf 1098966279136378888) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88859811120682653817520134) (lf 107214866481210) (lf 8707908141265799938108) (lf 88859811120682653817520134)) (node (lf 8560262142083443769480) (lf 1008893184392364062) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 8855392030659290234956) (lf 16577847527) (lf 16577847527)) (node (lf 3408153) (lf 8707908112678497615880) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79791760605864921497911300) (lf 3408215) (lf 882796797167697958) (lf 79791760605864921497911300)) (node (lf 62125695672361) (lf 1144037461594194016) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178595473) (lf 123151745286184) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114734831) (lf 122609506451536) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805715087) (lf 79169333821456) (lf 9002803831672416895012) (lf 10805715087)) (node (lf 138001394393259) (lf 7379535378184181071888) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564368585) (lf 8855392013067104190508) (lf 14564368585) (lf 14564368585)) (node (lf 16980549875) (lf 1044951124644003900) (lf 16980549875) (lf 16980549875))) (node (node (lf 12684894357) (lf 1080953531370700830) (lf 8707718980185845383210) (lf 12684894357)) (node (lf 117111747322053) (lf 954857684640038936) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 1135017065582231616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310388927) (lf 7231871349203642138632) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10994520700901422022666) (lf 1144021520219095098) (lf 8707908152260916215888) (lf 10994520700901422022666)) (node (lf 12249052440094493458500) (lf 1144001175226859550) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15638241481) (lf 9372081009808703979598) (lf 15638241481) (lf 15638241481)) (node (lf 3326245) (lf 7010501416418004992014) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 6936741461720796839950) (lf 155653)) (node (lf 12550774955) (lf 113260637044800) (lf 8781713156148537688168) (lf 12550774955)) (node (lf 13758980293) (lf 9297996769550045495326) (lf 13758980293) (lf 13758980293)) (node (lf 7315742763) (lf 9372026969911710318676) (lf 7315742763) (lf 7315742763))) (node (node (lf 900799099506311300) (lf 3440987) (lf 1098969579281874982) (lf 900799099506311300)) (node (lf 62126769446953) (lf 1144046259834699888) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353737) (lf 927851479636181032) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718439) (lf 134155385176180) (lf 17114718439) (lf 17114718439))) (node (node (lf 114908697059465) (lf 89619861864464) (lf 8560136017098110894116) (lf 114908697059465)) (node (lf 138001260109995) (lf 9371783738148436525072) (lf 138001260109995) (lf 138001260109995)) (node (lf 761931) (lf 9371954890327439704108) (lf 761931) (lf 761931)) (node (lf 2007269) (lf 1062972120223285308) (lf 2007269) (lf 2007269))) (node (node (lf 1810621) (lf 1144021518340046878) (lf 8707908131370195288106) (lf 1810621)) (node (lf 7822338331541218279556) (lf 4295409688) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 1080976068271767616) (lf 1876131) (lf 1876131)) (node (lf 9408965512754617893054) (lf 6494019600652427411464) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335435) (lf 3277107) (lf 8707908115977032499214) (lf 1335435)) (node (lf 11068316686594672508964) (lf 918844288233209928) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 100949364644900102929465414) (lf 8855355976573503766558) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930605) (lf 1004407179635572744) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1417355) (lf 3228009) (lf 1098975076840013872) (lf 1417355)) (node (lf 11289668611578869858322) (lf 1080943082922508304) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327135043605) (lf 1008922871206674472) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695761) (lf 950362886608748582) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10134659219) (lf 1080943082922860560) (lf 9003074047650059616292) (lf 10134659219)) (node (lf 1548475) (lf 7600977371862391160848) (lf 1548475) (lf 1548475)) (node (lf 1663131) (lf 1144024264971190326) (lf 1663131) (lf 1663131)) (node (lf 2007273) (lf 6051171642093026263048) (lf 2007273) (lf 2007273))) (node (node (lf 10805829777) (lf 139648916504616) (lf 8560172052492199690288) (lf 10805829777)) (node (lf 57729796874309) (lf 138546787123224) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 1144046255204073536) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 8781442887394336833544) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1220741) (lf 3195205) (lf 7674611227969055965204) (lf 1220741)) (node (lf 11879669903) (lf 1080976073842098252) (lf 11879669903) (lf 11879669903)) (node (lf 44535523155985) (lf 9372080983420424912926) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057823917) (lf 1098994317085540366) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 17043571204103) (lf 3457393) (lf 1062963872007028816) (lf 17043571204103)) (node (lf 2007229) (lf 774698303698042896) (lf 2007229) (lf 2007229)) (node (lf 974919) (lf 7527109346167288709164) (lf 974919) (lf 974919)) (node (lf 132507057856721) (lf 1062965521945559082) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 109962102112280) (lf 9002857875967457067046) (lf 1237015)) (node (lf 34638576148511) (lf 9298167898639304491024) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810645) (lf 1080966172667019322) (lf 1810645) (lf 1810645)) (node (lf 16846250171) (lf 8707529810309797806088) (lf 16846250171) (lf 16846250171))) (node (node (lf 10773348923201055662114) (lf 13086752822) (lf 8707718990081450033212) (lf 10773348923201055662114)) (node (lf 114912455598217) (lf 1080987063388209176) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 9298167929425630068808) (lf 15369543845) (lf 15369543845)) (node (lf 3408145) (lf 8707718961494147710984) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 882795697656070180) (lf 11208351879)) (node (lf 16040386703) (lf 1008922877850550356) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192721) (lf 139646432886824) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438324303) (lf 122606956314666) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7600770206283894702214) (lf 3506559) (lf 7010528450110397169700) (lf 7600770206283894702214)) (node (lf 34638710399027) (lf 7527046280379342618640) (lf 34638710399027) (lf 34638710399027)) (node (lf 1630359) (lf 8265042159511796252716) (lf 1630359) (lf 1630359)) (node (lf 16846315699) (lf 1071972721602969648) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269899) (lf 878304192522305566) (lf 9002803834970951778346) (lf 1269899)) (node (lf 1597507) (lf 112155286634520) (lf 1597507) (lf 1597507)) (node (lf 8302034753247350751392) (lf 8855446063959214129210) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1139548161054572732) (lf 7010501413119470108680) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 22542605918217) (lf 927848738104918074) (lf 7674728344649111994430) (lf 22542605918217)) (node (lf 7181295691) (lf 774706001621647390) (lf 7181295691) (lf 7181295691)) (node (lf 1908841) (lf 9371954907919625748556) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 738678309348737038) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548883) (lf 3244331) (lf 7231916388498450808846) (lf 548883)) (node (lf 8633913990596238000266) (lf 123156241842240) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832771277) (lf 927828389891932190) (lf 14832771277) (lf 14832771277)) (node (lf 15906726091) (lf 9372081019704308629600) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 3408225) (lf 882798996190953514) (lf 1138699)) (node (lf 11216124835161333661736) (lf 1144052856904466556) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8855446076609906966728) (lf 1135017065582231592) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1974385) (lf 950356289404665892) (lf 1974385) (lf 1974385))) (node (node (lf 11879456905) (lf 918823943845543952) (lf 7231979450987862016036) (lf 11879456905)) (node (lf 9224227824150619963546) (lf 954842291477413904) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608356753915930) (lf 102258876825654) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549845) (lf 1062972120357503038) (lf 16980549845) (lf 16980549845))) (node (node (lf 10551960982613777399830) (lf 102265520603176) (lf 8560090987698906873904) (lf 10551960982613777399830)) (node (lf 1630279) (lf 102258876825624) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 1008919572671742016) (lf 1892515) (lf 1892515)) (node (lf 8523751521) (lf 7231889363602151653384) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 792721505279934484) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 1008916278633300040) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967755) (lf 8855364983772758523934) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824881924623630630988) (lf 1044957718224109576) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11611021445) (lf 3178861) (lf 882808891795603516) (lf 11611021445)) (node (lf 12550824083) (lf 6346391609265000529936) (lf 12550824083) (lf 12550824083)) (node (lf 134704470204565) (lf 1080987063388209192) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722499121) (lf 1062965521677123622) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7748434236364146507923) (lf 1135014318145765392) (lf 6936768496512700645414) (lf 7748434236364146507923)) (node (lf 16980091067) (lf 9298077826646756917264) (lf 16980091067) (lf 16980091067)) (node (lf 6510321749) (lf 1135023662652096566) (lf 6510321749) (lf 6510321749)) (node (lf 2056315) (lf 6936615357632695353352) (lf 2056315) (lf 2056315))) (node (node (lf 303139) (lf 107213926957100) (lf 9002947953457562779696) (lf 303139)) (node (lf 57729796874249) (lf 1080973869248479256) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 8265060189303468556360) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 8560090965708674318344) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 8707655917696434176020) (lf 13221666949)) (node (lf 16040468647) (lf 1144026468625399884) (lf 16040468647) (lf 16040468647)) (node (lf 62128917192783) (lf 900814488306286632) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590605) (lf 950352989795991572) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9961593089371192508422) (lf 3277173) (lf 1071986464424575084) (lf 9961593089371192508422)) (node (lf 12684927125) (lf 900799095143464976) (lf 12684927125) (lf 12684927125)) (node (lf 1777875) (lf 9297996777246626889772) (lf 1777875) (lf 1777875)) (node (lf 1085498367919587536) (lf 950362887279837232) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3691241495) (lf 113262784528408) (lf 7674728331454972461094) (lf 3691241495)) (node (lf 11732696719620923932726) (lf 9372080975723843518480) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 794719) (lf 8855337977568157040698) (lf 794719) (lf 794719)) (node (lf 8389566573) (lf 765699906710355976) (lf 8389566573) (lf 8389566573))) (node (node (lf 15369347237) (lf 123158389325878) (lf 8560172059089269456956) (lf 15369347237)) (node (lf 119311039013001) (lf 1144046255204073496) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274535) (lf 9372081006510169096264) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 8707745983091911983112) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3539279) (lf 1071946882005975076) (lf 7305658333200028598407)) (node (lf 1071953479747289230) (lf 1135023667417153620) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132505178595533) (lf 1080966172666970152) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503584177088541540430) (lf 122607493185586) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 44533509398543) (lf 139651063988259) (lf 6936768495413189017636) (lf 44533509398543)) (node (lf 34638576115755) (lf 9297933711458680799248) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288981) (lf 8265060173910305767468) (lf 6510288981) (lf 6510288981)) (node (lf 1675403390463279188) (lf 950362887414054962) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 12550660251) (lf 900827138461597726) (lf 7674692304856976687146) (lf 12550660251)) (node (lf 1630403) (lf 138546786926616) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 9372026955618059157562) (lf 843877) (lf 843877)) (node (lf 2089087) (lf 8707601867903835865096) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241161) (lf 1080966176089964602) (lf 8707908142365311565886) (lf 57727112241161)) (node (lf 13893197963) (lf 9297933719155262193694) (lf 13893197963) (lf 13893197963)) (node (lf 108807456308923179341512744) (lf 9298113889528636407886) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490079) (lf 846764700405825550) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 7231970431693979353102) (lf 1204357)) (node (lf 59926672416811) (lf 138546787123235) (lf 59926672416811) (lf 59926672416811)) (node (lf 15906611405) (lf 1134993975837982750) (lf 15906611405) (lf 15906611405)) (node (lf 16040943787) (lf 122606285029384) (lf 16040943787) (lf 16040943787))) (node (node (lf 1400971) (lf 3514795) (lf 1098971778305130538) (lf 1400971)) (node (lf 91882494649641645356941328) (lf 79168461275152) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8855446076609906933904) (lf 1080976068271767592) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946225) (lf 1004407181514620964) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14027202705) (lf 927820693310562320) (lf 7674728330355460833316) (lf 14027202705)) (node (lf 35738222026797) (lf 1143993478645547024) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056413) (lf 109955995140150) (lf 2056413) (lf 2056413)) (node (lf 2023667) (lf 1098994321514725456) (lf 2023667) (lf 2023667))) (node (node (lf 88521357582479) (lf 109964249595944) (lf 8560136023695180660784) (lf 88521357582479)) (node (lf 15503794375) (lf 1135009369000722456) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 1008922871206674496) (lf 1990851) (lf 1990851)) (node (lf 8389533761) (lf 8781415865796572561416) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 4630585349) (lf 3277117) (lf 6125057704176870785044) (lf 4630585349)) (node (lf 12685025453) (lf 1135017068199903304) (lf 12685025453) (lf 12685025453)) (node (lf 8191291231262545068174) (lf 8855392005370522796062) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824881924623227781164) (lf 122606285078542) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1417349) (lf 3342701) (lf 1071960076145508412) (lf 1417349)) (node (lf 1548467) (lf 7379409277394614468624) (lf 1548467) (lf 1548467)) (node (lf 9002984002601856041108) (lf 1144046255204073512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7583965233) (lf 950357389318963242) (lf 7583965233) (lf 7583965233))) (node (node (lf 1243006692703223812) (lf 89620801110040) (lf 6936777503711955402790) (lf 1243006692703223812)) (node (lf 16980091053) (lf 8855364976076177129488) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 1135039055815114806) (lf 8389369941) (lf 8389369941)) (node (lf 17114833147) (lf 720657313366704136) (lf 17114833147) (lf 17114833147))) (node (node (lf 1351843) (lf 1008913530458210348) (lf 9003074054247129382960) (lf 1351843)) (node (lf 99135754527527676485877768) (lf 1080976068271767576) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443580645) (lf 8265069196502723313736) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 7674692286165279014920) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3424585) (lf 7674728321559367811092) (lf 2617319431)) (node (lf 12819194023) (lf 1008919579315667022) (lf 12819194023) (lf 12819194023)) (node (lf 62127843418185) (lf 1008900880973791272) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167116) (lf 1044951121959649300) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671497359) (lf 3449251) (lf 6936723459416915230756) (lf 10671497359)) (node (lf 1098981675118133396) (lf 1008885487810969616) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1777815) (lf 927836086473326636) (lf 1777815) (lf 1777815)) (node (lf 1085498367650955440) (lf 1004410480854859824) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 13745439023113) (lf 131954482479128) (lf 8781695105466144456742) (lf 13745439023113)) (node (lf 140200551866527) (lf 900806791724777496) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843423) (lf 9298077849736501100602) (lf 1843423) (lf 1843423)) (node (lf 68727329366077) (lf 936836692550746120) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10846928731713944436742) (lf 139648916504630) (lf 8707800054874742849596) (lf 10846928731713944436742)) (node (lf 7969930299079227113608) (lf 900806791724859422) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 9298086866831360507980) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 8707800026287440527368) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40133852274697) (lf 3424597) (lf 801732003874881574) (lf 40133852274697)) (node (lf 1450033) (lf 1080987068958376032) (lf 1450033) (lf 1450033)) (node (lf 114912858284177) (lf 112155286831144) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192058063) (lf 122608298491966) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10035389090457605750792) (lf 711647910458277904) (lf 8560081973902582349860) (lf 10035389090457605750792)) (node (lf 103916399648939) (lf 1080943082922754064) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288921) (lf 9298086849239174463532) (lf 6510288921) (lf 6510288921)) (node (lf 16443662549) (lf 950367286131720252) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269909) (lf 954852741804097566) (lf 9002857878166480322602) (lf 1269909)) (node (lf 97926681079912863791333380) (lf 94562295316504) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 954873077803057216) (lf 942183) (lf 942183)) (node (lf 140204578889967) (lf 6494001586253917896712) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 57727649128457) (lf 1144016568389681187) (lf 8707800059272789360708) (lf 57727649128457)) (node (lf 59928820162629) (lf 1008893184392478750) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789404873) (lf 9371954909019137376334) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227941) (lf 6272631653468280750094) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3326257) (lf 8781496933888400261134) (lf 1204359)) (node (lf 33538393350181) (lf 139646432968739) (lf 33538393350181) (lf 33538393350181)) (node (lf 61028331806791) (lf 9298059819944828796958) (lf 61028331806791) (lf 61028331806791)) (node (lf 1941613) (lf 950356287525617672) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 3228003) (lf 936845490254381104) (lf 13624500363)) (node (lf 131953275011216) (lf 918813493921251344) (lf 131953275011216) (lf 131953275011216)) (node (lf 1728707) (lf 1008919572671741992) (lf 1728707) (lf 1728707)) (node (lf 7584211025) (lf 1062965521542905892) (lf 7584211025) (lf 7584211025))) (node (node (lf 114910844690577) (lf 1008895936393117712) (lf 9002947946860493013028) (lf 114910844690577)) (node (lf 1423172670715281452) (lf 8265042144118633463824) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1728715) (lf 131948912050230) (lf 1728715) (lf 1728715)) (node (lf 17114783975) (lf 1099005866588143720) (lf 17114783975) (lf 17114783975))) (node (node (lf 8191210140627843104918) (lf 131952334995496) (lf 7674701315354766327856) (lf 8191210140627843104918)) (node (lf 15503777927) (lf 113254932676632) (lf 15503777927) (lf 15503777927)) (node (lf 1876069) (lf 1080987063388209216) (lf 1876069) (lf 1876069)) (node (lf 1729451534465105984) (lf 7231916385199915925512) (lf 1729451534465105984) (lf 1729451534465105984)))) (node (node (node (lf 1122437) (lf 3440961) (lf 6936723450620822208532) (lf 1122437)) (node (lf 15906349229) (lf 927853684363739212) (lf 15906349229) (lf 15906349229)) (node (lf 1712209) (lf 9298167906335885885470) (lf 1712209) (lf 1712209)) (node (lf 139104127639725) (lf 1004406080526581774) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828891648376964) (lf 3285391) (lf 1062953976402378814) (lf 918828891648376964)) (node (lf 12685041829) (lf 8264852992934283558928) (lf 12685041829) (lf 12685041829)) (node (lf 974937) (lf 1135001672419295276) (lf 974937) (lf 974937)) (node (lf 132507192107185) (lf 1004407181917274154) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1220755) (lf 102265520603160) (lf 7674692302657953431590) (lf 1220755)) (node (lf 69823350956091) (lf 8855391997673941401616) (lf 69823350956091) (lf 69823350956091)) (node (lf 16980386013) (lf 918836583665762362) (lf 16980386013) (lf 16980386013)) (node (lf 17114816755) (lf 6936642379230459625480) (lf 17114816755) (lf 17114816755))) (node (node (lf 1351717) (lf 1144008874291871788) (lf 8707908135768241799218) (lf 1351717)) (node (lf 114912455614601) (lf 1144027563506122776) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 8855392028460266979400) (lf 15906676933) (lf 15906676933)) (node (lf 3162383) (lf 9002857859474782650376) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 792723705108496420) (lf 10134560903)) (node (lf 16040583339) (lf 1135020366734786638) (lf 16040583339) (lf 16040583339)) (node (lf 62127843418129) (lf 4295409704) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298226494919463764140) (lf 122606553661476) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13892706443) (lf 3506557) (lf 8707610890496253411364) (lf 13892706443)) (node (lf 11437512784544503578662) (lf 774698304369164304) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827015) (lf 1135001672419377196) (lf 1827015) (lf 1827015)) (node (lf 16846332147) (lf 1044951123838697520) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080595987) (lf 139651063988248) (lf 7231916403891613597738) (lf 2080595987)) (node (lf 4362592317) (lf 1144001175226662936) (lf 4362592317) (lf 4362592317)) (node (lf 1843297) (lf 8265096210403906191418) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 6125057697579801018376) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10847144912192639614982) (lf 900822190994817082) (lf 8781695117560772362300) (lf 10847144912192639614982)) (node (lf 8560262142083443753096) (lf 1134993975837786142) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 9298113888429124780108) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 8781695088973470040072) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79791760605869319544422404) (lf 3424599) (lf 936839992696242214) (lf 79791760605869319544422404)) (node (lf 35737416605713) (lf 1144037463741677664) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556937) (lf 131948912050216) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194319) (lf 127558315409512) (lf 16175194319) (lf 16175194319))) (node (node (lf 11879456911) (lf 107212047712272) (lf 6936777502612443775012) (lf 11879456911)) (node (lf 105015911276715) (lf 7822257235954015617040) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777877) (lf 9298113870836938735660) (lf 1777877) (lf 1777877)) (node (lf 16980549861) (lf 1044957721713770556) (lf 16980549861) (lf 16980549861))) (node (node (lf 1548449) (lf 1080971123556745246) (lf 7674728333653995716650) (lf 1548449)) (node (lf 125907840344261) (lf 1008900880973791256) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 1144024264971190336) (lf 1892581) (lf 1892581)) (node (lf 1148555360443678942) (lf 7674593206973476683784) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10994736881380184383522) (lf 109962102112320) (lf 8781695128555888640080) (lf 10994736881380184383522)) (node (lf 12249124497688531386436) (lf 837756396404949022) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175145161) (lf 8855446078252865290324) (lf 16175145161) (lf 16175145161)) (node (lf 3162407) (lf 8560027918612425900046) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3326247) (lf 8560054940210190172174) (lf 548869)) (node (lf 15772000427) (lf 113262784528448) (lf 9003074085033454960744) (lf 15772000427)) (node (lf 15906480331) (lf 9371783745845017919518) (lf 15906480331) (lf 15906480331)) (node (lf 7449960491) (lf 9372081013107238862932) (lf 7449960491) (lf 7449960491))) (node (node (lf 109960357789828) (lf 3539291) (lf 792727003643379754) (lf 109960357789828)) (node (lf 62125695639569) (lf 1144052852273938467) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085524113) (lf 954873077803057192) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040911055) (lf 1004393987374891044) (lf 16040911055) (lf 16040911055))) (node (node (lf 97317584773263) (lf 79169334018064) (lf 8707709969688055742500) (lf 97317584773263)) (node (lf 7010609527555859234970) (lf 900799095143661584) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 761883) (lf 9298239971626505338924) (lf 761883) (lf 761883)) (node (lf 2007253) (lf 1071979319478042684) (lf 2007253) (lf 2007253))) (node (node (lf 990895282853200020) (lf 94568939094056) (lf 8781695107665167712298) (lf 990895282853200020)) (node (lf 8412634141899923931268) (lf 123151745204248) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 1135019264605519936) (lf 1925351) (lf 1925351)) (node (lf 8523849841) (lf 6567806576947399835656) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1597579) (lf 3326259) (lf 738678309751390228) (lf 1597579)) (node (lf 11879686315) (lf 927851485340483656) (lf 11879686315) (lf 11879686315)) (node (lf 100948774286038799349235726) (lf 9298077834343338311710) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 950367282642059272) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1679499) (lf 3260777) (lf 1044932980823097394) (lf 1679499)) (node (lf 11289920815357227327522) (lf 1134986279256260624) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102762974726248130400632900) (lf 1080980466318344232) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695729) (lf 1004406082137194534) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013707411) (lf 1080971122617221136) (lf 6936741474914936373286) (lf 12013707411)) (node (lf 16980091067) (lf 7822338300747308433424) (lf 16980091067) (lf 16980091067)) (node (lf 2056347) (lf 954875276826345526) (lf 2056347) (lf 2056347)) (node (lf 2007257) (lf 6124958618387998687240) (lf 2007257) (lf 2007257))) (node (node (lf 15100813471) (lf 139651063988264) (lf 8707746005082144538672) (lf 15100813471)) (node (lf 44535120437257) (lf 139646432968728) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 1144052852273938496) (lf 7852630117) (lf 7852630117)) (node (lf 3252619) (lf 6936777487219280986120) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1351813) (lf 3227973) (lf 8707628896098669903892) (lf 1351813)) (node (lf 16040468651) (lf 1135019267223158860) (lf 16040468651) (lf 16040468651)) (node (lf 53331750412361) (lf 94561624227880) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091597) (lf 116009215361044) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 43432789811215) (lf 3482023) (lf 1062977066146562152) (lf 43432789811215)) (node (lf 1351829) (lf 79168461406224) (lf 1351829) (lf 1351829)) (node (lf 581655) (lf 7600896322462261133356) (lf 581655) (lf 581655)) (node (lf 132507057856689) (lf 1071972721200316458) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2080579607) (lf 112161125400600) (lf 8560145025396877279270) (lf 2080579607)) (node (lf 69823216705591) (lf 9371954874934276915216) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980353229) (lf 1135009369000771642) (lf 16980353229) (lf 16980353229)) (node (lf 9372081034555501134010) (lf 8781316786604770230280) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 88255274378863047984037892) (lf 109964249595958) (lf 8781505966376422457404) (lf 88255274378863047984037892)) (node (lf 128107668906181) (lf 1135030259721961496) (lf 128107668906181) (lf 128107668906181)) (node (lf 9003074085041038983332) (lf 9371954905720602493000) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440913) (lf 9002866866674037407752) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 936838893184614436) (lf 13355835527)) (node (lf 16040583311) (lf 1080980469741125716) (lf 16040583311) (lf 16040583311)) (node (lf 101553901283135817486237712) (lf 102258876825640) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13503584177088541573222) (lf 116010289201200) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1187857) (lf 3539327) (lf 7674611236765148987428) (lf 1187857)) (node (lf 34638710399019) (lf 7600833256674315042832) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023575) (lf 8855337969871575646252) (lf 2023575) (lf 2023575)) (node (lf 9224480056519836713138) (lf 1071979318672736304) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1532059) (lf 89620801388574) (lf 7674647268860702900266) (lf 1532059)) (node (lf 565315) (lf 116553870016536) (lf 565315) (lf 565315)) (node (lf 1013431976714764448) (lf 9298167921729048674362) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1139548160517701820) (lf 7231862342004387381256) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 57727112241189) (lf 954870335869190202) (lf 8560172060188781084734) (lf 57727112241189)) (node (lf 13893214411) (lf 7822194193255813709854) (lf 13893214411) (lf 13893214411)) (node (lf 62129453998121) (lf 9298239989218691383372) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408159) (lf 747685508603494414) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260715) (lf 8560081961807954444302) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 123158389325888) (lf 1417261) (lf 1417261)) (node (lf 15906513101) (lf 954849988058808350) (lf 15906513101) (lf 15906513101)) (node (lf 15906726059) (lf 9372081028500401651824) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885804043) (lf 3440993) (lf 936842191719497770) (lf 2885804043)) (node (lf 11216124826914660876304) (lf 711647907975200784) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8265082710607389065360) (lf 1144024264971190312) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856946281) (lf 1004399484933111844) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14026940553) (lf 918813493921603600) (lf 7674701308757696561188) (lf 14026940553)) (node (lf 9224218816401005428890) (lf 1008885487811166224) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827037) (lf 1008908577555300406) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 1004417079266902084) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399822) (lf 10939269160) (lf 7010609521500759752752) (lf 10551960982613777399822)) (node (lf 5302198343) (lf 900822184887795736) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 1080977167783411776) (lf 1990891) (lf 1990891)) (node (lf 8523751489) (lf 7674611221371986198536) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 1089541) (lf 3391803) (lf 846764700808478740) (lf 1089541)) (node (lf 12684992683) (lf 1008916280780783688) (lf 12684992683) (lf 12684992683)) (node (lf 131405666967751) (lf 9298086841542593069086) (lf 131405666967751) (lf 131405666967751)) (node (lf 110016824881924623630630956) (lf 1062965519663857672) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1417361) (lf 3195245) (lf 936852087324147772) (lf 1417361)) (node (lf 16308986035) (lf 711647909585862672) (lf 16308986035) (lf 16308986035)) (node (lf 9003002018649834406084) (lf 1135030259721961512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584161873) (lf 1098994318696153126) (lf 7584161873) (lf 7584161873))) (node (node (lf 1220629) (lf 1144003925214478352) (lf 7010555472807673069606) (lf 1220629)) (node (lf 1548461) (lf 9371864802941729341456) (lf 1548461) (lf 1548461)) (node (lf 6510321741) (lf 1080987063388209206) (lf 6510321741) (lf 6510321741)) (node (lf 8523849851) (lf 7674485120582419595272) (lf 8523849851) (lf 8523849851))) (node (node (lf 319523) (lf 927836092177694764) (lf 8707908134668730171440) (lf 319523)) (node (lf 57730333745161) (lf 1135017065582231576) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564517) (lf 8855355999663247949896) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 8707664918298619166728) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 7231970434992514236436) (lf 13221798021)) (node (lf 12819243151) (lf 954876381639639118) (lf 12819243151) (lf 12819243151)) (node (lf 53331750412305) (lf 918828887084204072) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127590573) (lf 950356288330924052) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 87420906365067) (lf 3309941) (lf 1099008062188847212) (lf 87420906365067)) (node (lf 16443220133) (lf 918813493921382416) (lf 16443220133) (lf 16443220133)) (node (lf 1827033) (lf 9371783753541599313964) (lf 1827033) (lf 1827033)) (node (lf 1085498367919587504) (lf 1004406082808283184) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671546515) (lf 116561319460888) (lf 8560226090190170095654) (lf 10671546515)) (node (lf 11732696719620923932702) (lf 86864103194648) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 778319) (lf 9298059835337991585850) (lf 778319) (lf 778319)) (node (lf 8389566525) (lf 792721504474628104) (lf 8389566525) (lf 8389566525))) (node (node (lf 15369281669) (lf 131952334995510) (lf 8707746011679214305340) (lf 15369281669)) (node (lf 128107132035209) (lf 1144052852273938456) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 7822347340931912024140) (lf 7449927719) (lf 7449927719)) (node (lf 3178773) (lf 8781532959386884407304) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3244369) (lf 1098968479770247204) (lf 1122313)) (node (lf 1071961176731369614) (lf 1144030864524427348) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 114912858316945) (lf 1135009369000722472) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735787) (lf 116011094507580) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44533509398537) (lf 89619861536784) (lf 7010555471708161441828) (lf 44533509398537)) (node (lf 94905178124558541550600218) (lf 9371720687753653223440) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385289) (lf 9298077842039919706156) (lf 5973385289) (lf 5973385289)) (node (lf 13724936101522781798484) (lf 1062965522482430002) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12550627475) (lf 918823944785068062) (lf 8560136020396645777450) (lf 12550627475)) (node (lf 1663171) (lf 139646432772120) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 9372080998813587701818) (lf 876645) (lf 876645)) (node (lf 8523800687) (lf 8781388844198808289288) (lf 8523800687) (lf 8523800687))) (node (node (lf 26940786647049) (lf 1080971125435793466) (lf 8781695118660283990078) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 9371720695450234617886) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282160193960348811304) (lf 9371900865823608832078) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3522847) (lf 936836692953399310) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 7674692289463813898254) (lf 1335429)) (node (lf 33538124898341) (lf 138549404860480) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132676) (lf 1144001175226941470) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250155) (lf 1004392885984198664) (lf 16846250155) (lf 16846250155))) (node (node (lf 1663115) (lf 3539297) (lf 846773497706807344) (lf 1663115)) (node (lf 11879686289) (lf 837748699420622864) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609772716176) (lf 1135019264605519912) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584211049) (lf 936838888017231908) (lf 7584211049) (lf 7584211049))) (node (node (lf 97317584773257) (lf 927848735286345744) (lf 8707745998485074772004) (lf 97317584773257)) (node (lf 68723839311931) (lf 7527172381168909221904) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810587) (lf 112155286831158) (lf 1810587) (lf 1810587)) (node (lf 2089207) (lf 1062977069569114216) (lf 2089207) (lf 2089207))) (node (node (lf 105014166282391) (lf 113262784528424) (lf 8707709976285125509168) (lf 105014166282391)) (node (lf 13490512007) (lf 1144016568389681176) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 1080980466318344256) (lf 1990819) (lf 1990819)) (node (lf 8389402689) (lf 9002776794681489833992) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 2483200005) (lf 3277119) (lf 6493992585651732906004) (lf 2483200005)) (node (lf 130304812916909) (lf 1135017070347386952) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092566125297806) (lf 9298113863140357341214) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091627) (lf 950352989393338382) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1679493) (lf 3162479) (lf 1098981673909780540) (lf 1679493)) (node (lf 1466533) (lf 7526983229984559317008) (lf 1466533) (lf 1466533)) (node (lf 9003002017000365523092) (lf 1144052852273938472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 111225344864161882050265136) (lf 950362886877184042) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10182981044251920580612) (lf 107212987154456) (lf 8707664934791293583398) (lf 10182981044251920580612)) (node (lf 1564735) (lf 9298086833846011674640) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1144046255204073526) (lf 8389369933) (lf 8389369933)) (node (lf 16980599027) (lf 6051198663690790535176) (lf 16980599027) (lf 16980599027))) (node (node (lf 1368227) (lf 1080971124496269356) (lf 7674692309255023198258) (lf 1368227)) (node (lf 99135754527527676485861384) (lf 1135019264605519896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241477) (lf 8855365006862502707272) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 8560136001704948105224) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3457353) (lf 8707908119275567382548) (lf 2617368583)) (node (lf 11476983951) (lf 1080977171206242382) (lf 11476983951) (lf 11476983951)) (node (lf 44535388905489) (lf 1080958476085461032) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007368016167084) (lf 1062965520469164052) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13892722831) (lf 3187075) (lf 7010510435711887654948) (lf 13892722831)) (node (lf 34638307680295) (lf 1080943082922639376) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 954857684640202796) (lf 1728711) (lf 1728711)) (node (lf 1085497268139327664) (lf 936845485086998576) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10330573011789929414664) (lf 138549404860440) (lf 9003074048749571244070) (lf 10330573011789929414664)) (node (lf 17114325151) (lf 1008893184392282136) (lf 17114325151) (lf 17114325151)) (node (lf 1827023) (lf 9371864826031473524794) (lf 1827023) (lf 1827023)) (node (lf 114852565098911132447113276) (lf 1044923083607834632) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10847144912192706764834) (lf 139651063988278) (lf 8781587031169715273788) (lf 10847144912192706764834)) (node (lf 8560226109437932765320) (lf 918821190502776862) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 9371873843126332932172) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 8781587002582412951560) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40134926016521) (lf 3473749) (lf 846768000148668454) (lf 40134926016521)) (node (lf 35737416605737) (lf 1135030262339436640) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353743) (lf 113254932676648) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194343) (lf 116011631378500) (lf 16175194343) (lf 16175194343))) (node (node (lf 1225023082331250696) (lf 878288798419763216) (lf 8707655926492527198244) (lf 1225023082331250696)) (node (lf 138001394393267) (lf 1134986279256506384) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973286937) (lf 9371873825534146887724) (lf 5973286937) (lf 5973286937)) (node (lf 2007283) (lf 950373883201585212) (lf 2007283) (lf 2007283))) (node (node (lf 1548443) (lf 954870333990141982) (lf 7674701312056231444522) (lf 1548443)) (node (lf 97926681115941660810297348) (lf 900814488306286616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 1008916274136809536) (lf 942187) (lf 942187)) (node (lf 140204578889919) (lf 6936723444023752441864) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1400875) (lf 1144016570873266234) (lf 8781587035567761784900) (lf 1400875)) (node (lf 59929625468997) (lf 1080950779504148510) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638257865) (lf 9298239990318203011150) (lf 15638257865) (lf 15638257865)) (node (lf 3260709) (lf 6493992582353198022670) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 9002857862773317533710) (lf 1335431)) (node (lf 59926672416805) (lf 139648916504640) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028331806735) (lf 9371846796239801221150) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722712141) (lf 1004399483054063624) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1187979) (lf 3342691) (lf 1044931881311469616) (lf 1187979)) (node (lf 1466419) (lf 927820693310210064) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 1080977167783411752) (lf 1990867) (lf 1990867)) (node (lf 7584210993) (lf 1062972118612672548) (lf 7584210993) (lf 7584210993))) (node (node (lf 7674638256168252850312) (lf 1008885487811190800) (lf 8707908128071660404772) (lf 7674638256168252850312)) (node (lf 11658900736126696767532) (lf 8855337954478412857360) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2056403) (lf 138546787123254) (lf 2056403) (lf 2056403)) (node (lf 16577896681) (lf 1071986467847127148) (lf 16577896681) (lf 16577896681))) (node (node (lf 8191210140627843104910) (lf 131954482479144) (lf 8560145030894435418160) (lf 8191210140627843104910)) (node (lf 8486430125394151096454) (lf 116553870213144) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 1135030259721961536) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 7674638242969750470664) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 8707610881700160389140) (lf 10000343173)) (node (lf 8707709976289488486564) (lf 927853686511222860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523156041) (lf 9371954882630858309662) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307900154029) (lf 950367283044712462) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171471) (lf 3309935) (lf 1098982773421408318) (lf 1171471)) (node (lf 16443138197) (lf 8855148803294062952464) (lf 16443138197) (lf 16443138197)) (node (lf 729111) (lf 1144008871808253996) (lf 729111) (lf 729111)) (node (lf 132507192074449) (lf 950367284923760682) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220741) (lf 107214866432024) (lf 8560136018197622521894) (lf 1220741)) (node (lf 35738356211743) (lf 9298113855443775946768) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843421) (lf 927843783054721082) (lf 1843421) (lf 1843421)) (node (lf 17114816747) (lf 7010429355525432049672) (lf 17114816747) (lf 17114816747))) (node (node (lf 24741763391493) (lf 1144021519279570988) (lf 7231979464182001549372) (lf 24741763391493)) (node (lf 128106595147913) (lf 1080980466318344216) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676901) (lf 9298113886230101524552) (lf 15906676901) (lf 15906676901)) (node (lf 3293455) (lf 7231979435594699227144) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208302727) (lf 3440973) (lf 801730904363253796) (lf 11208302727)) (node (lf 16040419471) (lf 1135020364117164099) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192777) (lf 123151745204264) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007367613317292) (lf 116009618112550) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671480967) (lf 3359103) (lf 8781397866791225835556) (lf 10671480967)) (node (lf 11437512784544503578646) (lf 6862963493724590800912) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023647) (lf 1144008871808335916) (lf 2023647) (lf 2023647)) (node (lf 16443662515) (lf 1044957720908464176) (lf 16443662515) (lf 16443662515))) (node (node (lf 3959676955) (lf 774708756708950046) (lf 7674638261661448142890) (lf 3959676955)) (node (lf 4362592305) (lf 94560953106456) (lf 4362592305) (lf 4362592305)) (node (lf 12986944728738600517712) (lf 8855392020763685584954) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139104127525053) (lf 6272631650169745866760) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15503515783) (lf 900827140340645946) (lf 9003056046445689634876) (lf 15503515783)) (node (lf 1663051) (lf 1144001175226744862) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 9371900864724097204300) (lf 16577781927) (lf 16577781927)) (node (lf 3473689) (lf 8781713103371979554824) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110510650499207) (lf 3539287) (lf 1044926383753330726) (lf 110510650499207)) (node (lf 62126769446957) (lf 1135039058432458864) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579145) (lf 138546787123240) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773485263) (lf 129756533358700) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14026940559) (lf 107212047826960) (lf 7010609514903689986084) (lf 14026940559)) (node (lf 138001528610995) (lf 8264979093723850162192) (lf 138001528610995) (lf 138001528610995)) (node (lf 15101272265) (lf 9371900847131911159852) (lf 15101272265) (lf 15101272265)) (node (lf 16980549845) (lf 1062952873400885308) (lf 16980549845) (lf 16980549845))) (node (node (lf 1810593) (lf 1134996726899245086) (lf 8707746001783609655338) (lf 1810593)) (node (lf 125908377215173) (lf 1080958476085461016) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 927853678659469376) (lf 1925349) (lf 1925349)) (node (lf 1148555360443547838) (lf 8560036922513145774088) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10994736873683535806474) (lf 109964249595968) (lf 9003056057440805912656) (lf 10994736873683535806474)) (node (lf 12249124504285802504266) (lf 7379535385880762466334) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1080992019110461640) (lf 9298167936022699835476) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211559) (lf 8707601871202370748430) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p38987 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa32971c08d056a3ed43e787f111ae202495680951f1d4ab60258f69043a06b40ff92e30c0e0b9c9568fd68ddf3e7c37788d70fe21f3c978c2b51f694bb60c08f408f9f012c7b4821d25a20aec7ec44ad8b76012c7b4802f007600dc7e48f4106d612b43e752d1835a16bc0e246ef9efa3e7c0dd804b1ed206b43fe880905720ad415d8f411f6a3f6401b821d03861fd446988b125da4b447c792f10e9e012c7b481ad006e070c3fb88bd119a16bc37781ff0aee1baa377c04b1ed216bc0d6800903b215d42e686ef1fa612942d98fc9009249fa978c04b1ed216bc7cf821d1faa1d543559220a5a3012c7b481ad1f3e3ed410e803703861fd446988b10b5e4bc430a860f25a24832978cfb500963da40d68f9f043a00dc0e187f511a620cc45885af012a08341188fd50eaa483412e8fc106b60c8a906cfd51fae4834977c6030c5d4bb60258f69035a3e7c10e8f41006e070c3fa88d310663df417192ef25da3e3a977c8090ffa07f40fd857300120762976c2e305fa3f041ad831ca5d70b8c0258f69035a4a747c782fd05ea3f047da835b0eaa0c7a974c04b1ed2083c108820d1f1d4b9e3fa92e591a620cc18e52e3835a08440fd52e18d7217fa96fc1ad0b4a072a96ec06b03c12346026923a8f671ecc46848a58bd6206c0b8c8d3114905be0b8816f00594b6e358828ca5b306c43fe880903b200240ff52d78eda199a96ac5470ec94b4e3038fd6a5a31d547ea479f8f3e003a967c16f06154b363d1800ea59716fc32b52c9835e075c0ec82d700ae3f0412d8f2ea58f172c34d85eaa58b1d3c37552c3812a0c940c2817724ce083430b8528a5834a5414952bf866606140bb92990cb94af60be8f54a4ff128c2528fc90fc70dac3e7c41307150ee61b385ad094a0de2025c1b50096083c93f804b041e1f3c7cf81b50afe16fc7ea821504423e3c7da8095064a0832025c2c11f6a0b247ec83b9005e013c7e4804b1e821d3c3f1529391ae207a3f1c4a50b5a4a4c3d781230fc54a4e36d87e3856e3eaa3dac15b0f431ed43f143b985823ed41648fd90f9e3e7c0da82c71e824a4c7ea87550ec61aac15b8fab03661b6c09183b90f42207c15582e91f1e4af411581d0a57b16e40e686d71a0d1ebe37781390f5e233a1dcc2c91fb20b047da92931faa1d542d382c71e8222b446486ef094612947e4836b0b8a0e2c1f883b90c6618147c75293858e3d041608fb505923f640da85bf03a208b415b8f8f1f5606c417486db02460aac94992bb9046234c40647638ec614543b552b980ce13a295bc36b071518d603584e887730dac1648fd905823ed47ea87550b4e1f3c7cf81b51c5238ac31986350c021a34353920d1fa6174c2cd85ff0e2a0ee437385230e7a1a2c12f8434a56b174c2ff52b386ce0de437792b190924abe45e88cca55b098c7e047a78f4e20cc19152ab8c5e0a3495388aea5531b6c3d5c8490f56233437652a791b22062952c1b524fd4a8e3d988b4a543235c3fe529f8f4e2002932d2651f1d4a7630281fca537195494cc60b0c1a14a2949c20f25254a5e14692958ffa235c40b529383fa181411d8fd4a5232364405528f846606d42e1927ea51b048c152528b8eba195a944c7ab10494a1e1b5804f0b8a0e1a942c36b009e17141c444b589fa12d23eac1af03ad1ebe3d787d4a50708cc940c1b50b7249fe02381d0a4fb235c40447cf84661f3a93dc7ff11b2208293cc1111ea949de0c08fb4a4eb05e47aa527389f649c62a284b2908f234c42347cfa4de3f24939802f00963d0415b82c905823eac7ec8fb50366048c36d84a5027249c43e75273a4de3f240da81d1058e0adc16482c10b3a16fc7a08fab1fb23ed47ea8123094a06cc36d87550dde2324938c7a1103e0aac17482e51f1e090c7e0526f836a013c2e281d0a4db22c4935c8d30fe949a62d580370395499e30c809d0419499617a8fb4a4c71e9c44e857aa4c314e427c85648cb7196c2bf865ea4bf06c402b81d8a4bb1f0c92dc8e10fc947a68f4835d23a5496692e925b24b2115421f8b34a4bb497492c8b1f08862c6292ed25d1b5e11146db525d88ba11446d4525b88c6115c2258dd2a4b32c945958449162d495e02a85cd03b13f461b3803b06f20dd47e883a5094a3d027e8cfd9074a3f4292ac5550ac21df42918432a4a7231c42b52518aaa13fc2438564a49f0344923524d83d6078c7b5524b8aaa49262808566a48f05840cd52458aae48ba921c1af035a06c48685241878e0ee4274523fa4721a2a91ec30f0e8b1d143a1859a87bb05ac01641db8b9a076a1ebc3dd09a20f5a91dc36b095a17041c552398c261844294523782c6059401645f191b621ca2f7c5f10ada17ba91ac3e107f548ce1f6843a8eef156427487770a5148b627f855508e248b42898562a463155c1c983e708d210d2195c73b040a0cac186522f872610e2916c3930aaa11c421a522b8e821e02914c55508fa14ec2b152278e761da2912c3e7082d488e0ad88e58fca23843ec43098fda225447242f985f2026c10643078612149c18352218c0a18ba90fc5cb0c0e19a290ec14f02d2068a90dc5870afa02c40578658a43318ec326859aa42f18f4327859aa42b0cfc90752138d321a4c8ed521182c20672907c14d031948367eb8fd50d2a3e7a049c093012e14a2905c1b105ce07f2904c1ad038d) (ReplayFast.packedGroup 6 0x3e7c17882491efa079c7e986c704a23f5c2e78607049e3cbc0478057042e3ed40e081bf041e00bc7d581ad058a3f6436d838b0af6227c41c88070f620774150800e871716cc714836506ce3f2420980490cbe0e1c1c5875f078e060425947f585e2012c7b4824304aa3e7c0f18f7c800f0bc40258f69035a001c469880d25fe3e7c0f18f7d04c6098497e4007805e3eac0258f69035a1fd444e8fd1116a09241288f7d1fae181c2e780071fb2483491d8fd4800f06b436d8007039548360258f69035a4afa45acfd110461fd4178804b1ed206b47cf81e303e23df47e9826304c23f5c79792f7102620e445a92771faa48343a687251fb14afe16592691e8149de0178fab00963da40d692bf1fb21b6c0e58005006e0aac7a082e924ed4afe0258f69035a48ee25681ca9fa3208c0178fab00963da40d685710b5e3f647e88f4102460aac17482c51f693f460258f69113716bc7ec85ab1faa16c47e4804d082648ea178c04b1ed206b41788f7d0492095413182611f3e3e3c7eb8f2f04224bdc40688d30fea4b42178c04b1ed20bc47c7889b1faa08647e8489ba57e226c7da52bf85e23e3c0258f69042e3f4244dc89b1fa30bc47c7804b1ed24b4496c87f11e5e235c1338fd11fad226e1788f8f005e3eac0258f69035a083c1088f9f049e09447978fd70c0e173c92f87fd0ffe235c46c87f111364afc7ec85af0db60724003c0070af54afe0258f69035a38a471584ad0b7607242d892bf08263f22964c75d1fb10bc60178fab00963da40dc824304ba3e7c7eb85cf25921ff446b87f125a2087410f8fb51faa0bc4984c60f012a08c410652a7a54e1fca983c75d0b76197204dc09b0a514bfe12892d300963da40d6824f25fd4c162dd8764a607090417a8f8ea603182c97952bda57a3ed297fd20b1e5d3f463038fd0a5fb3f5c79792f78c0e482a968c04b1ed206b496852d980ae06b496c81d90ada15cc0e282ff24154b660d687fd0ffe235c46c87f1101607142b7920aa5a3071496881c30b563f642568fd48f4f1e9c3fa525589a2134c92a4835917a20d2932cad715aa1e4c56c520b811e07fa7e8c5cf25b1212e29c84b28dc7152c3b242f580963da410b81ad241607ec7eb808f04a63cba095c57303b900be095804b1ed200bc7ea82f50446086493242f580963da497e82f4863f4bb47da42f5805e3f540258f6905763f642d7812b05c606b40e587f511a620cc3718f8f05ea0bf47da8fc10eaa0d7418f46e38fe2235c404802f1faa012c7b4812b05c606b494e42ffa4fa1fc2017c12b05fe059c01742ff82561b8c0258f69035a182c17b83050e760bfc7da8f8f1f820ae415d82171e823f6401b85af03961fc43fc88d711122024425920b1fae1af411c804b1ed23f642d786570cb616f42d983f11f923f447e9402f9c5238ac979802ea5bf2224425402f8dc608e4017812b05ea3ed430782fd0dc6012c7b481ad0482091c1228f7d1fae3cbc2e7805725be19642ce85bd0b663f247e9803b03ce07240ec92f1a5421fc296fcfd71f82012c7b48e2b0d8e3f4c91581e706ba1dc4640402f80963da47c7802f042e4bc2017d2f7005e3e3c09582e30dc60ad418692df0fe2235c404804b1ed206b412892d303f94b7e0258f69035a4b7c7e992f98e4a3f642d781caa5ef0ad497b808d1f1e04ac17186e300963da40d68fb5042e4be432d86c70d7a3f4c7eb86070402203446987f525be4bf601b82b91e814b7e02592df1ed14bee0d681caa5f34bdc7148e2b0a96024a97bc6e324f202f297ac7f511a620cc19052f3880e105429452ef83ce3df2975c7711b4d1bbe202852882571b8c0dd804b1ed20ad47da812b042e088c7c78fd5012a183c962412b85763f6415c8f41056a3ed437181bb0dde04ac159527f80ae0772095c04b1ed206b42d7803703961fdc45e87d3037604840958139005600540118e291c56128c2528fc925d649fc7c752eb844e4b14933857f0c2e0e2c2088528a4ff12947e4804b1ed206b42d7803703961fd446988b124fe16dc2de8fd31faa1d543519220a4ff12947e484a3005600540258f690b5e0e2c93f83f11faa1d54974c6050c651bbe15d8fd905723d0415a86ef1f694b16113820c919b1a3c97747cf872e00b2377c6d900963da40d685af006e072c3fb88bd119a4b12371c1bb00963da47148e2b1f3e1bbc0f181f11efa3f4c2ec81e1003a01ac03487cf05661b8c971c72909d14ab61b384a506ed1f3e7cf804b1ed21bbc0f18f7d037607c47e985d903c201947978021035a0b8c15782b9056a0aec7a08fb51fb200dc2d787cf043a3e3c0e5820b0fe21fd42cd88d711a616cc404883325d63f523e7c1ad0422023c0fd880d11a61fd40e546ef9f3e1bbc97b8f9f0dde1f3c0258f6904b2095417a8fd71f823ed410e869f25e51f3e7cf86ef037638a471592e325f20074035806900ca0acc79782b50dc63ed427487cf0fe2235c40492ad1f1e1ca497a52e39f3e1bbc97181bb00963da40d685870bba17649748fd71fa64bd415a869b0b4a3e3c0e28fb525e61fc47e088d704c2202479792ad811e4ab297cc6ef0376078297bcf8f25e2012c7b482110f9e1fc446b8809255a023c797826504c23f5c7e0920b8c0e482a97acfd31f3e1bbc0258f6904b209547eb8fc10d360ad47da821d25e71f3c1ad87f3254e)) (q (ReplayFast.packedGroup 6 0x1cd4715480b8f46316c2ac8c53101631527a0c6f70e0a38a2629cc5318953cbe2a587669c571df4714c66f0ce6166a629c79718b21e8c62d87170ab220044c389890e6a152c3b3877d0c120be4339879918ad1d7640f875c91bf2384445482182a2493a3d1c8210f45197e27884990cbd224e449883f912a20fa45ac8e111bd227e39d889d8a8e191c3b3489b8f22069c62a4875819e02ac016487381020f62429c70718a520962fe86d490431e2c62545798aaa15e2400c17d1896200462a881f8aaa202e29f924890130e4c1ed480186661ff63cb8c588feb154c19d815f03191f861db87b790e61ec646d88528f471c0462c475f91aa21d23aec79118a9197e25581590bbf21cc46d87da8af3140417a44ad8ba61df21e3c7170ab217cc2cd873f0cde1df21adc0c701e90c7e2ac87350e2e19ec3be42f98de61bf42cd42f58a7a159a153c7e511c220ea152c79518ad075e2aa9260839713d42af41c78076071a035c54106f612c2017c07b0ffa235c3db400d8bc2177c274400b8b4217aa003c1b70bc24b72002c02f1f56012c7b481ad1c5238ac0068f9f00d600141078211043e08747c78fd51f6a06e4307930905f20bec97981811e8200dc0918007001607243f888d7103e0aac36d93071fb1002e7158e29001a3e7c0258f69000a087c7ea82111f1e08747da820f0372183c17c930905f64bcc2ce85af25921972003c00d1f3e012c7b48005043e3f540f88fd3041e38ac71482111f1e08747da81b90c1e0be498482fb25e616cc193865c800b01ac0068f9f005e3eac0258f69035a00147e981f125a21fc446b881f000e0aac09192751e81001e0068f9f00963da40028fd303e24b443f988d910321fc446b88b7103e20240058f7d00d6001c7e0802f1f5606b42bb857503fa3e3c12c8fd70d36199c146834106b64a3418f4005854a01ac1538f4103ae00bc7d5804b1ed206b417a82ab000a226c0e542f5805e3eac36d82cb1fb1075e0068f9f000e3f040eb8fb506b601ac9728822854f0a940258f69035a00dc97c42a5800e3f040068f9f03ae3ed41ad806b25cd0a8644a87e083af01ac0178fab00963da40d682c51fb216bc36d82c31e8200dc09181d6845f0d7c96d400b801a3e7c0258f6903c600bc7d580071f820b5c03581ad25a21fc446b87fd103e075400582a483af072c15581c1a5261fc20dfc56d0ade199a095c5b30cb101ae0038fc1005e3eac1768f8f03720b947da822f1c5238ac961400d800e3f040178fab00963da40d681c11fb21b6c00682ed05ca3e3c7da82450482091c7978f7d1fae015c16b85cf03ba1ffc46c88210552048c976400d805e3eac0e08fd90db6012c7b485af035a38a471582a11f1e04ac7be81b7049a092c0eb8fd71e5e023c101880d11a6208c44e82ab001a15ec2e485cb03c23f4c03580690e424b8a095c2a11f1e00bc7d581c11fb21b6c0258f69000e3f040d682d7054e209445e8803101e04ac79782531fae181c2e781be8257023c02b812b04050a860178fab03823f6436d804b1ed2001c7e081ad048a09041238f2f1efa3f5c16b80570b9e0a9c93d81dc83b708a430784130cb107060258f6903b607042d282a083b7001c7e0802f1f56012c7b481ad0c0215cc0eb8f7d05ae0f1c7eb824704a6076c7c78f2f1faa0bb402b808f0b761af40ee87ff11b2202c0fd82f5041e4a2c7da43c7805e3eac0038fc103ae3df416b85730af218040258f69035a181c3018f8f1faa06e41228229095a3cbc02b81dd0ffe23643d183c705c60b941068fb5011a003c09182d11e810f1e0258f69035a075c7be8573005e3eac0038fc105ae181c7c782451e5e015c0ee87ff11b220842bb82a683af090412692d31f1d07060038fc1005e3eac0e081d705ae3df41268fd70b960a820ebc1d71fae09347be85cd05431c947e941d78aea001c7e0802f1f56012c7b481ad0b9e3df4120824b1f1e3cbc176808f040620344698823054d07060e08fd503b6075c7eb41db800e3f040178fab00963da40d68247049a094c7c78f7d1e5e0a8416b8057101a4a7c0ee41d783823f540038fc1005e3eac0258f69035a076c46c880b05423e3c12282411e5e3df402b82d703ba200446988bb03ad0a860d682ed04324a720edc1c11faa001c7e088b903af1dc434886668383001c7e0802f1f56012c7b481ad095a16ec0e08fd305423ed411b875d03b63e3c17681d71efa09341258fd71e5e023c101880b11b222e4178c7710d2e199a0ebc0071f8200bc7d581c11fa612b40258f69035a0b5c0f382f103ad076e0038fc1005e3eac0258f69035a091412082470c1e3cbc7be8fd70cae015c16b81e70d1a076c1c5c8010ee2234c45d86668543001c7e0802f1f56012c7b481ad0542085c7c7824504823cbc7be805705ae079c0ed82f1a5e207220e0c4ad0d8e07047da82a1041e49e414e42a1805e3eac0258f69000e3f0417281ad03961fc446b87fd101207f49818f8f1efa091416b927f1e5d070611b86c70b761d7432b860b0cb638a4715817725e506fe0ee80090405001e0258f69035a0bc43fa8f8f000e083c1088219042e07047cf8fd51f6a092412782511efa3cbc7eb81e7011e181c2e78fd30d8e06fc101880d11a62274162802f1f56012c7b481ad1fb20e2c36d857a837f012c7b487f51f1e001c10c8fd50422) (q (ReplayFast.packedGroup 6 0xa1c5ba8073053a158c2b381a717ca051c3f280891c3a33442f38fa109ee10f44d687dd0fbe1c9446a88c70f8e215c07a83b7018e0dc466a84af08d64c1a3f2c553087a1554914847119a633541f080c701ea1f0c47087e510ca062c0c8842902be0cdc3308771198248ac66f49ad834e26b40ad41a38ab6068a62cc54b0e023f024d6c14717c912ce27e854509360504259465f99b24d2c66e87890f26337c66d934b19ba14c45ba82a50cbe2b8403989ad19a211849a649ad96ea0a94039934d0ab2316232fd261269633742988b75054a32e432f8cd100f2072c22980b119a5197e5ba8cb9135a197c66b4cb9829232e24d6c7170bfa1c1c39549ab872a13a232fc7170bfa1cac37484890ab226ac4d6865f025e0b147a087050dee14542938e29030e044436a53538ab6208404f80f9005a053c9234f418e2e1cac7a0877ca6a3062c285842689671c1c259534f8dd21caa930d34b19ba14c45ba82a5099e13442818cd100f21e243c98cdf19b649849a6ccb9158b05240e5c4f50a9a056c56281caa4c310f4229844719a6498466a534ba6962dd4152934d19a201e427e872719ae14b42a584f50a9a0ccc65c87650ec6052439a815b19be1f743c688d519b6223c32381cb08a6334a9a6c5032697152c4d589ad0e020ccc3b5876519b61cd43c68cdea693140c9a3c5fd0e551dae2a5870106664b743b2876b26494d1601e8080a687046404444ad8e3a12b29a0c76b267e1d9a964c54509360504964533f8c6e49e23b5c6410e161daa99ed275027a04fc99dc09f00594ce62ab839309d14cde0f690d4905f20bc3f353358e2e314a627c555189d4cce1c7923526630ecc3d8c7b110b94cbe2dc85fe81a31edc1d840cf819e0344016532d87ce4cae29d846b082d4ca62a9814703194c9e03c9222a64b1ce439b859a90ab235442a53238e2a1caa990c363263f4b940ad53198c824c6298ec149107f13dc0ad47ed8fda20fc1b1531b80f22b8a98cc6370b3548be33e922ea62f14f493b531586ae4b8a17ac55505e9208e4698822a627156433c877d09c6035c6284851a5fa2142917c55b01c648ba254c49909514c46257837b06fe1962987c38f07694c3697e87c2988f13f4623530b8b7e1d8a983ccd306e6335a3d6c00f11121eb2981c5b30b35494e24486d4a41f154c1a5920e98b310f4227845b19aa3164669524f8726493a420c3b524a61f7a3e6c8410f994bfe44d87c69f073f747b781e71f054bf64708864864f1cec19392f98e021d92976c28505062baa973c07300ee2dda971c55925c54b9644d883c988f126c623437b89360dea035c49b00d54b8e33d8780918b231c46252e18a8e191c3b052dd8e3217cc39552db8ab21c5c3bf4c478dfe311a969c47324894b4628a851706154b2638684b2a587155462b5273893649ca417c8db105d4afe24c8373094d4a3601e80bc90532384414528b8d0249e293fc16724e949ee1c7887991c221e426552798e361c742cd5271893649c293bc555090a13fc2b152758a960ccc0c3486b918e21aa62dc07502b5316633c839307ce10ca62bc48b0ad1315624f852898a311ec21c4c4f8a7612042b14c4b80ea055a624c6370e721d82623c54309652f4606b92309097126c42547ef90821fba415c8d510552b16447889b91aa1f723d1c7190ebb1c542cd42a598961d745e88c47054a316c3d1878b158a31644358c4d118e31243f589868ebb1d7462582a51136316a626c54b0e760cb43b24ac5854a316c2a8878b0f221e3c62c8c5518ae14f42aa85010ac610f4245848108ee12145628c4f18a231341f080c7071e109a3aecc4b054a1d7462d48cb91a6232a152c2a5189549861f3924f8cf210ca924c149068a492246fc8df0fc9492627a854d02be23940c6523b8e7e1cf42cd520d893e1cf43734fd98b6617fa25ac49b0969262624d84b286f70dec2574987829a1fd2405c5b30cad0e5e24d84ae854b1e8c4058397054a3164295c54b1f550e5e38b87a30a561cac2ac880b0efa0e5c35c86bf130e31643cb8c55035215aa4c3c54b0ec1202e38b87a30a561cac4c389890e7a0f1c39a880a9faf06a42b34fd18c121ae4095452b8f46140462a852b0f2e31647e0c7351f570ccc3b248e591ca05623fec1470fe914ae62a854b0ff90e5e2958bd10e2e0e5c629c55906ae19ec3c143978a56314c5e8408b82a20e5c2744089811200440454c5398ae1c5c2ac879518b21cd41ab877e96bf1cd4429c53d0ec914ae56287170f46261c4c48b5f028e14ac3a087350e7a312462c831706761fd43f288e110760d8c1448c570f2e3154280872b078f17e41e3452b958a2d7c2958c59028e1c5c2ac877f0efa0cdc62988530fca238441d8363062e0d4c624452b828e154c38b85590f461dfc3be833710a61f94470883b1116314c295876506260d8a7cfc5d30b664b82295c52b0a7a151c62a8c4f08b6072a629c2890cf6315a429c5530fea06446248559018e31441a986890f09202e1528c5890031a04342859a8f47214c3808c590f46316c6298c550a02312c40587170ab220044c3898909463e7c29f81a703521bdc382856317a22b1471483c70902121423b87830efa313c626838318a21d0439f8373018e312432e83170d9e093c80a4f9f8e0231641528c4a9efb1bdc382859a9c571c5c2ac86f30dfa) (ReplayFast.packedGroup 6 0xffa9f4c5b527d1501e3238649017950160a481589a5b34b461b834b1c0d500e1b984a883f7023c0fd540188ee15a29ffc20506194ff62408568a7f74a4440c53f980ea4fde1b98fbea7eb0e4c23983daa78b059c9e2470b8e161d8a912c64724494fce33086ce8ebb4d2496e875c91bf237c9e953f18a8e191c20b531b80e64c6a9f7c50327db17f41e953eb8026020a9f4c5b30ec54f9e071843aa597183c96553e58d92158a9f1d36508554f8633e93df88da10da9eec05f26894f6e1b78528a7b319ec3c153d78cf633029eac07701e94f4e296855ea7a319e421953cf86e6472a9e6c5d324754f2e91d877ca793152c19353c78c12166a9e2c74106154e0e063938308514f0e28583fea783031c0c553bf8a9214a29bcc15f26f14c061f48549082e05cc9804b7ba77e2dec27a8cf8a77f13c42768b7ca77b01cc562484d909a1fea9ddc6830cfe166a9dcc5bd070d4ede1cf84e8a76b031c9844877894e21dc20053b38a6648d443b84a6a7631cc441c538ba716062a9d7c5c107054eb63a08784a7570e4c219533f8c824cfa9d4c7150dcd4e9e2e393a580920e129d1c855111e157a9d0c5c107114e7e1c7842481bf068c06cc0d901be00b2912c46d24494e7639a939b8e2e1df29ccc37323e94e5e2e292b6a72b116c2af5393818e03c29c8c52d09da157c44b87cd01e14e36435889089574e34255538f89524e362f8888d0abd4e2e2638426a713012495b5387868a4e160af8cdca707142c0c553818726124a9bfc6850d020be29bec6090cb13f0627c8fc0a6f7138c21d47e186e614cc3f084a8a6f30d24994537780920e1a0abc147018e055c9aac89b26a94dd604880bca6e70e3c063935510aa0ed29b8c4ff0acd4dbe16582c5030d4db6263815aa6c7059c196873b26c54dae02d808286ab0d549b4c7410efd4d9e3bf877d066e19840c8842926cb21ac3f553638ece1d9429485bb0c1a19629b0c40f01794d7e29e92f6a6bb024c05e535b90fa228a9acc53f24ed4d5e0b681a28f6f0edc3db84a6a6ab1fa443488d8a6a714fc97b417b988e1bfc0bd8762a6a300f405e801b01054d3627d92c8a6974b74988d3250ec94c261c78426a60f010c1c252f78a02158a976c37309520fe443bc86110ed4b3641080ff013e02ac96647b186ae2dd2068c53306e6034425443b187621ec41fc52e38a0222f629f88bca59b3344962c14f00594ace26a8cd0a53b213c4718772a4d317041c3526787ce10ca930c53f0ad10a5690492a70529495e1f08426a49f142c213524d8b4a4822923c14f025948ce27f8562a45f16dc1c3522b8bbe055a914c53909f2158a90ec679242b1cd43be442587c210920a1c143070d48460268386a41b14ec2b1520b82f61d927ebc39307a53f0629c85669ed300fc02184b09e8301842744cdf8b7616f43958c5189c60f4a470c4430c46236e1fc842525fa216a46cc54f26a1235e24d931091ab06949a948d38b5a4aca178c5cb05e12336239924e918f09dc97648c18aae31420e3c5b1038d022e2ad808a917b15547eb48b78b3e2332457c1b9258922ae0d7920a913307a4926489583da495a444c1b125390aa60d69268831f154c0c741d5835e07520d9c1b305510aae0d982aa83b306bc0ec41dd835e07720ffc1b103fd07ee0d881fa840306c410041fd836207f2101c1b104050dd61b3837486ef0d9c1bb437986ce0de20e2c1ad0389109e2a784268957126425544a78932129a0c9c5530325062e2a9818a8323154c0c847738aa21dca215c54f085510962a784248853153c21441c9835a07220e1c1ad03851f2e44a87ca8f4b234c3d247d191a61f423dcc8d30f71221e46c92cc908b236442247f391b21fca43ec8d9115d218646388608f93231c3e4484f91aa213a43dc8db10f5217646d885c902b236c40a483991c221f21c8c8390721221641c88c0910720e4455484d907221323dfc8890f7d1eee44487ba906f22f441b47d3917a1f4a2bdc8d70af51e7e46b879e9103235c45b47bd91ae1ef22bdc8990af51436443850c90ff2214286487d9102143243dc8830a19132e43f84ca909f21f426547a990f6132a1c8c84f0721003e3d4800e8f4b1e940074cdd829a06362a9818c99b713d42afc54d0abd0dee27d854106f533662a99214895b15642564cd788e648ba66ac73525c50ee601c83b899a706c497b48218ab62082668c55b248d33062ac922a9973155c919438386d60e0a1c4c36b07111b9e24f86e6825b128409641d1836a07420f0c1b703c115a62aa85688acf15542b345658aaa15922b1c5550ac512de24d84b68963126c25843ef86de0fba1c2c36b07090e1e1b58386886b155c21a456b8aaa15aa1cfc36d073d08360dc820c886f155c21b44338aae10ca21cc557087110ee2ab843a8f0b15643c2477d8ab21df23c0c5590f01315e0258f68856706ec15941a18ab606825f2c55b2421066e2ad819a833b156c0ce419f8ab6067a3bfc5590efd1e0e2ac878296eb1cd496d4ae18e3648324d6c1b9261121960dc926690af13fc914465f8ab64872257c4af0cbd1f9629f85550352315a257c53f0aaa2dd415285011fae159c2b18ae1034e10f40398be50aa612bc93b8c4f08ee33446698cd509ee0e3c1f080c7084e219447087d913591f767d286911f4512be152853f0aaa14047eb8ae119b6)))) (q (q (ReplayFast.packedGroup 6 0x5364a714e179c2e537aa8bc51b0a32545aa8cce250a36146416082b72a2f0c2c12a830ea9133b6c10e8ef889bf389417f85590aaa143ca56832709be4a0470c94891c4a17f4044810b064a52d226fc4df099e1cac1648eaaaa2b50dc2f554ad9c4a143c19394ac9c4b15642ad83591c4954460dc820d0b2200b2a87c2111d2554267828ecf043e3a4a786c51b0a1e061a743c41f19e93896a8782ff2a1239d42aa855b035602ac08581111c4a3b4474381ef1d2a16e40e84ebdaa223c344d68ebd042e3a54a29c04728a5544610d82231d7a3a5404a820d008e15fc0e8550986ba5424a885513822206aaa88d4b91de5543ea8494b91de60bfc2ac8555054a0c54a58550d9cba39a41088e64aa1352e4a84550b80a6107c0665509aa0e05f473a55078ab615641ac55058c0e07f2a81c6db0555540668187911a1552b62ac94ad0f221e5c65b41d5a5e20752a7fc243061d53f60af9328a9f716e4a7cc04103a153de2f59437039153d644088a0a9e717fca78c5870cb153be365829ca9d71b1c14e5489a91253aca76ce0f0f223822a75c5590aaa1e3c3cc8e0ca9d3107c59a4e9ba91215642aa8d9f1b4e1e346d14e2d9c4607bc7494e179c2e38b40f78e9a9c2f07c470b54e78bba0782a60d4cf2981536672e81e303e23984a678e7ca8ff0f3c04242ffa8fe0bfca6c85590ab60d6473a54e59446286c3c48a0e85ff1464197851b040a0c3c15c947f05fd538e70a81ef1cb953862c581df0059537e7478e1f03e63b7aa6ec5d903c1536e02f805b04d95366197851b0a320cdc9ff94b8a9af303c1b98c08a9ab2b0c19d8b049c6b031c71a54b98ab2156ca5c94d5295e528ea518c16a9ab52e42ac855b17e63484a69c3491a19534693582a8a99f176402f81e0a99b18140ff54cb821606aa70bc1f51c2d3c2e7308e5d03ca3852743ce2503ea3c2a70cce191d46387c0f28e8e9c3338640f181e91c2d386670c81ef1d0d530e58a8789161d52263a485590aaa532ca6194890f2e382aa61c5590aaa1e54a6154cb8e921e1c3c59488a993180c31854c7883e487aa3fc5550ab651faa62ce931d9e078c75354c38f263682775ceeb1d9d3aaea6194c51d0e07c475554c583d6078c74d54c39d1e3b7c0f38ea29dd71d3c77554c1a90e09c2a5fd2f1292152f62798d74a97716bc36d86eaa973156ca5c8bf186860d0419e8bf0a97315642ad94b91a260cec5fd54b98ab2156c19c833f180d52de2aa855b035552d673883611cd152ce3c48c7ea96331ac3c88c70a95f0d2c1a38bfca95b15642aa8caf0f1632c2a55cc7f19021e2463d54a995962b543c88adaa94f31fc3c98c7aa94b0154a4254a3868a3522a50c7f310320a3aa4fc08f03fd52763cc878f0f2a3832a4dc5550ab606ac73a54998c0e07faa4bc45b088a115c6da54958d36524e2e585eca91f180ca47549180ae5212a47c6910ea218baa46c34318e1522e02b81d8a91315642aa8da51b461e246ce54878ba6155c2ac86090d721a2aa42c5cf03b1520e04793fa8c7f18fc2cd548181220392a3fc0af035551f602b85cd03b151ee44593d389da4f4aa3ccadb15aa1e2456c547798f631dc2208c74a8eb0764a39c5ed28e3220c40344c980b6039217fc51b0a1e0cbc0c342dd85fe07fa16dc2dd09920b6aa37c503010d51b60199208a8d749b431853fb8c0e0a3c9fd81fea8d30a3c94a81d8a8cf15b42b98630a8c7518c6d784471ba536a622c8da8a8cb110c2248dac9b53113422f8da8a8c711042298db6a8c3182432a545f89fa150c37f83968ceb19d41cc843287930f242db804307114e4e222939290ef13bc43b545d8b6616ec39550d3808616dc1e48386a193183c2df822d0cb1428e86690a30d4e43227bac5bd0b821d8a7aecf7503e207ac0fa8f5c9eeb434c0f981e71ee9434e8698f60a8b7516c8b7910504224652a2dd45b04260874874545ba1ea085c8b0507f9eae41fc0f29068a14f417c83a81e7214d51660f381c4a8af079c0f590eca8ab1cd4797515ba2b643bc10b918ea3434684a2a9113044243faa2ac21d043e47128d0d0ef2342088c8c754538b7e0742a28c1e703d643ba255c4ed0955513e07b944d8f9a225a46fc4ed11bd512e2358562a893086481950d383da434aa23c429288b14142af54438f021e0c38e923aa88313940a78151086a036c016543f8a8a0e5aa04d409111950f690b87668a2f145428b830c87db0fb4016406b89f601aaa15c12d00590f7602280490961033ea1580cf285606840cf815107b950ee93c878290eb0584410942b10ea067aa1cd23b25171dfc9458780a5db118497648d5823e02ac46a543791061feaa1ac523082d50ce26a84e507b150c697881d8a67702ac99d542f8e260b7aa16c84d06e9491e0b49246a857053c5f2542982c2061aa13c5ed00f650963dd88a8a84710c4249542187c210a2a0fc6490ecd50761028306a837148c3c052c582a24b12a0cc0d5033d505629d9414a4f7153c93d54178cf61b3a9fec53b27f915ae27f84870ad550562418568a827163c32c53e3a7c6064a43bc53306e621da0abc38f02ad504639f8784a81f084410f821d22e1503610b8219232d23960a388e52651502e06b811ea5db01d40e540d18a660f8406886a325d94a761c7929c82af01d40ab43bb87960eec27445d58bae1754274540990ba) (q (ReplayFast.packedGroup 6 0x1d4645553fa50e12daa9ec453163d235e91b933c89f713ec46b553b850a0a2456c54ef867e0cec6894bf197e253bc603480989fe11c44044a91850a0a245485539918e09f4152553787c2031c0c59365084d54d697f80f6aa670a1413f82a48df70cbc29f87350ece14ac31e864f0df649e4400877ca99714fc27c94caaa632fbc67b80c715dd4b2627c92c8a2c743dc1c89162a7ff46248f18217224940261a9874120113c7e7708f170d363c7a804c16706524ffa7ffd01b1ffe085c80440ad86da127427440a1814202b4016552f849a09243c2552da32243c411191a6aa574644a94d19b094a4122a93d1c5237e0fd48e054ef867653baa92c3db07aa16dc95b552380b6548601e8084aa3f1cd4a8ec67b0ef9546e22e845908862ccaa8cc4990a6621eaa8bc67d27554ec60af93b0aa27061c19780bcaa1f25fc4c0802caa130ccc3b355078282061a4c4c53f1311500e06b86890871262627c8141131105462999402824b0544092802ca9df0ce419e8bfaa59b044c96647e189de1f8266fc5b319bd3b463078ed0a9c306dca7054af823653baa32c341295d518e6d49462a8b31134a3244ab8a5a12aaa06c5a528b10e46108940c86d30da41c84e958a7e3a52a25c53b289523362ac88cc838f06b40e3538f89da14b49c752518a7e4942745c4f91d1520860d28820a9ff0abc57043ed887210dc1cd83eca9c71c7438d923b1c521e02a6fd25b0aa61cc43fa815f098620e2928c1a924a1236e1f088da91c30f8429b88e090c3116c200886127a553660b6855b0e76151c29454cb828212c2a0cc1a502c25062a60c7010ec552e68c191ab04264752995c4f509e229928aac4fd287d44ce1b5836f2655437e27c8539072d3e0e1b7836d08f2035c21a49b7936226fc33189b69eff3dfc7c181ed03e6437a890c5571d71436e29387669eff3f748aa81e5224122667ae91331132436c0f78f7e86030c0429454b788ae21da75cc54b06de127475c54b588da4fc251fc43d27de4fc4514ca3f0882114c5144a3f947e111c51253f186d60dbc9f854098e6a15641b7849d0a96058429448918a5e11041f0940927a521864308890a96710fc9e754ad86de0db49e8549b803200840438489010144ce7ae8fa121ea079489953ef86d60db49f74eb38b363acca34c7930f321e3450d8c5914454be60af818c9faf0daca2f4ef389fa3b9e2a284b091bf13f4258418d91be0632771c16112d13b6e2a58eb89da308a432c4eb98e76059c2944eb38b36283c3c7879514fa316453c4eab86663a8e38086e29d3f280c1b98a0a915f02544574e99a8c21954305877c9d2b11e40d485689d1f11cc7eb4e8b8a7212c2738c35326d138e62e986110b35387e16381869c33386470f8eb9043a3a2a70fc2132a1d38667678e8f042e3aca70bc011003602f228dd5090a3608741118ee28a373a3c1108e9e81a73a6c05182ff095e39c47798edb01a6146c97c8e250216386470b8e2d2a2e1764109821d04420abc0f08e8b1d3e008410593028a37034c74d82ff014612bc7388ef31db615642aa84cf1902264463d851b15960a0463e876b2965146e74d82ff014612bc738855518f6155c63b851b1d3211040588c748a373a6c17f80a3095e39c40898e2481a73a6c17f80a3095e39c42ab85591d9e3a3c10b82231d663b8c069825504b609747518e391dce173c02b851b1c3e38640198c8118ee0764331841f0ffe31f474c87f30d8a07242d28ede8a373a6c17f80a3095e39c4a348e2481a73a6c17f80a3095e39c47478ecf042e3acc04a82231dc63bcc1058edb0a3614641858e95055a0abc76892f9293602ac01680d3295a530402f8eaaa95b3864a6f94e12605526e2ac855b2936320297cce9b05fe028c2578e7125f1526e5e9834b18b91f8e02485bd0fc5522622b8d76a5f315542ad81ab1c493bce2ac855b06b252e474a4ed18ab2156c51189690696271274ace951de608747684e99a9123a6275ec6770ce2166a738c1b505fe028c2578e9b1d7a0adc163804703a215fc2c185bf25f251a47348e7104423a02a34c5550ab6532a97cc4e10a3604b417f80950a36146426e84e1005a0834185951704b601b275ec2ff014612bc28d8519056e0c3c97c94b91d794be628c82b70a360c3ca834f0d8f12364274dce9b0aaa156c14d81ab05fe028c2578f0d048651a2786cf0d1d360a6ca4d4e9b8146146428792f91d353af6779851b0a320c3475e54699ce251a47324f0d866e146c28c94b906160ae42aa855b2a263c32a34c21704363974a298e809db7146c28c8e7d837606e4187461b8c36166a712ce691ce2087472e489580ae51a20d7c1af1129028ea568edb01460bfc712810d022239f2712c0a31c4a52dca5a4f0ba5e2072273ece611c2a3c2c0f692811cf907060e082aaa96b146c28c850f064a061c15c8eeba9fe0c2a76dc0a31c4a146c28c824904820c3415a83109d0f04349ee44df80be0202051d4ad29b2028c0be8e688147137ca8c94d91d1e389417f85570aaa156c28784cf2a2e3b3c15c82bb055a26240518e170bb20c9ca5a8eeb03c206ac1ae806502263b4471c8edb05fa098c7598ee7042e3a1a051c1b709ba133c01e94cf00be021c04081e1021e15f4a7083d301464adaa6cc4df2a32538ca8d803d00be020408594d8aa370d8471654e382fa) (ReplayFast.packedGroup 6 0x48eab32c7991c09598eb3187910f2e381ab31cd990f12366ab29d6530f121e5c6be55fd8322063c25f95fcac134bf492d9608a7ab0a0c9ea54478fd6511c43584bb08554e0e063925b25fa58b419b87830cc24e0ab1fd2792a3d53be073963e97e353bc5f84cdf8a06337ab0ac4ed2c2905462778150aa4703e4a9140d1889203429b1c54b26c521d60d288748f6f13bc3db5333887e4cca9bdd37b0f05513ea2793d2acc30224002565f8bee1caaa22c4f3288913162628772a88b11840639444abff01cc63455a181825682ae6d5cd0f221e645a555cd962a1e34588547b889e5974a3d53e38f322d22214c0c72b9a10a29b3c77f066e031c22795ff097e12ec9b3850b27c551161c79444acbb113cb16565b9c061e646cc56599bee1e646c856578d0e10eab2ac7911511594e6bd87911b994eb61a993ac990f19ec9cd4ad395a601d464356518d1211bab27c55d016206aab26c5f30b35592e38b8e70ac932e943c98ba2ac8f591c6d387931b49591e3c687891b455916058963eac871cec196889cac831e245d2563f8aba06240d5563d8fb2056ab1dd23104a64eaab1cd6390f261e346fd56399bf21e246fb563780e6056ab1ac465277958ce2fe83d6ac6301e4562562f9da614a2b16d2fd24b6031c927c191031e131c927562b828e0642aefc4752bbd58a6023941ea787496c42e93c2a7b712749ed562784fa03cab12cb072c47113c6b9561bac362c1c2328d78ac43478c8ba82152335587e2308447161558762e19102ac37118422f8b1088df035c237961987ce10dab0bc7d31091585629684a6ac27128424f82b2ac23113c6c9560f84fa0a0c15253df87ce4f7a9f0c3e727c1038609784aa81bb0374070560d88261d8ab05c845114558260639383a706131c215560780ea00129d5c3e708d24eaa38ec71b0e3a4864a8456058fc60f4ab01c07501e951163f5925b10d6222ca228426ac0311b433e86d2abff1df43bf8661066e511c0c785070a16157c9c68428abf7113c297855f1116496c97e95faa72b14bc9ca4c558b361d1462a55fd8a0e157aafdc3e12717031c9c555f987ce27420c5c18b2706141c97e888b19b5511e3f5925b10d6222ca2353d187ce11b49e855f788f64f42afac0b11b09224630e8890aadf0ccc38681412ade1d8a7e9cfd3223207948a743098612064aa71d4e30efd57ce2de92b69cfb059c73e55f18432422aaf7c0332bdb16ac0e455eb910a201aa46c33b291957a63f981c8a9df0d0ca7755e786760d0c6a852c38a7a4b0aaf2c70d2b35578e0f494a4aa6754cc13b8cacabc3496c3fa48d78156235aaefc393280557760dd81b9060d576e7ba92b6abb31cd497048c181ae19f446055d7871e10fc1d955d586a63302ae9c06503c157463be94ff1c51573e2de85bb072d573643687ef0315572e2c38656905f051c911818a85df20bc17755c980b600b2ae3c147029a2e2aae2c033039156366a7958d1aa9570e59f8b2106e62cb2ae0c40b274956fea998cb304ee341aaded25d01e95006a00818eaa73231ca9c953315ad15c6155857125f556ee2d892faab730c940b38186ab6f024c1f755b5a4aa19e423b85130a2a10cc271877ca73f10fc9cf43818702437aab2c4832ac910be21784e8ab67122436b55b1a0120a72ad7c38f2b4d534e1a594d2ab3f0f84acf43298652061a9a0c735268156b633d86891be1569e06383e12b4d56ae1418caca83f08acaaa520b8b7a0e0a431c335283d212e27c853f2416212a1ffc45d10c60ffaac3c4ff2b0d56a633e8436ab4f06449b2959eab4b18641f755a3888a48d2ad0c0c50f3d130e06383e10a6e154c0af833b0e62063c26087e7098621eaacfc445084d4ed622b83e12769567626c877ca7af0d4c9eb559b89f2212aaccc4ff072611c41ea47cf86da1f3aacbc45701ed218e07987cd10c556563e180f486d307641b48806ab270dc4745559189f20f74934558f8b7a16cc1e9558d86e63582ac5d53b19650ffe22e862707fd500692e80f2a4ab19e423b940124aa158a260c55307c2031c222953703161304ac4c87b0fcd561e2388562ab0b0f84a8c558386860cfc69955818f7601ea9a0c3330a964d02abfc73526834d04a8f557d88ea4912a0fc735283d20e696f8376884b0f8497e883909821092abdc00d03c12d9e5b380771541013e0279396aaf31aec3be487f909e21faabbcf75070555d697f80f4aae709ec850533d8036059499e540b88ea502aab8c57f0b021d1aab7c545096e49ccaab9376aadb16142c98658aad7478c8da821d224949a627c884b24d23a2aa09c1750a5114162c094128803183c10643fd87fa14142005569aad20d241a28d32aad335a41a58d0ea45f0f0c91755678dba1d1aab2c47907dd558e0638426aac3016c040555f844e55529c4c5c1271155760a393c0aab71514164953e899f133c29455598ab2219404a85290e7e0832aabc5bb0b7a12da9d8c5532761555604a80bcaaa71514a9fd2732a7d55461cd843aaa9f1cd43b3554d8a8a14a2aa5c67d01ae10da070c0e100592a6e229845b15355526691807515ed551e1ca85e2aa8b18e42cd53c3a7864ca2a8bc62b07fd27462399516824b05845f2819f012204924e7c9cf13a200b29c0c3d927020f5aaa1c05f0109518621b843b0726125aa08c5bb28c2504432a554195ae))) (q (ReplayFast.packedGroup 6 0x485238ec71d0eae237459d891b12321e443cc8b41167a1c5c90a921d1c5657643308b3126922c9c2208b1b09e64e7c55dd38d0abd2a8632483308e3b1d5c46e8b3b0a5e1c7459348dd91ba1d5e59f878b0f2a2d0459e867b0ead23767b48abb15fa0cec55094fd0fd2226c46e8b410f1e2b4c59e48dd8e3a246c48c8735273614f49af88dd0e2e14049bf868116be1d8419a945d0cb12bf657e8e69167e3f9cb258afc9fcf1e2c5a04af38a7e2bca7b4c53f1d031404579c1a70acd237639a87172af238ac3b047578e2e48549d6939b0aee2cfc57e8515066e0c5c3ab8e812496495497b848116622c9c1f0853706c620eca6f81a715751d5e48c891b1d0a09d4367861d0daa1c5c90a8b3f275a2bf418b939b0e5a14545798e810a0249dc240872b16362c9c37485370eae2374550863305424c72742c3c70e7a4e6a740c79716751e8612782670da91c7638e8b410f422cf43c78b0c8f432c34742871d16821e847404e858e3a2d0458693fd1d031e4459d4e758c8e5302739c54b21b539ae32983308e3b1c7439a891b12324dfc295471d8e6a246448d854b0e3a48523d6c7ad10211e860d38abb161a39ac7348afc89970e3c27b81470aa61f643d0925b25fa4ca49cf85090ede132a735caa1028e1fd43f4889b15a539a629e832695a74c5c58d84f715e60524569815a9cc3140438b872a9c9314e47b492688aef1c5c3c141c18ade15dc0e092fa8c37127424f851d0a3e186a5d4c5ad1c912d9eb238d9d1b421e1c6cf46338c662b4e569807900e62c6a319cb671751128e2db838885cb1814a4f41db87ea0e9c1ba40698e4239a403482e503b5119e15a908883b7076c233928320b241d42d58725210a1d3415a907704465b043fb87fb255e4a8c37586f10aee128c252862f0c6641ec35483f10b6e41f41e183829cbf49f444448cf806e41ca0edc46705ca41d484086c70b664a0c82c80371cbe39843928729210a16bc73585ff0b0e16242ea812905660b8c15a90770e9e076c83d84a50de2233c95792df0fee0ee497d83f11cdb083c32c41db8b5e00dc0ed92f525f539ae39290850b5e1b1c2d980371cbe39841d082b520ee1d3c724907b248204a40ed92fb0fee20d495786eb0db20acc171832083b7085c0ed90709c93129495692b10de11eae25287ab25590b9672482e51cda0ad40694e498942127c28f85211cd609241598241056a0c32034c72100d2119e7248e4705ca40a211bc41f0d3a1e6a0fcc69308cd01a63908e69250607e4034823688cf107c23347af8db6048c3d748c989aa5b0a034c5d90e4a1ca41248241000e537403488c88367048c36d8e81036523260918e731cea1b6c7408fe705da2322740c5a7104e1ecc3a686ea9ceb3a0c74284e89ce739d473984e8846f0a7c74082370e4a0b527f3c2ab0db63a0c74296c28ae3203493588230ae13a0612581230b6a16cc8678ff10db60924120824d217a424c8668607011e0bb410192bb055508de11b8e811cfe0b962ec96c4846f176436396bb0e5217fc17282369193399473196c2846f08dc32d8c47021a04543f1800707a91e6e6c78df10f2237e2172c0b12d7507e60918e692506416401b82e520ee1e6c84085b30d8e5aec11b8725210a02c436d85af01ce196c32c8ed10e92182483886eb2106232495787bd25261fdc15592fb03f20bb483c824f021a04547f38f4b2a1641f2475c7971a011e6e734928320b216ac0918725210a1b6c3a686eb11924abc46592930fee23ac0d982ab2d7a41c4123908304861a4483c877106721e6a172d28320b2048c39290850b5e1b6c3a782e4ad83088c15450738b565b02172c6eb11924a4c15582e505d241e412190709cd341cc2ec8e691cce5b1e39096c58e525b0e00381e100d213a241cc7f9094a20e2b60c223291e5afe93692faa97f52fc0e456b380765acab5ec21905515ace10c96b2ad7708dca755489a9122c3ab5ccd77089636329f5c01b27d55ade84b81e320ed5ad600d801301015ace2d592fb0fe249f430288aaa9931a54a644137894a00e409b504f8d26532281cd039006e00ec8275039a07200e488056b187a202220d9c6db03655abe2d7803703915ab60478cd32d5703343df8810ad5316940e456a7900e204cb52c1d9001207fab51c52703455a860a6819098b713dc62d569f8a5e116c66d470f8e1e213a1fdc85d07f505a60b4819a87631a5c1d8437982c2068a09bc1372c2e0de2469c6db11a55a760918134ad375a3c9c08496ad330e541ec5697804e006405e5695804a005c05e56938a96182c306852902ee1d92b48c5c126ed5a3e2818501092d0fae1f5843aad1b001c0f085d907b15136a2680f287f70dcc1fd568b82be05341a28192824b05e409256898b3e17341d686a50bd95a1e2d181af06ea21143ff55e98b6257a2263d0610422422a25fc4bf098e0ed273dc617041939e673c8e7b0a515a1621e818cad0719e49ce56818a7e158ab3fc161033d4ede8379027094a4192006c00d276d0b8638982e0acfb152cb3dc73b065a1d9ab3cc2991d7a1b3a198c331298159de97e925b2715580e2309602aceb113cb2e94472bfb222cafe5673834e2f92b38c3ab06e959be073961b1aee118c6ce418f82be0cec0c7566d9b361e346cb566b9a3a1e4c68f56699a421e3468e55d99c565762b33c5fb0bee) (q (ReplayFast.packedGroup 6 0xfc41fa80bd26ba419c04b93eb0d860f341de82730eee0bcc1ac508980ae023c0e9836703620dd442192a10f3e497c09182b5214d2bf601e8afca0e3119c3d586f180721bc2815c24b20b11bc60c09026859f41741678181214a1bc481647d78b9a0eac01a85a92d0e06bc31394728f57187423395e9057a086c10a9097041e4a0494790b1058e40bc85b86f107420eac7f48f508de300e42d482cd17521eac96f86250aea22a42f442bd88ce083c82d87d7074241c484682bd2116088484386f1058e40aa378c0390de10af6838908d0b521f5c1d08467057a416a166c03925590af615e82cd007240aa838c46720b62126107926e857b0b34167902b212a0af495647d788ce416c10787d7250242423ebc46720b60b1c3eb8f4d08ce416c107926f211a0eac01a90710de240aa15ec2cf212a129415e46f1a4de42342d4928f212a12949568849255e0af484587550de141c6233905b210e0884160908a857b4aa415e90888faf119c82d861d041e53ec848859f1fd2421c110908b041e0b3c84a926f211a0af416690892056129495483b907e21f5a7f4c10d011139961dc8039094a4b5a233c61d043e16ac10c908708ce3d340868089007a421c0869617041e0a743468e652bb20e84743956120e23fa4a3a90912d625832b0bc05d010158361df95f18e4213a2a3ac1e70b9a015ca3a5449878a020a233c2190c3a572c23382c52129119e10c861d2b96119c30e95cb043e0864af8818128925abc3fb92af0e9a52eaa81c1232a0557c60c081f303ca01a484855e9a0b641ac10d9060abb3398c10c8e7ea8935124815527380920e1c93992b6ab97572c11195f0ab97424c10b90b282571b1c09555c5abd2228aa86c5cd21b54e5e831824f1fc9430e41c9081858a41ba41cc5a10bd116be271872a898f228c3f996a882731f5c10790c32a1a4e5c2d784c7030a05dc09c929906661972263d0810426131a09cc5af030a04e22d7ce670422396a09cc1810b5e16f441c8333027120e68328211213516be8168211204d04e62dd85b30b3a083c01c8139214a417484f95c51e9e07cc2d783ab1071571601e9557ad6a02f296bd61702750bde1d080828273083c32d81812aae16f42dd85b30b3a0844834906f276e237413c82f71e9200f409c42f780721a341d592ad25be22a42f74139841e0604aab85bd0b7608449db88dd04f241bc2d990690cb61a342ce85810afe02f49ae80911fca03b483386bb20da181c2e581390bd6417c45082f711024b5c3a35397a186543410787d71cc6421c82d821d211606040c28177205600dc94c93970cba16742d985bb0b7a424484a908d03e207243fc92df255a0e841d593511e994e5e10e83332115024e32d86590a961ce404950c3841e514c3ebd56f2b8a424c1098211216641ac0c0804720660b3c8679553057a4e5c85490c30273048c36d85ad094a00e409c87d70f661bb2ae2c221043e085482d908b008e060481582cf2aa642542d382bd211257143159397211a129495483b8ab8b40acaa990952a724e5c846556fa10e428410c821b20ba0b0484b5539894a00e43d748d3894a00e4469551790424cea972d2e506c5493e43387e7249d542e03a844b01e1537e96284e8a93f1c4c415884f05c20e340e985e2a8370e3c225842aa6f70f84a8b48638a96218a78dc7171d0a1caa69bc5f12c2934d634a86a71e351c3603f933a896f152c3868141096e0cccb06956e9a5f1c5c9b44d2ba8364dea68ec28301e90d5638b83549a23485c1984c6186c60a9c3fe4bf78fd2226c62d4b89835215e257acaf51a5e527c69a8d1d0e0214ac39a87911a6d2bd6a4f8d350e02537c6888b89034e2bd45fb4b89a93e15e469a4af5a93e34d41998b5f1a6e347419e92c91a5615e40d48b8918c22bd2a6fd49f189a34d2309c14124e10fbe30983eea93f527c6888d1d0f16592c69b549f9a3a527ca85833b29be2fdaa85d49f1a3a542ca6fc1a729bd542ea858af517ee12cc5c48d2b18c33184598c1471661542ea4f8d1d0352537e3cb8d2ea93f34743cb881f1a5d51462db872aa7fb140c99c531d8dba14a21edc50307b54bd63c68787195d4aee2d19670a563173c30396a4a43b08e4119911a91574a8493e925f0ae622aa909c4dd09a2139426b85d5077e17fa897d12f21b207b47e9512f837a07cc7e950db83b251c42f550ab8686051cad34f8fa2fa0eac7c7508583e6420e1d59114a103421c84b821720b941f62d98654a0f73a14366478586ae038c3c285230a4e10ec27281a2a0f3114c9e94143988e050ca2f409b90ca183c04d820c86f7124c1bd8494a0eb0cdc9ec4311837606e41885073aa7212bc8398c7d05022b2a839c27904f62c42194c167065140a629b95169fcf51448974099813205840724e2b8afa572a2d7c5af2b8933ee91c842d07dd2d0633c939a967f0d7c8554abba73e13cc2978aba967b2cf490991d30d1e475259ed1d723ba1a948f0419b822203f40cd4391967a503c1c89158967b43b4883821521c52cee3608e84966301cc278922329f905ae0b5819a964f005415947b786e61eda385c6410e152c6e35f8e84961b166c3a286f7055e4ea201fc03f15fb040cab04ad395a6446c2d4911495a716c42d591f49237069441088d6923318ac3118cfa824b04fc09248dd8e3a2c323abd33f0d7a) (ReplayFast.packedGroup 6 0x4aea475c0210056054c05648c7a5ca316a265c549082d0a9638b8577279a1dfa0a1c2a502861c5c26588c712c212bc475867b18a64f64a8e83370e7a26c43cb8317136626d465d8be9078e05344af89af0fd2496c44d883b06c609d4b0786d515d21224672883f80f220fa4d8c71718a619ec68189bb137232f45f683c7029a4e1c3f4889b170213d4815815b15da01e414d925319d1258646381430e2e39c42658cc9199a1e5c25748c782861c5c73884cb0a023da429f88bd095e25843ca88c716e62f8c6658adf028e313c83a927724aa331466195af198d231e38b8e710a0222f425789610a7e0a9418b84b3118e2d445f08be7155a052419c84f12c1e4b94b1b48c7854a0cec4d787e924b6226c41d8363118e583c38e927715ba2a4c278931b029a056a4d7c7fd270e2dc24b0c2a5170233345768bed06762cc42598cfc92bf2e043cb8b7c91670dcc99946ef83e2435a375c15f11c9132e62c814282f701341c24143895e05ec3c7878b0dde14040a18d071702313c9a98af319de11dc5f68cf50686051c37541438dde4d7c21e857902f61e3c45985011712069c4de814312be25843b541438dde15e4459850102f61e3c9af843d1712069c4de8c4f028611dc1528343135e23745498ae715ca2b8c277814700f2132c0ad49af854a583c97389af16ee338467181472c5a13c4b1e49af935e2de4063962d0f864f524d7c14716f6031c4d889af0ed526f60448555054a339c5f5829d118e2dfc575814700f2316c5bd8e1d0fb2031c92d8cf30ffa512c9b18cca82f722cc37785010aaa0a9467589bd0af24d7c29e843d1712069c577808917de2e0cb0792e702f6051c14e8c5b16f638743ec953124b6512c3fe9363199d26f645986ef0a02342c3ca8d091ed22fbc29f817a91671bbc45984af137a333c4df8d0b0f2a4d6468449bf854a15e49af9317087a11c42438aef118e069c5c18bef2a621ff403995bc937b0a943c5878f1ed226f49af9317087a11c42438beb19e6231c575834316fe031cb1680732b2926f69ac8d06916712bc37788b30f161e3c9ac8e691a0d22ce37788b31a121e547348d0a91674d64377c4af0dde22cc3c88b8291672df4377c4af11660a944de89b3136a34143c7854b1a021bbc65d83270e0212cc3b583330292332467c85030ec63394323807919da55dc1b989bf17d2246c57480892c1e115c7ce86c91f9126fe9119378937b12bc45987990f22342465f905f17de26f44df82a50e0212cc199891b0ec633fc57786470a5a33dc678505f8a9626f44df84af028e32fc193870109661dac199833f199e1d8c67f850302be191c675818d08a633c2815c4f5204f0524b1b4e5da8be1bfc2a18f75269533de22d93bc9893031cb049594905f057c417417b9706051c2578ceb0312313c2b188bd087a11dc5778c492a620d7c5bd4143a8be05ec2de814298932bbc6758cf12b5e33da475c8eb1a061e6468348eb8f2a23aa5bdc0752aea316a465c1a924c1224e1b1889327a522cea8087970f1634123ebc52f0abd1d760a695a68ddf2df427b8b7b19ca517c2a186ff06fe31245be89b3136a13ac27b8b7b19ca1bfc3ae46eb8f1e341c3c88d03091612145768ce90996316a233c5b30d72195a179c5a3074a1a641ba960b0bd10bc630486bd0cb10af61e185fe8343102c91741818b6e4dda0bbc08f083e5aac101406982ee0af410a821b08ce187410780692bd249bc8564069858201a42cf860520ba419402486eb0342419c20580bd011a02447f28181053a1a34361906d0b960bc4831824920b2015c0f690da8303419c7a483c503010bc617888b9252241c410141a18dd60bcc7a481a11d0e41620d0cafd053a0124b0b86a50c0a068445086ef0f570e8404446ef8b9a430a0d0cfe500ae173404792a124fa22040ee82030342531c83641a185c619ec1289063034251941a28339182d06ce2e681b285e71a942cf82f31fca1bbc12590590f565a223e0c5cb0bda1eae45092a1035d1bbe0f6902a85e701bc05f808f00a603ac17946eb8b3e039c08680fd022a3d247f29067011e014c35282f385e641b420f921f0dde0332179cf491fca0eb4179824d20b10bce2e681ed036717b4a38925e80d3181417982c120ba41a43eb9067058a0b0c15a906f204e01a482f80550dd6039c07e8fe5011e1eac836825120c60b5c0d947ab8d26173c20f80cd0cd21bbe44287c08dd71b6c2d38605053a1a34360906d0b9e1d3437788bb11961baa377c6690cce107c3b89396877b0124377935c82ef0af410a8467041e1eac0bb83bd058200d42d4860520ba41a43eb906707ea0e9c0ed884325be211c93e88b310de397414e80e701fa3f9404781f9040641b4128906320e30bb415a905e9cbb1a34316874d21011f5e3658777822a0a72378c1b1011e014c3cf43bd88ce0af410a87ab02ee0bce1608e5b1cba41747a49069007a0434167d6172d62583404441778f560af410a846702ee0e841d583a503030b0482e8f490112043408a8f5482ef1eac15e821508ce0b3c3d582c10f560af4233817720b216a43028249049a418c83682f303021bc41b88377058a4eda179c84311020bc20bbc46702ee3d240c2c1ed0fad05de83885cd08ce0af42f287ab041e043457e8fe5053a00f4b0b81d31cba396c2d4818502ee060466890272112))))) (q (q (q (ReplayFast.packedGroup 6 0x10949948661066e15da1d8c7a90e2e314c38e8a1b1406245c4ff894314260ec42598a0a8f531c7421585910b2a16642c5858313ca13021fdc42b0e3a283c4a1890909ea27140a48713141e245c2c885950b32162c2c180b114063acc50989e51452153c1b583e10a5e1e343c48a131436517c505849913ca27fc1c783fb0f512f9e0d280d519a129c644587d694cb16442ca85990b16160c531ceb3124d29062c885950b32162c2c189979d6625f24bcc789130925de0f08272897314bc1f0844f0a9e057c063924f2bf612e443d494f86d600640158027004225dca2f950e92930064015802700421e24a8744c19d66284a215c71d08563da44b4442b8e3a245c21584c126be10f44a188eb17122422475c36b28be282c299814707c2057c24184290e5a1ccc330939b144514ee21f8a628983286c0af89430e6214dc24192e31211120e0a384c08857057c38e89170906031c5018a071286284c0a3845127821fac43587c910ae10aa241ca030a0214ec2418908885727fc1c7807508561a7c07a44c58fde239c3f5886b0cc60d24262842a8e3b1c7449d89170e3a29044cb897914ca14042aa815f0a9e0dac4ac88eb28be1c5c4a7895d270e1ccc3f3878f12aa281cac2894894cb25e4280855514821c7447587170f162572241c4830ac525e64bc871d12a1298e29b849906e613bc9d8885b10e20fe4253c74d094d29863c58a7c948325e438e8a4094ab2a840a14a438f1629e2520cf6912a128fe3ca8958939b1e3c3ca8a8c93631e3c4c249978e3a24da4bcc7970e3a265c49b815f06760dac4ac897928be253c0c6814d127525e648b844d12f225524cbc7970e3a265ca048958932f1e444ae871d8b2216542cc858b0b061c747b48eb3136213d43c88797139a2a344cb8a85147e4f4c447889b148250144eb4a4182c20064013812f06661c0493a8763034a501a4e6c9b10f2e16542cc85830b22162c38e8f691d661c5ca048c53150126c638e8f69136212cc53249b18b2a16642c185910b161c747b48eb314ea126427889b114f2289448b8a2f071e153c4e6940914fa05840a4871310f21f640ac8c5b025e24840d29274944b0dac1b685030bfa4fbca4d83d8936316542cc85830b22162c38e8f691d6629d43c5933514f925e648b8447087a28fc9f78a3692230dac534945f150123de24293ee8e3b245c38e88f70f2e24444c28979134f1c5c2ac850111d5244647b87950f2e245c4888a75134e10f49f78a2f089610fc49080b11485269e47b87950f2e245c4888a750e3a29f43fe87e911361f9c0af8731004e00844d38a430162039449081ab018e29647f7847f145d269e38b85590a9e0f84a8c8a6509fa23aa488c7fd0fd2226c3f3815f0e621e542a785010a7e22f448883e12a32269a488c91114b226c45229277144926c65038857146524464888a07124d269e26189738966237247bc8f70ffa496c445815f0676051c48b871d06d616442ca85990b16160c4b98eb3134e517c9958a410fae26c2520cc5914f926c61b5945f1362291452a8a4093630daca2f89b101620daca2f892711ba295651f818c9363245c013802101ce113c06389b129de03949e98fef145611fc53449a7922e009c0108a79150213d43eb8a490162039449680c7134d1f5e22087d6934f29e4073844f2bf626c40d58a49146e11fc7f74973922e1c742aa850112e6269c54649738a02155447b89170e3a25cc4cb89a78e2e23aa4b9c501117a0cec48b871d18b224cc59889a691ef245c38e898118b2261238ec7910f1e1e2c19e87330eda0b8c2a788f70ffa057c3f387e911361c7453c897314ea0ccc38087630c8e5614521471d8f161e3c2a7836b0a0214fc45e871d1502249ca2f8a5914d228cc42b958514891c763c5854f06d649dc5038a5514b2244449683e128be546438e4a59828e316a52ac54f06d628dc512945f07c2546451548f786d60064010898112f225f4a2f8b8917d24c5c4bb88f7010625c44b6807506e629461ac8fbe940f140462749e589124fba4cbc36b14e2517c546497386d629e4a2f8a6489970dac1b784ca929b155429f816727b5245e503891717ce295248bc94d140e0dac2aa853f015a298c3c7878b14b229843f2924b1d72517c48b81a713ca29444b9833d1662265a056c555005600842808717015a2bcc0a94be989024fc25f3c7910f2e1e645318a61063e29625f1c5551d712f862aa850101592e0eae595e8970316542cc85830b22162c7594b7f8a3e14642744b798c0616ac317926d28d919b65a58c43018e37e2335d44d0abd15ce33585730cd92dde19d8d6c9377051c4dd4b738c8a55125b8c53d0ac523862d083ab05990ec627886230a6e0f84221838f06e60ec41c7837311c12d46277922b02a12146164872a884f0e3c1b983e12bae21442134aef9eb21d347ad4aed9fae13f472e4aeb85924c2c0e84ae99ec607a486a4ae781c64f82572c52908064d72571c35728312b7e12982512cfd22ce29988b295bb13bc9d94aad817e5002549c4f71895055e27b8156937f0e3c85549bd818e112c1c7814726aa316a4ddc4f700ea4dca31ac15f2801003631a800c937348a4acd90df0b6e013491783c3090217fa4dac3cf092d26ce2a392249363031ca22965d2bf9141639b92d50a0926be93681c692c311840c6495f806a) (ReplayFast.packedGroup 6 0x576850868f213d055e344878481970d5c34480e31a5503261cb82d30961028e06583b102ae259405180c9130a25a42aa8eb90f1626020abc0a302ba062c0ab80c91445055e051853f02ad0b6e38e88fc82af028c28088bd02ba028c2808563087a055c0c585551456245c0ae8909018e282c05182db140e23dc50189ff09de109c03a894282af05740518501122e0daca2f8e8b143604bc45e894312120b6c47b815713fd0b6e3c38a12831705741d889da82bb028c1d88917003200ac013802102ba27040c589cf2c961e3c4eb418b831603244eb418b940e272447b89c70fca23fc1c790ab1275057605180cb0762245c0a6833f02ba269c0c589f326be0b6c50388f7091627844ef95af12050b6e1d889fb0f1e27ba0c5c78b13f50576b2580a30aaa245c0ae82fb0a022f8c4ac818b117a24b20c5c78f137a2a0447b8a3682bb028c28089170e921e2c4ae815d117a24ca0aec9bd147623dc4e68a8481931d044a640a381920ec44f580a314fa0d4c06483b113d6028c6978a7c8147032450780c9076227ac52180a31d71032e06580c91ed20ec44f5855b1d7229e41aa8a6081973da450780c98316150406480cb05b605741b243fb936e286a1b2c3b1122e27ec4ed855d0b2216542cc858b0b060d944ef89e518950d962208abb0cc24e7462942db87620b6c3c889da85b71504064815d86a25062065c3b113c225241aa8a4c819303242ae85910b2a16642c585831d66032c1d8964b13dd032ea348a850f22284a064c54103160ec41fd80c912ca575449b89848193245c1d8818b0a82279451483fb127e153c4a795d5019227fc5018a23138a0e3c279814d06961c4c3eb888b24b621e42848cdc8193062c2a089e514520ec448b854f06ca1e4452688ed1476275c297838f09e6053419f855f1116223c92d882925fa226c46c8cdd01960324284815d10f21c444ae9631280a056c0188887001e1ffc944948505560b6a4a7c9db197a1c5ca8f8c52927f279449f95d5129e28ec3c889fe929f2aec4a743fb87f60ec44a7c97112931e4450143fb93ca28a448b84b30cc227943468949129e4bf444587d727a613cc1fd494f8cc227949cf867b0f2228ea4a4c9ff14164e7c9c693d2927f27844ef84f3273e4bf4538454183160ec448b85411292253c4b6899713ce27cc4b28789127d279e330891717d21c5c9b483372cea2fb24cbc99713e657545f449978f12265c4b295d5130924fe22789e113f61c5c9c1888b2d3e24fa4cbc44f132e27ec38b938313b6222c6274997ac962fa24bcc20f2aa925c64f0964b149925b606389651302592c4bc494f932e008401380e50a8215741d8891706d60db44a7848f0a0617f41ec806f12da4f244b2496d86d6517c9e4844f13c2279c9e988970f9a4e4a4a7c36b28be113c9f7894f018e408c7208eb913c2279c1b989de929f1d241b5897112ca253c4b683731e1e3ae24cbc9170a8215742c885950b32162c2c18a41018e265a520ca410aba124c010802701ca245c2a0844f076216442ca85990b16160c7208eb31d7227ba520d46914261e5c5404a2b9d72286a4a4c9490ab63ae45f48355129325241d889f328120ec44ed83b1197926de3c98a1292931d241d88beb129126a628183d892931e5c4ed4541a8d2249c1d889031212252400c8027280e59f20c5c55d0b2216542cc858b0b0602c42a0818b135224b4b218a62935302c43cb890892931e5c49649378f2225a217dceb91519062e0c585410162245c1b7849d004e008417d94d91d72039449b96451c690bee2a08995145625720c5c541132a0dbc24e818b29b22fa20c5c0210162009c07289170a8200644ca818b0106593c17d80c71c6a3c8c75c8075146e1e2451d42fb930a25b403a8e151d7225220c5c55d0b2216542cc858b0b0632ec0c59645132d062e2c88541132a32ec2a48167004202c401380e5122e00641b7849d0b0602ec4d480c7031638d44db8eb90a52195c7f8806905f63fb411181d11fc926a62ae8a408a8315741d885910b2a16642c58583189602c41d88903122e276c65d89df1352150449f49a9989e26a449f4cbd8f2227ea627c44f06d61e5c9e98c4e935313cc447889b280a27022a0ccbb13be01d405d89a904fa113c1b5812f0a82513c4f34cbb88fe4fba629c79713e5313e4f9945f13cd312e75989ee97df179c98745418a82237a5f6c9810f2e25a25f5c35517d32fa43c8879715192fa650d8789144526563a0855906de12740b393be927301cc68e418b828e031c2279447031523ae8b6915f043a439a448c53f26e11ec606394008f5319240a1471d8f6224e2215c15f028e54da1d8c71d07621ea42158a1b0a622242260c5910b2a16642c58583098122464a18917089e26440398ac513891ec603a8073132910ae215871d141e22441d8871d122e2fa4227894311d61ec44b44be9922e4e7433087350e2e1564501854726ce3b8c9ed48918f521c7451188910f12286a448c71d1122280c21587010b2216542cc858b0b063acc509864714d30ccc3b14891922e1ea438e8a2306d61e2450d945f14161c0419988910ec528ae3c489588f531c742158a0e884b057caae43fb94d2279451543b187f61c744848a2301623164215871d141e280c29789170f5227fc22389430a9e286c39883b112d2057c66d888b24b6)) (q (ReplayFast.packedGroup 6 0x3bc1458ec70d420a3a145ce1b047a3b0401981ef198a1fec441828b14e23b0a145ce1b047a3b04077803303de33143fc87bb0936174c1458be3036e005c750805500f60e841d384a31d7d0a2e70d823d1d8200cc0f78cc50ff24b7c41c849b09ae133476281db1d7e16dc02483890176549211ece1b006607bc66287f310321fdc957823d14161a5459f8e3701d220e4107828b051e333c76185d317c61c940dd87951d9252ec75a4b3f9c3608f45058ec30d2a1afc1d08235086232fc24a46959c3608f45058ec3074200cc0f78cc50fe24a8476395e319963a8407485d91c6e331c5d486951d8908f670d81ef006633143fc87bb14c638dc11a80ff047a3b0c6258b3f17521afca114ba99c362ea47634b3f8d1a508c59f4c4b9072083c671423d83de00cc66287f90f76298c71b87fb11061fc495085a5292a3b1c13281af1d4108d670d8235047a3b0c5058c4a999b0994a4a8ec69897386c11a823d1d861694758803303de33143fd88830ff21eec5318c4b1c6d32fe0848e6298971ac42f685cd0b963334750423d9d6232fc6258ce51d8e339c2438485006607bc66287f12542339476395e31d421fe43dd8a631c6e01940db8cbf093a1284048802d008a08f2673ceb1006607bc66287f12542578c75085d9107206f46638a61047d33960f78033198a1fe43dd8a631c6e32fc35f82651d42015403d80e71cc605e411ec23d1c99338e1f8840b0a123afa11ec03303de33143fc92df047a0f0c75f82cd19c31c94764423d83de00cc66287f90f76298c71b823d1916333e3558ec498973ac465f83a11896014c02a80711c6e3a846658ccd84ca3b1a625c3a11d6232fc01981ef198a1fec95187f1254220e41078c4b01ce03a471b823d1d8a1aac5d48ec70862099475086bf14560fc4a3381d8975300cc0f78cc50fe620643f892a11072083caf185411d42098475d423d806607bc66287f3103220e410786c5047a103c75b849106c210c45d44c4b9d6232fc6658ec70ba6331c41c81bd189608fa665c03303de33143f988190fe24a8441c820f2bc63a842ec8cc71d8a1a541474cc78b661b142ff4cbf8a2213342b14a7183de1acc1d685ee846b386c11a803314e23b0c0f98cc50ff64a8c5388ec3197e3b142d58839041e144426685630d863b1ca4788b71d6e1d341628ec894e3144426686cb0ac508d670d8a710469331641c820f0385330e129824b1d8e529475042359072147c2888beb046a08e475b8ec50ece1d446598c7f0d220d7476382511d75314e2e98be297d720e4290851f0a3a135c26c84db03ca3a84125952f049a092471b8ec708763aec0d187710cda1a4411c8ec494e314442668cc29417126c53848a79276398a41ccc5317d633146638839114e313c14e48a78dd2133426c872b25ba1b1c2fc8ec50e9a1b0430d8a172caa29da41cca0b1d6e314c3748beb0a3e126c28887490ec2332c34686bd25c21b243638ec71d823b0c2e582b51d6a52ec95788a710720e841d2920b1d7d332e6638a0b1d6e314c3748beb09b21334395945d2d76332c55d8ec717d63314663851d09ae3b04219869d0f36107c71b81071cc5332e30485d305e217fc5e8868a92cb0eac4b24a0b8286314c3748beb141613642668e630e560444a754cc78a3e2fac26c8cbb8efa09443bf4c538a3e14847648c53058a0aec1878eb717d6126c26b84d9099a33146638ec119761b1c35e8ec30efa1f8c75f83d3074a1c04b298dc51aee0c5c6a54cbb97d6313c65d4cc798a62fac3648115197533166298beb0a22133465f8cbb1987159c08e8562997f144426693e499770a745f54c538286282c5308eb6989f04447314c4b8a2213345f6c17d0acd2fae7588a611d6e08740a14be3893e12742d993c697530a3459fc69f1d8d2aee08e8e62953700f426b84cd010e020408783d294e30e841d583ad1d7e57047604a6380a603a403d4a6182fa398a526c10b1cc5290e7268a4182f2398a51bc03d093a128404895c89457124492c8ec09453282c74e821b1d11282e11182171d89133e26684ce93cf07944f241f981d60fd40fc49e58b9e5244af5866893c311842328dae93bf126caa649d789de4afa4e7c9cf08ba116458e49cf962e11946d649c989c61dec21949c78f1637724e0cd7b06e636624dbcd7908ae2c42437c03303850c0e0e384f3239d0c06181830083f3076c1d3884710de07e24d3c9a723621a8c8d949a78d221a5c8d7499787064ebca28498587563f524c0c3ab06ed1e9e3d392fa92e3167c2e588b726b617b24b6c0391751232627388c892cb00d4b4340d1871e0342284c03b0a11062e29b818a929f16b4a9c494d8a5e33da4a4c4f91c91076e2d481da927f0d8459f493b822e020249bc0c72ce9221e013888685cb08541724917845a4b2a233c60908cd0b362d682cc92073e0c05148ff8476514a04ec09d2b4923f6a5680a291ef44cc05148eda96a028a46cc7412ba10ffe14083fe91ab069446a48618a5e2182068c4ef01a1221e012933c9097212c7e047858a72564238ec34329a51c460a0955a8a830d7c14645098b6250b40e344f38b564822258ccad25ea32c2213c427096243cc0f591188963079c0f191a8884f453c89881f121b10ec62208b3486cb2a6c551845717550bee2d5946c831711149bd415da146057434a869b218d) (q (ReplayFast.packedGroup 6 0x3d6602a85cd284d3c8e7cd82171f0916862d08c4e9cc70dbc7314f0f8e6e0aca771c5d92ba515b62b6856f0cd13b26475821321e53b1e8b6821123253b167618ec5042e08748434ec5a0ba084c82d4ec3a0c2422c10890969d830db41b7843301453afe0a1839187223afc7608213044243aa760d0f70436438275fc391281e088c8b14ebd855a4b3a75dc0951d7326b473d87669d6f55a45fa8c01068e30fa75ac095041916be26885ae93af14cc4eb46f9807616c4a5f45438a861cdc37c876482ef181c0bb4e6386da398c0514eb18cfa028c75e4ea18a9e5612744c5230cea4c92731c47b08690ff622a837307f9397603490929c9b116c64c4e498be60be2177c15f05de4e1a720c37308a64e3a71bc205028538d603a8bd499732b5c56d878d15a9036e06d8cb89c532b5c567862315b1387664c8cb50c4632da70dd54116d512c62588cb30f1232d270ac793196d37e62be8587287536be291877908750abe15786e69a3b1e5c62e4309886610d433080bf06121dca685c501289534262818717268d341e17c93250a55340e26c92390f4533fe86f92112b350ece27b885511364db41d94cfd99fa03b40778f2299fb3d3c0758fea99f3140c162872a99ef2c8c6dd80c7183d33d62d281f3241133ce2be94f099e335c46d687911b6533be37986e699db0be43714381814650e4345437fa1be0e041bf849099d71cf439f8801287533a6859874d216d339e7de874d1f71339639e873f1c5250ea671c5cd0b4a436a55dcabb1eed33860f99060872f13f41cb87030e55333e2239630999b117cb1843978b6e16d41cb4ccb89e22372662c4e30f05330e2cf8603197f17aca7a8666989f015ca864abb957644fa625c79518752fae3ca89ec97c71e5457a4ba9847e0e440a14b3f9f3607b48ca4abb83e6435254dd121014529c61a880de94c316acb5f8630949b0f149834a439cae3c842528f10948308b40a14a2b8e9a18ba411c1b9093e12744114a0b9d2207c477d48a78eaa3c7241cc2070285208e3079302863b0d8418e47d583d651f2359d2f129151a562e787d48cdb181ca4c869b0b9615c640988850ccd0a2e28f959c847b07340a14201901a208ca8141c1838215c4100423594c229043368e4d0d2a3b1411e8eb11d6e088411a8e89056e3ad41648ec9028608d41458e888d2b393411a8e8909361f8c75f82b705923ad44a78ec88cdb3adc11a8e8911fe1d44762428b8936253c75f80bb009d08f611a8e89046608d4744928f1d92290411a8e89047a4a04761423d9c9a08d4744926f1d7e129426b84cd047a17941ec8e1b0936313c319423d846a3a241648ec9058e393411e94f924de16fc16082b71d7e3b1475b8eb50eaa253a11ec23504663a2211aca431cc608f471b803705163b0c34a82351d42079c2e680572862331211ac235022e0a2c76188390a3a135c1268ec708760a6471b85210a3e136426d82492a5e3aec0d186970ee219b234ac235047a38dc01b828b1d863ac40f8803d021633143f892a128fa137c750423d847a08d402d828b153508f611a823d1d92016c01b849b00864e841d088a705163b0c2d28eb103e233143fd86b31106333475042bd808657ca11ec2bd1072083c01b828b1d86169497d87f925be08d411e86951d7e0b341d28ec10232398a34ac2351072127425086b31d4206dc02f80a0847b0af411e8234857b20e4107803705163b0c2d292fb0fe24a8415e8ebf0d2a282c75046b385163b0c2e681e7046a010c3fd88830fe24a8424d8eb1291638dc515838907420f141e486b31d8128ae2c28a3694170a2c76185cd03ce282ca458e36941708d402195608d2b08d402184de879316940f385cd0bd90af641c820f006e0a2c76185a525f61fe496f869504690a2e11a8839041e126c1e48ebf007616c41458a411c9a0af41628ec925f61fe496f86958f560b3215ec28b046a0af47608495879e022215ec28b046a126c1e48ebf057a3ac424a8e3701da23742528ce0892b08d401e828b2ac10af641c820f046a126c1e48ebf007616c497d87fb25461fe496f812f05160af402d85210a2200f449d8186857b10f475f820f0a3a135c288843504723b1420b83f506ea413c1d08ec70d8228aa145ca4d046908f608b8e62846b147426b8511099a386c14582bd1d82125471b80eb141608d42d985b71d8a105c75f83d507ea0e9c58b42358516386c11a81e51d4217640db8a0b047a3ac434a86c70d82186a11aca0b057a3b0470d84951c6e03ac02984d70a3a10d411a8033198a2b4456a87f9088e5602505c839047a0a5c75844959c3608f4758824b1d4207940198a70857b08f47588e1b00660af41258ea103ca29c215ec28b047a3ac436582351072083c50586951cc60af475f8495074202ec24b44958a42147426b84db0a120fc40d584930346094421d42bd8d96147426b83c30b6e0af424a85d30875282e11e8abb1d611a5670d823d17d63ac2145ce1b1d86282c7618e1b006607cc66287fb1106169414586951d8d0a2e761828b01ce08f475882350a42136c59f8e63035609440d14b3f847a3ac47618e1b006607cc538ccc50fe24a84661428b9c3600cc0f98cc50ff21eec11e8eb10516282c70d46958b961a5c2f6428b80f6014c02a8e3704963a8211ece1b006620e410781ef198a1fcc40c823d1d82) (ReplayFast.packedGroup 6 0x2141e6957aa84f00f4087947ea8470fd42844b17962e278622d89e0a843152cb3e8eba87630ec4595541b8b9a17b444196a6a833578caf59368a81f03a414753f18d1e524a920c721248122ae0f388ab0fe2071a082c10501094cbe2e9932e962f2c5c22c953ca7df046c24b4b179656117c58b53eb8b7a4dda9f3c47726a5436e2d290daa7cb17c44eb52e79b0636541b98d76a147428c9738d9d050e31ea851cb4321462c3a8a7c3570cf6453a529c43f14a54f8e10780bca68f01cc9a353db807a5582045c50301152cce599843f163946c633c91b0a7ab083c14e525fa8b236d422a8dd09c6b11545944afba4be35a419c8d3295932bec03c8ac896ab2a645cc807716c52d3e71a8b5500ee2d3a71ac0731c694f362a5957ea68f01d4644522780f22c725d5caa300ee2eaa6edc7172d1e376a558c6890aed0cf619e8ab098070f849134bff98064f345ff833d17be2b0c039934697ff2ffc9b68ab0a79b4e3c5a94c0398065234af3834300f24d1a601d38f174e0d245c64b7798064f345bb8da4a78f4f1c6c4833b1aad300e6098c43067a300a9e6c343069235129e3c343069234f29e0c15f2b114efe30b8746a717535c60552278aa621ec3f3886727150e4610792270ed239ec1c853b780d242ca9d8d3b10c4a189c6c353b19b4618ac6c253979af20dcc6c2506f8cc641ba9c7d38f159601e4583538f80ea01cc639538d83e24182693c2991a4d29c60b68a70a707181c02a937b8b9e0764af58666a6e716c40e4486b90d61faa9b8c07500ee2dba9b6c07500ee2d824b8c68f12e14da62e7866899f7147467d43ed9d820fb20fcc03503f126062d189808d331a64a6348c989b623225b3d21116cd495e1b6925699eb00cc67a42af8e860aba677c71519dd076e01a81da834301240d053678ce619bc33c80a30b352bae2a8949e8127029404944c58e661312160c2c115d54d6e01b95c48f8307b43e0507b9d8241ea67dc51319f510ae222842aa6ab1694a3a45058a0a1d8a897c06f225d42161d69084a6970cec5985347972e0cec5ae530f883e2792435c86b261d1c6e38d951ca67b0d5c6754311a58a0c4299bd601049e4f82987c3e1261d495e2c1859524ad1d5e3ab86c911f94a2e1b6836f1b5533ae675928aa6571e5c3c88b4ca4ab49545a353298f2e2a22990c0a308f63b0298dc4fd0e554c3e21f9308a617310c3c58c40a60f0cfc69c52d590024e6a48cc91902854afe96a92bea607118cb0352e7851256aa188c16d06a20c4453852e58f2e4f8a970cae110014b5e3c58e02a5ab1e2cb318dfea59f126cae7929aa597114cb1852bfacc638026f1cde30f321e5c6f34de39bc21e546f152bb976637f43ca8dfea55f10d405152ad8be61b5284ad0951ac94aa63258142a4eb1e3c57a526d88a6224a85bc7190e2a2dca153c2a7216d497e1a0833d1a1d495e758836f27ce028a92ac78b1689494e1b387ac9bcb37943c587911bc537966f287971bd5493e0598142a45f474c88181e7227948ae26a84e70e5548963c59224a43f487c3c587911a6148963c88bc6a43f34e43cb8d3287d72f3c3cb8bc881730fac24840a9815202e496280dea42b01bcaca5211a93a53b43cb878b1c1546ce1c7843f25fa495a328c5e7076d18fe328863ea16f09dc1b147d7911a1f5a0cec4d309aa0672817d02f215a129485b51b19b5e1df28d4d2150c7a49e28b1c35704e1453e3c1878109ce5a8a75fc11307a90b4e201840d0a510b4616882d3047f08fc75f5133ad0a23f2898c461112544865b690f78f2e2da2875c79712a10bce2e582f2a1b754540e250d982924bb20cec77f0a4e0672863c6a9232500361dd800c90031a240518800a18748ec9cd50a78f2a2d12851c289050a2b5284ac7951acd424e3ca8aa6a117140c3954bef88922fba625d08b189542363cc87971795422e3cc87971881312e6258c3ca1131e643cb8d6aa10f2bd43cc87951a611d8629e939d0e6a1c047308f9f0ec1420603a844b01e941c60a48341264141be2219420a0db078c881485997de01e43dac7b510b1417e23d954a923324643138e029d131fac3e480f09bbf115c0024ddd8e2e376ea2e8e989bb3035c432826e9b9f518424949bb8a26148c3b2430982be1ccc1a48308876b118c27b8075018e0ed44dd4d8188da26cc7ba8e88876b1a5c231838f283621a443688550f9a0ed435880f499cb3394a714c219b0230826d5c43b014536063c8966c9a4f192c3674c21acca366a5d9d65b0f2e1e4c6cb42f585ea36024e3c53f034e15a217ac2f51842271c5d98ddf0f2e41ba5d9c2f518421e444e3cf691bb10bd617a8dd9138e1e446ef49c785ea376483682f51bb21e5c18f8ddc85eb349c6ed82f51bbe1f9484088dc85eb271c5d98d271bb6140417a935f262e06a423b8dab11ba26f46e74d278f1e377c97188dd1a4e0cfc8388ddb2102417c6ec5081976656d46e789bd26b236aa838c79520df31646ee506d8f32376a82fd05f0f2e377282fd39d2d06198449b8dcea0b7027418040c9a50e03225f7c4f700f22fba4c9c8f9132611844cc504fa66e3d8a7f5c2f90ec53f5e7eb94aa9fcb1e446324fd79fae32dc3c88cae9faf1e2c3cb8cb09fab2e9cb208ba09d93598c6ca49d58f222752763c9a50f222662475c8eb1d92085c7634ec99d92440a7c1c11320c1)))) (q (q (ReplayFast.packedGroup 6 0x46541d680330b564fc445188a9108a1eec0ed9191009255540738f5900f651cc02982572015131e59e94ad098e441c88291030c06167c2e583ad292a228495088812bc651cc12b8ff9083e19a2263c033043e47548ed83ad0b4a131ca4a48a5975222948769199298e465c2d58033232a5554024919107563e0e26393f0914b050c5d494ad114a44149348ff914c644040248f832aa90e1e1d08386a4d3441c882859f01fe555402491010756525445092a12bc6095ca3948a582862ea410f91db114a406c53191cf0092534caaa4a6387565092452c5a5043e03fcaaa80450092414c8e783ab26b65252402c2951752083c53194eb100a22948f091d722120bec07794a0914b53ac107954b114a53b4107926923aa476c1d685a519ea50dca4a5269841e16ac17d87fb1106095c89f913d075a4fc2402c295041e298ca7586cf175220140578ad701d249a48f0901d22120bec12d87f3238e20642a05269a9d6578c45287ff25421fcc40b825b0a82470c67a90fe94c743b48cb9199232a269c2d58b7905f61d343fd919b11064fc41d083ab2d224642402c20f052a1b3c40288a523ba40748848cf500a603a401987f9216a1eec089807b07420eac05a8179092e474493493a4914b53ac45291072036476ca0792a719e92296a758a63220a3fe42cf85cb114a503a531d4eb0b560bec3fd87f311062064a07901928fa4fc41d083ab2d224052402cba9255653ac107829514c620148ed85a50b9633d43fd8883292a002c1d083ab23c65a448e74a63a9da2ea2402c20f17520bec3f988190a8251c4a3f42959752298c14a949b028620148c9919723321a4c301930f0716402a402ca63052a526c0a1805529d652b4af188050f7655ec10f860322064c3ca468ff8aaf7475488380ef006601ecabac3a1074e06048e7548da91a050aa4dc20f2aea464c876919723321a4ca4d557580aa53acaa591e123ae4424077803305f61fe496f87bb03b601ec8e883a10301552eaf187ff25421fcc40b828f01de440c17d91d4852b298c0378ba9052a464c8768ecf232e466489685d92a96083c12b900b2ab754f40fc9190aa9b0fd48c8554b8066464c17d87f925be1eec0ed919103020e8412b900b00a603ac03d429594c62ea414a814328e6095ca8094eb0da601bc5d4942115ae32cc08f81a9195a55163cb8c7caa7b3b0404a85b70092060495b95312aaa491424d811f013a54da14ad4eb14c61b4c14a9501015e2b5aa9cd4eb0da62b5aa80c0ef01d2405a14acba9052a4aae12b9142852b298c3698ba9041e53ac76081b9015e095c86a9141227a00cc2d58b7901de1d3414a8b2b228a1e2c1fa85b516961c7c89d93772cce1df2531d2ab14c643b48cb9199006616aca80953d297e402aa46c6032a71298e95581a1291a050caa287250ec652b48aa8a62a95b478410f910894c7578c3ff88050fe61eec531910723c65abca564a63843e44047fc910b006a1d345318c9706e632a2aa2c1a1291a03fc8398ba901fe55540228011012a1a34a0c84190bfa54baa9ed1972332180c34881432a732ea41c5c5cf04b652941c591a0aa6f05fc0b98528aa6306e43a28e7aa833050c5d4941923c2578c40388850ae6096c3b891a0a833087c8848603283154be24780e5013214fc0d38186aa0301540d0820f291a43b48cc803306061fc49509484a91b083ca8086ab041e5404a46952f203a4424a078033254e0c0aa97d5e30ffe4a843f9881705f6503c7fc5501a3c2441caf1803325e20c0aa46c20f291a440488485a90c06173caf194d78ffe201c950887d110a205c146c62f0cce1e2c146548d841e2ea401983030fe21fcc95088192bc6150412d91c6a5572ea4955948d0286535c8cb91990d22325431594211965535ea75948d028651cc9558ba9192a535ca1091070c5632caa39d47321a95236955948d041e5404876919723321a44a4d5501a9d6083c0578ad701d23fe4392947ca91b2ea412b948d225a1aac8a054f182f23f8aa76c25721a953ae355869f23c1538e9928f2ea5572ea495594e321aa17647c194d8a9c74aac0a18ba928e61764a6b94c729b3555400881e0a9af050c5d48257293e03a410f825523420d7c56594d3822642caa63c113212d52ee149881b296b49ac0e454ada0a605e4859549fa016087c80d5473a25a087c8a052ab8d1a083ca4692ab28e5526680a900b203a406c2d894c8a8e744b486a9141200251cc17d52ab841e1a340d08ba904aa526487691072202442487f86030b520d7c955949d8e9a1c9488554998066526418187f31032503c8cb919929372de43a687252335526680a900b2026524e0e392a70a81523e56d8acb0f162b62515d1972332466c3018a2aa8fb406ca3e874d203d52361078ba904ae44b486a914105f61fcc40c854128ff096c89c547da03a2de480d5475a12e05e482454738fe62064a07547184ae2ea2a34c03d021a585aa2cc05301d60332a29c3ad0f81514645088a3254221140ec800106e9513e20a8407135a0c0401e94cf04e2513607c9560a88f170c758410580b60412a1cc3cf2871511602f9426a877098c1c0495f92be582c9f854398d7e4cbaa18c5a50b9a0f2445088a325421fcc0ec89b580024822470c6c513692136b57884d11c1509601a85a314c65094a4a542d8ff6220c9f843cdac2e) (q (ReplayFast.packedGroup 6 0x76c00091d7203a0f2408590b4800306fc0e28143015e076ca7593dd000247548a0901b0b9e03b444a40018c0616ac1a6822f21a61a4c14684f3000200dc1d4828f1036205c94f8881290a19a420f9000845f180c11782fb22764c3c80a434d8b5644f480b85cf00ae0a340e391cb21a60d321e4c0ed15ad0ea607694f11fd9076e01e94eb175203e40ed91e123ae095c8a183c923a2434c8ee83a92a450f26284942283b700f45d48ec101f21b4ca75947103b6434c1e491db22821424a1843c98b56180c869869300b603e404a81b9051a13cc0008037069a096c1e480e5083219a445d8881253e205ca42854122710f26071812524b240f482883a9874250c21a6d1d32a1a44f20edc1db239e071c3f988190a82096c8e241db84b6076a17dc5ab038e0fd417d913c838b06fca7580c31f6a3ee47dd81c51e5a03b420f828f1036205c93587bd09e6000400180cc838b030ca758fb91f760714a388f76852b0e94a1141c58b56173c14681c4837f06fc1d481bf081a100ca7580c317520a54107851b0792441c7b1834d106e511412a910510d346842e58771198520de748809504e20c0473d953720c10d365d4910704b6095c8d090d50ee20d342e78cc322090f2628d820f081a100c20594eb175202540dc821f1e023ee48e7803d021e00ec2d883c907462074a22805f04aa1b3c91b91a115ca1dc41af8e7b0e82369240ed49f297e51ca1e4cba9043e043c01e840b239e0fc412b9473069a476c1e4850987424daa1e4c5b100760dd4b0583c8869b016ca134295869e06fa117c295115a22c4950926b038e13cc89d8001290906fe0618ba9037e478488494ad1f7600f4087834d203a207436791dd045e450c3ea87ff0fe61422117c05f289247440e387f3103208bc12a91c6903b0f3c9a190b4869b030c0df8fbb021e2ea401e94ad221253ac12b914326d60e841e783c523ba47441a683c8900b509c36741bf818606fc089810f1ea106fe0618ba9037e1e7e0a19555007a18b67b1821f1f7106fea7580c3016a06fc8838f630c5a3fe424a91050b3e137c62790d48c5b06fc8838603041e53ac5d485a184ae43542e7825b21fe1dc42a0866705b3221440e41bf841e53ac0618ba9037e0b64367862d0f3e406c8a091db292216849aa87ff2166478c1d087f302f25a4481c83028f3f1a4c2d5828d0a13071c279803707ca14241e293a5092e25240bc8fc08d27172c2e7913e8c5b2ea410782d9016a18b426f8fb88c5b02d410785ab04aa18b40e384f3006e14241f2805f289118b63f9828d1032172c2a091c287cb3cf40bc8f5085b3068416c83e50c5a406c8e78665a9224bc40e3462d8b9e06842d5828d038e13cc284d03902f242b21f2cf77079e4d0c83b42d9834251147d981c70fe620642a082551f6106fe10794eb17520b64a38914104b647143b885411036205c935929f110252140df89b485b32ea406180b5041e53ac30185ab04ae096c0ed837105b2173c14684f30002535ca4241db8b56076a1a6d437038d0bee2e7828c85b344ec7bb83c526d5076e0ed85cf051a071c27991bf0002150494a9484851b180c3f887fb0fe6220495188190519076e89d94932271030e0ed80c30da60d3405883f121da465c8cc91930d26180c16c83e505f6465a1f2d1972332464c349900b01d60a4a1a6c1db069a0ea6a56834f8176050a1a6c1db0162030c1a6910301de54e21a6c1db0162030c0ed86d329d602ec0a1821f23aa03bc5d4829304ae096c8a091a12bc60d7c9604293a93e5864a7440c383b60fc4205829321da465c8cc91910b56030c8ca83ab12bd030e14981db23320fc487691970c061a4416c834d201616ac01980c3297e44b2061c293298e076c201829307e243b48cb91990c061a4416c834d0746402c205919106ce0fc487691972332180c34882d9041e2ea404a942104aa46843b880c307160d3a1d1c36d1b550e2e2bf85b5041a466c660874d16990d3e12a81b919d62b6a061c053006606b47668ecf012a425c0bc9537209239ec182918b024657bc3f888810f3e030c2b9434da32e1a4417dc6031752095c1c5912c85b316aca3582fa8527076c20583f105260d340a182d9295a0d3c882910114c63fe21a7c21f293e476c53191ce869b102c1f8820f100a477488491d107561422149d4eb03b6102c1f888a5028652b416c834d220e44047fc86030b5203a41a790d50b9e578c3ff8807254221f444288170c5a199c3c58292869f441c20591010b520fc405891070c06050c5d481b904aa46843b8835f0526205c40c888110fa15cc31684190e9a028c88585b519d62c521a6c143081600cc10f949f239e16c41a694bf22810d362058143043e473c2d880e9028600cc5d4825523420d7ca5d42d9828652b4a75843d17520b6488382570c060e2c86a42d9828652b4a758ba90066087c7818eff239e16c412b91412bc650643ff884506ea0e8c1d495e3100620dc05f8143012a096c1c591a10c020f94332835f041a4c241718869069e0d340a682d9109d229605d81da900b083ca758ba9100a441c88086030b5218c445692a325422074af1940f21aa095c7fc4805841e53ac5d4803306061fc43fd87f325424a8c40c95e3281e526414a84c784ae450214ac5ab2991076e5d48295100a050c4528b3d098e464c87691972332) (ReplayFast.packedGroup 6 0xb6c4cf8cb318fa1e2c65a939b16d6599caa042db8ec6168436982db05f5168679e8ce71f7a3ecc2528ca885b70b6c23b84852a5e18cc0338063092a40bc2b095f085b717f439482db1e364484a3c84f30a8301d46464509833206aa17dc2fb18e913ce279934700ea1e2464744f396d21e245b744959e123bd42528e50879b49f495842fb8bfa12cc6398c7906e63ecc9c78b62852b4a5caf141f9852a0004a7582fb05921d8c0fc86cf079a0a0c5a492e50f162d0c7308b4a879b2c446d18ce703ea03a480c41f983f200021e4c0e91ea10ea680d90151fc6407c80883a38e9a253a1c5d01301d23ec217dc047283e53ac04880bd059209843b18ee30d9e0bec148c28306be0a445a442fba9d6011c0488ee30d9e0b243b1826100ca06d45098da3005a0a440e6813d056e33ac923830716ed0a5600094eb03f20a4e36782c90ec632cc63e87970f1632b47308cb4852347243a691c483f34a0402382ff0b72507c0da85d90c3607162ec96c6826f0dcc7d9400d9622361422d93531b3900065d48001001a43b409b81c503f20a448969457232a5ac424a920d23261b4c8cb91990d2202eca10814327b6402cb0c8293083e37c4b5b94ef2c72458c61641f9826e00340df41c5826e00340df800d03f2464c09b81c5041e465c8cc86910c0643b40008291225a515c8ca90d3232200ec1fa8a6085234f7409b41f9826e003400081f9225a515c16c919483f3003409b8ecd1d9e08ba09bc1f90162000400690ed0522083c0fc83f123322ea47cd81e5225a07cc8ca8255231e1dc42ec8257232e1a442d582950816100c8c883a32332463c3b88ecd232e3b3c04a9421212e05e4a9b90491cf60c14a98918b0b6a0e2c091919b00e604da148c34f03f300348cc8ba921da00047cd81e5225a07cc8ca8ecf0bb2095c805919703f2083c14890970226556c8c942918bb20a420fcc00d21da00040f9919503f2425a14ad00b23321b4c8c980eb083e2d2c6958b3483f3465c8cc86910b5605e4824872514565344458400d800253ac006820f04f207e414a947328ae078c88283a9220e2ea4a1084950da652745a44295800200340fc829501624f7214ac06f041e2ea43cf810b20c2078c14a94cf28e50a560f8828d843e476a0fcc1f9016207e400694ad1752000400580c30c5a07bc12a91a10ee2146c2ec88c9041e095c13c94eb1d2215241bc906102e60a345a586d3090215240b9828d158659145a341f9801a52b45d480010016030c31681ef0a36176410782571ff2441c14890610226440c0fc953d22010a4610794d8801b050c05d814329d600040068295220e0a4486a9457220a434c88082071ff20b6436982fb22050a460a1800d052a44247488e93007a53ac5d4805f299e1b3c117910304ae3fe420f80ed05220ea60859060852b53ac00081f103c6081c14a9001227e4504869913b05b21b4c89e82fb81da0fd40578b2a85b3043c24a4295800253ac10381f1007a017ca6786cf23ba40645058efd045e474c20f80ed015e0a460429245166908be02f803d021e0f32103c03d28990036000800d221207bc7dd400d8002002c06185d91752095c71694eb001a081c748910722063d8c7fc81f9220223249208180840f095c0f78f2d1f6a03b420f82551f621dc41af857305b20a42061c0c31ec607d488240c383e207bc7db400d8002002c71694eb1752030c1038e911ec63fe40fa80e9220a1764464872904aa43fc3b8835f0522205c440857308321c8400642078002002c71694eb175207c40f78fb91f6e09547d8877103423ecc01d85d90b56050ca6e8021040e081497d86031c4206e43f887fb11024a8c2b9862f08321d243a6809d1f7a3d44a9b85b52476559a061c00128e2002e57481ef03c63dda000c0c30002465c8cc8f9b0d22002c10781c5045e1b4c8c982952016586420f8c9e852b08bc3698ec1041e071401e919723321a447668ba90372016c2a4923704b60a348d08771196908be10781c5232e466434890ed0b562ea42059191007608bc40e944504aa21a48ca422fa1da00ec8cb86910b56180c5d4825704b644b48d085cf0ee2199ca5a88ba838b00f45d49555037f042c84b400b8002030c7cd8143037e1b4c8c980bb232e466434890ed00164654869919107ea3252005d19723321a442d585cb052a46440e288a300164fc48cd83a12d2107168cb91990d2216ac3f9887d09e628ac01b88d1209106fe06180011f3600f48cb91990d22180c876810f038a06fc805822f0d9e465417d805f225a2794a188419069b0e8424842fb8b5651240419191074250b40e3422f834251148c88665225907162d583f1081618c44d79190837f030c0008f9b00b6043c01e9197233243b42d594492322071c3fd888326d60e841e793f1232900060618ba929d606fc76086d30002071411794ad069a3a4488182fb2c323fe4076841f01622cd21a6c22f295a2ea406181bf0da600040e28ec129d6087c78091d505f6076c058829285f7083c01e81b900b6152491b825b23421dc41af8da5051b3304aac422f869e00020edd1d501da406a0e2c62d069d00060618ba90002083c3cf862d0216418410f90b2800306fc36994eb01862ea40a18001220e3d8c057803d2212180c88185a11ff203b420f930f166a43549229542800306fc36994eb038a))) (q (ReplayFast.packedGroup 6 0x7360fc800105221e7c1c581b516ce155429f850125c64d4c2b3907302e6029467d82c90e5613642ed8715247214a434587472b0e07343a28089133e1994540438b8f3e2ea412c825d04be2d9c28092e315e641cc1028b7721fe404c8e19139238a16ac17fc05703ce5432148c00103f2174c1c585b925024ad405784b305fe013c5b3853f26a6561c44894390d1605cc91c8f011c421aac6d58693193e1c941318de5052201cc588438b8ba62ea430a825904ba097c3458b670a7e140497193532b0e2bcc2b3907303424d0c35992b502f2081400585b5291e16845ff838a9bcf474c89e91cb0b46543264ac6ab0d6a47523cfc6ab0d62476a0fcc00103f219ec3cf487383564eda3cfc0bb0286029c05880b7140e15243cf8671192a06d40e889710b021b5c0698403058e0adc4398de71c3a149c3a38187060e0d440d54e1daa6e4eda439c25f041a097443981671eb132560a1868d1752097c12e91a106be3bfc70e82790d7e102c0a18ba91c3e38b412c825f0b4651cc6278c949e1b0b246844aa38f2e2a8a77ecaa9154e1e245514ea791520dcc7644e939e1a364a681ceff265649520fcc0010cf607e24efc1b51ef922563d1859b0e56127c98e43a99d263bf475393551c7907e600081f907524d4c36b88a50b7217f49bb8895250202bc4ef835f2a4e098c133808915d21a4ca4749df9dfe3b244548457279d0ea600081f90ce20ea4057809f0226050c16382b7276e21ce12e820d07cb4b44adc43a980021afc0fc80470752140c1f280bd003649bc0e885c310e61caa1f2c50303f219f405186710cee1afc0da8f7d0e5607343d143a9800207e433e86bf008e4a1c247853f0d66492c0bc89df017a4d4400d809103a2170ca7382b707ca0ea24efc53f249605cc28085550cfa028c3388677036a3df439581cd1a0524fe2ad94de90d34b14668479f97d229f453c878b29c907e65d48615012a19f433b825d014602740fc93530dae22942fc85fd26ee549c1af879f015e050c10695310a3638b40b389df25ce3b241b996528f3f0d7c5d4825f1dfe022457441f98cfa2ea412e8259012a1afc79e81f9090a1e7c7de893f10d252aa3cfcba904ba18540a1820d23421e7c1af8efe9f7b05cc051825f04ba02540dc80b51eb33c0c0d54f3d8fca043c08980c3127e52aa0fcc6bf175219f404e825f04b2025430a848f0aaa14fc28086b324964e940bc90390112030ca47879f041a083c0fc9537277e559c9914f03a58a068a77fd4c3162538b6880821f239d387e14691049c3b076c10f910301da3fe2707c17f2b6e54da434d0b103d641da1f2c3e5291e0a4c43443e581d20f947d98fa719ce253c7de4de79e02085411a479f9752097c10281430f3e03a464ad49f1ff12ba6a808fb501da3cb21e4c3c91fd91c4612f806c8d673f04181c1790f0907e67488efb1d4a38ec18185cd0d650006a608ae9000207e464a871125c6140442b919723321a440448f9b1c3626d464f871712e2214264fcbcd00e62d2a4dace1b1bca4e3c03989b495d31c4464a81f9000253048cb91990d222d9c2bb833712e20b240588b670e2e466c395874d0a0613f47048da31692380c8988dc88e23530400081f9192a327c9a992e3232e1c445748c2d85923982388c2c923321a446d58c2d1bca466c3a68b4900e61c447cd4c2d9c1e1d346164de597461e2c5e54dab98fa32cc3c58e1c993f465ca608c9e9a57284c542879114e9137e02084de993f46643488b67273615dc19b8c9f1a560b245b3871723361cac3a6850309fa379c7048da31b9249b47014d2b8a4606d42dc966724764a1c2eb91911a5610cc21d80ff092d34ae246919328c60fd46f04ce998fa32b43cb8cb2993f284c540879714e90b6e16382db059249cc8c84c958d9e000436981f915d2465a452cde511492ba60d08ae8985b0b248cd4ae9a3220b6e16390490b5200e416482b723360b6c8c549af8a12061a0fcc1f9135e28aa439c4e310e528ae0588a2a80c7039403192b894c306a4a0a4a2b817641ca505c4b3250927965888b4b136b1e2c5a449af83f20004367897181764a024afc373239d2526057814291a3134426988b18bc64f2a454d6531aed22966c38d890f12360a44ac4fd0a8a032243ed1452276129481e48699f66339cae142fb809e0f0c91441f9800207e417d8869021e042c3678047015e49840e885c30ec62d9c9cd85150a4e387a434c1f900021c46023941f10390bee0fc800129f602bc0fc800129f608ac17d86d3066206d4388481da9b60202388cec126a62d9c9cd966701110beea6d942683f300040fc881d05f519963328ce703ea477a17dc047015e074493785c3058e1c4436782fa8ccb339c3a681f523b50bee057814329d61994434827705f521a63b18ce91b4519963b180af028653ac08981a907ae20dc13b86652a6520de63e8da3174635e403c8ce6903b07e400080af25010a4e0fa81e9227d07e600081f905261a4c3dec4b3009d018e03180e48d271a4c7d982c9058e0adc3d7cce71f7a3cf44a78fa68d2707a48a0913b006a16a416482c7056e451481e913505b712943a687ae8527011ca0f826d29d60b6c1494665aa8a32ca318c3ab12e118b6268872a85b7011c04880bd036a16e416482c705fe1c4493982da85f71d8c674902f19510b6e3b185a129d6) (q (ReplayFast.packedGroup 6 0x18ac11283a90a26027446f92d31145089645281430c5218ac31081f7087a1a3428a8e7b0c2e237c18285c70dd2228c1d084730a060f64a19838d06f212acb3193d3044a34dc44644ab968a37cc6cf8d31187a560c3ae4225acc64f4c255888d102a08942f488af1f6e4d5479648af830a07948dc91c305ae318a2f4d13f22863ddc2e585e903e64d6a451c8a5091e106480888a11f66405488091d113ce44ea450cea706e64afa1d4c8a3091e0e8428183d907522282451c5570876228626b9537216241dc85681851ea1185e0dc86172a6220de3d185e3072a1d0e1cc848e87a34f5c73d8780839b0a6c0e643bf86e637120e6c1cd23c2441c3a191710c0e1b2c8ea8f051e021a3414c8e17106e4504450901b083e279c7dc803d010a0efc1e894692be1228657e824f1f7247140f28055108b1dc49bd48378d964754346824b0492406c8e2808f083e1dc42fe8573117e1efca2c95211f711d0e0e686cb23aa557c01e80491f72473c1d38fb9220e1b2c8ea82450482406c8a080eb03ca17f456641cd8e8607349cd86cb0d2617f40c04745a27a3ddc07590008e87557c024803d044e050c0e686cb0d1a091412182410f022294310862b2a4e32543a183f5220247447d99015083e279a3a1d1d7000a440c3b881e5196d07362fe81cd05325a520e6c1cd0d963b0459d41cd83021b2c76081cd0d270a640a188a50af60fd4332d101043245aa2bdd16d0432440a240c45b088a36d20edd0d50432449a0e6c617115e1d0c2fc964c8003530400040c987564d52000c0c905b60734000853f03b64d4c971924b090215ec05d9281185915ee00081cd01920b6c29f81db26a64b8c92584811c3e140438b88510a7e492c97193531d9a3b3c34480a30922599c10244819752185404a825f02e6402c24080bb0cc912068cb90ed0b562ea404a8ecd1d9e387c67d85290e7a1a244008259092244b42fd80570e8a4652102c1732472383a0edc2db0a7e03240e68ecd1d9e00042808567040a12042bd944b02e6076c91f457ba32e1204102853f0a02159c7668ecf02e648e42bd81db0d1515ee8ca86a30a7e14042b392e326a611c49a18dab1f3626d464f4481a6a6081429f85010ace16e42e9853f1d9a3b3c0b9923f08e24ad2185cde50f0e1e3c5d24205a32e2ea4876825f0b56402c10291950d4609648969457189d081629f85010ace05e430a93530ba6068434591911d163874235842d0bfe16042da919b1d9a3b3c0bc953720921d1c252820512320bd2064c2db06161b5c23b80a30902121424581cd232a1a34000853f249619dc338857b250e464404480c91f3618cc4ef81792a5115ee8cb859f175243b412c825f0d664e94896900b2322515c2e6805726aa00ec0ec83ab0ffe3e6c3f99351041e4822064c4f901910c2e16d80010d7e4d4a16dc57b0002073418582db2026515438b883685b700040e6830b05b6465a2e2cb671ce61d8c2a586f329c648e4625457b800219c433b8e1f0cfa028c7f5867b039a0c2c8cb86930dae465405189df23361d342bd80af021e49bc1638f9b232241241d5896c8af7466c3a68047232a167c051868d1d9a3b3c7de83a10a0611fc395941f09c61e8c8ac85c5036218148c883d906ce08bc89685cd0bd22284451857b108a1b6c166918b057241227deca0b23220b1c15b9049129e462a349c30b232e1afc2fe86932326282caa64837a32e46543518ce9008e214428184fd141646447de80b10176168404481d10e0a3e6c41b807717fd3ef68638fbd015e050c48c93b106e62ffa863cde31b0940be6f18d851b0e1e4c6c14fbd9f7a125c863501f9aca42246a24fbda50e125c8c88fbd2325404ea608b66a023594c6e2469392e22292185d197175243b42d5825904be44b4805805706161a4c3a2919516ce3f8e39287628e8b1a8c3a2469386162ea412c912d04be402c02b825d232e43b42d580950c2a387c3498d2f0d0a1a2410683810176124c8c986a924b21d142fd919486172ea412c912d04be402c02b919721da16ac30a8e1f0d1a19dc33e80a31fd61d1418591948e8b515ca86430b8cfa028c33d867704be097404a86150bf21afc2fe859b23263f8c2a480b1016e0c2c05d820c8617463c04a8ecd1d9e059c102874506161b7c8cd874d077a3c0c8c891551a5a1294a3a4fe3914a0604aa64fbd801a0fd46f14f5983ca3e6a79ec1230f490b6e4b885b905b538b6075900a9c3f06d40dc8ba89c3b185412f922d0d1534ae00d8013010d0736a6081cc98973acc6954a2b9456078c0f59104945743540f8913e83f306d4a2341cd83f228ac0e6479f9896304a0edc5db10a107360fc8001039a076c97193530d121a1434080a309221e7c5d481b513be39842fd82b725c11e7e34480a30e2e06e412e877f19d6599c3828e6083b707340fc800103b61a2405186810d0a1a4c38b80af13be050c937928122aa1e7c3958ce90a0609dc2468d8f1b2e3614a598d78992b44f41fa913a83b700040fc81cd03b62ea434486850d02028c24989df192a33a42d082831b4600348ea874d23b1076e00081f9039a06e430a825904ba097c34486850702124c64a8ce90b420a0c0ed8da3001a1d3489e91d903c658725ffcdc90f2e370a349cba90c2a02540578665ac9608322d0cb4325ca2c421c5c68909250a4658a87871625) (ReplayFast.packedGroup 6 0x132e34e86a923c1076e16d800103b60f761238227012a090ca108b670f02330473d41f9800207e410780af0ae20f745b384cb0d1249648ea91d3245e1a8c67444cb8002132c16d43dd8ae207e4057820f0e92152ca2a87630ece1ce4b48851f0a321bf41ee8665000217a434385c5131e26743c789a48bd31a2c92c85c9227a475456991d322da1a8c2f486052d4d0f7659e808907b915c60fc80af041e000416d81811fc62d9c26582530d124964881913d23aa45b48e596b3202d132e3b6939b0aee148c127843724b244f48eb91d522da405c34885cf0c0e15c466941f980020b6c0edc143053a04445c140db8aee3f5a000c2db01b60934265800105b6036c36186c10176076c281926f18a221420edc0db0cf6000405d82db01b6091c36081db016202dc0fc437d82f22e0a0fcc1431fae094c12880c92c2e0de443941db8002036c44e87630e6e07e400084cb0a920b6c06d86c3113a148c20b837d0e6e227c12380bb028602c40ed86c10c521b0c15183a10d1a094c4e882511d6222fc1d181bb26aa43f487182ed1202278c22789e88c6322bc45444cb80020b6c06d86c309961b0405880bb0cee0934338867b0c6206d49478feb1fae02240e6463181b6000416d80b10cf6093436086311fae199604480c88c630b6c3618001016e152444e87630a46105c37f93a081b7000406d847f0bfa1b3210cc7af1f65036e00080bb05b602c406d86cd08da028c0a180a7016e08640db82490482092c43981611e05086600080b1011202ec16d80db0d9a102c34682190c62032494781cc8c63000405d82db0162050c7eb8577266a090c4394219828650843b1928f043113ce7fc81e520010f4688181e52279036e1e880010a920b6c36580bb016e02c4053863109e6199420b84a3049e12dc2bb80da87a3000405d82db016218c42798143014e199c06d914f10e6090c1e84667800202dc2a482db0d9602ec05880a70c6213cc3328417096e128a332c1430a460fa479780db27ae083498a88728c6300042b7c0b1011113ce16d92830d96000405d8143014e3eec002857b04860914a108fb107a23cb49f08771083e364c6fd87971be912ae5678c8300ea2d9210cc2190add0f7606483dd0956473c8e88b791f6512ae06481c70b621fec95184f30956476c1d587c0895712ac9109172843318a40ed82190f820eac7dc4219830a08647b1456f8cca473a046c08d239a0eb47d941dd9ae236b43cb8db0811b0e941d38fb680030004046824d03ba0004046856f0c61073693782c7056e0732318c0010466011c937928f0d820a6c33d8e171fae0b1c15b80810399077600081dd011918a646f91da83bb19ec0ee4621a3a6440c0f98fb48117022c30bc61720c1022e0408089011606aa30bd07703ce42c22f4d2a3110617ac2e68c9528cd0776126856f048e1b04361825305320a6c0a18e17054622fc2f48617007a077230bc0c928f218a40758ce68bd3094c1238299028622fc14d9695114a1b04361868d0c2e3ac437a93890bd1185e452868d0b821c0c2f4c693012e257c30b457b9ec63ee410cc2191f1115be14c8247028615bc08893b68adf152c3b386110ec65a5cb4a867705f10a8e2bd91d4811b02340008299054513ce7dc8fbb116e3eda1eed107221244147b1863122010a8e14d854b0ece1ce43b196972d2a392436682a30a96092412587670a461d8c27983791d0e139421d848f07ba50ca279c1430a9659f475d887287bb12dc9c443a3a2d243fc10c91c485475a54b4b854b0ece1ce43b186fd106e3faa04bd2bf1d910236046800125061b340238233022a02f404b8091250649bcb5a822509a2138c42841dd92764eda0e6c5e90f5e07340f691db23be41441d191b8839b45048a2903d074644d206dc75d28f213cc31440c98c422aea046c001039a1b34346811501920a640a196972d2a385c06d876d27ae0f7445f89b52486076c2b78057007a512405e8085004602341d086170cca237c2cf83670b9a4d5488490e30c06199c45d88b9253e498c94881dd0db2080c15182b321f926d61248df903c115be45f81db00ae18842b791db19c6441a1eec24f0aed076e0ed914081b7073436681150532385c0a1868d01b64d141ee48dfa20a08648b74617a3b6441c9aa914087bb22944da84b3274a185a06dc68d039a1b3408a829913be09247438e1702861b3406d88730a060de4273943311be1caa06dc48f10e6197c1bc967f09aa1394273817f03c2036c39594e12d220f7430b49df914a050c125809115fa02f402280491de6185c4dac3a10f82076c31586290c4318840f381ed1ec51f068f091db220e3ee48a085a50f81237e2599388917f228c80d456f9146076c45f80570ade167c9bd91dc917f228c0ed80572a1a47747db938322dd185e452861723b63ee48e783ab1d4e22beb2990110f16371a30bc6650c56185a451cff90432401240ac5a503e6545467a475d8eba3bf403c965316391d7603b80732ca62eaa314ccaf196e1e4463f4621a20a3edc0f2913e8c2f228480845e9a39a3ecc0f6913a8957180c31788b70b564412064c0c900010ea62d283ab26b617b2112c43b1352123a064c1cd0d9a0454aaf8049007a011411380950d1a09d4122824304820f4411291db220e3ee48e7901b01924502112c8a52d2e050c04a868d0c42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f3c639411d820600043638229048a0a741e8846f03b613cc11b811c89e713cc79648af808222ba4e4c23b01224d823d7c5fd01090a4e3d78293225926d617c93250dc50a4e3d782931eed26be2df81b50c6e341a081c00111fe040a4d2c8ff0001268e21989c907324f2a4cdc0af0cb5237e05988de932702bc46f495f9aee10fc6c648df9d86050a07dc0fb1d8522fe284936e916349e4458462d8c5a178a45bd5cd168521866e788610a96148c98245058de61412430c6590c1a373a3cdc40f1bb519ae7488ecd042208d209cd3ab01c9040e09c81030bd24e741e84103820609b4103800a8c971b64005803d284e1ddc2b890a320e61ad4ae6845b0ca6199a2b8c6d90016531476682ce89730ea42fe8c7b18ea114c63944738a961e6a09cc103000209b42b881392642035c07f86d508e63f5c74289a1131e1e5c4cc44738daa16cc32386370c92050c4759477273a0ea62a58ec70f3504e6081857104d60cdc136800102723f5c3b693d706ae4e6c38b85150e5a149c1d484730c96191433588610972266c56a8caf1332324c6358bdb2186130c2f18399193912e638b879715b2268c4d08c9718de2f7486184b90bc60e6465048618e2e31ec4c78c7513222b2c6338bd3218612e42f1839918ed19ae34686c50bfa475c89e916d2a464e0c7da44738122050c475840f017a01144d743a9a7361cf421e86d51d8217f44c983c68273040c1368571012202fc135868d0002187432386370c921904a0396972d2a385c0a18049008a00f42a593cd15da1e6c36a945b087a04e42398ad52c1e44b4876919923223e6c82485cf075111ce3c88adb193232acb07852f09da19aa09cc43d017e31ec63a8acb18f204e40cc939110c203941d5847318e51e6e2f98e49262115c608180010db21b142b88777a32641b489e46d9945644b4a2b91948ae3040c005826d2a4610f4412400b8eee002c89642ed8c9e46a20b8c45b18e9045e176866708ae152c6e185f7020f0be4988410382e215cc08b88b7020e040c2b84171822e093c000868d0d8e1b2414d817101b6191c66a84e911f20af48e9913d22061694a868afd00aa3ed215ec6470db226646498aed08ae11146448c9d07260f6c28182bd1d1d1b663c88e4c89d331ec5658c751902116c8e0877123ad05c600086c715fa032208bc00102e215cc08b90011ff213cc0f38f2d20321c842d992131c7638f4394946909d115ce2f486f507a31b641e887990f1e32c21e8ccad0f2232d208bc5730a3215cc14b811702e20004237810d03b61e6c34e811507a11e6e0ed879b083e047608e83d08f371e6c6f886f50f2e37da2b9c171116d045e0b885730192045c45bc5eb000117be3c98b128ae705c4000857301ce17ae11c829c8ae700042d98171251615cc2f5810d03b517ae0008171251616cc2b9829708de17ac1e894af02390f4608683d08bd71a7445b446f8b6611bcabe94f28ae70a745888905161e1e4cae691a9162505c694580010d1a1b1c3648299053605c471e90011c76401480e8ff9202e40642e786070b4a079c2f788f90ae62664a298f2d007a17ac3b68fd72a1a191c31b854b0c8201443d1935d28de1d6439545eb8d1a32fa2b9c791089e15cca7a85ea8bdf31ec45f8aca82e30a6c00086c90d8e1a3430b89a511f205c48a191dd11be44220b8c68d12be1a3420f8171193a4f849698c9308ae32220b8c41f0f2211842b988bb02e24a7c2f79491227d23e647c8ad50f2e1e4456c875715b526963468c7b159622fc4afd13d2206474c46fc05719c522fe22d844f18ea4f7c63b461780021b1c36480c905360a6401e86171276018470b80890826140c1e948b7883e363a061c0c321da3e6c0f991948f832ba43e08f9a915f51bc428489f913e3d42454c3db0c61227e67090b090e7406c10a9004906f01d47a847c19c5a464a1e4c3c9212d017602e8f408f5f2cfc0f581e91f6d1dde0058f5921d91d7627e850325091c0e38b8cba8ccf37a46c287911bc1047608e85708a33032408bc1170c2d12c633384b087bb0f7428c45e98bd233a237ad39d04a22dd236ccc7d18f61e3464046a98486036a349c7711b411a1e99b926709c64f62333d2f51c2a32c2332d0872cd6346a2f4d4a70f2a1e6465744cb96ce0b6e12682490aed07361ab81aa8117476c34891dc8003022c05d80b100020a7416d408b8116000416d81cd049a092494787630aee2d9a0e6c08b05b608cc000877705b6022c94184cb0466000494787630bd204340e68ce88bd308cc14e45c58d2e1a8c8f0408b8002022c16d824d049215dc80943d187a23ed22b8d0771ea2079483043dd87ba1e543cc8a7687bb28343c98a1685db29cc5088791150507e623189ce8117022c00082db022a125c249839329822d9c34485772736093c6d741dba28644240f28fba81170b6c00083dd03f2076c1768b670996431c67480c9245e043401e85a1088a116cad6808a8997132c8ea86a323a5132e35486af23b5022e0008b670e2e0a2c2658ce901160322176c7630a061bfc9c483d707a6043401e80610101076e16d800107ba07e40ed80af1fc62d9cad8857104a21a2405185fb054a06ec28c85c52a3647548b691c1236e188c17689f08b8b378c500457180022d9c76084cb0bf617dc861851994fe29cc3cb8a108997132c8eb869123a9) (ReplayFast.packedGroup 6 0x2d9c3548237299e1f0211bd28b081e21846e7863d05f106fe2ec85b30bfe140c0db860918a6521c1788263070213cc3d188c92671047e28c8f9a815f02bc088810d000223fc14d8573113e000405782390536003412682490aee0454088846f215e42d411b8fec815f17ac0df8e63000223fc00681b7015e4f5c74289ad0daa044c4c940af8bd606fc731800111fe00340db80af0daa043c08980c31fae190431b854b020e077c46b40af837e398c000800d0cd617f431886c50b6623fca67811f016202bc0bc81810cba22940a18ef30c1e22840ed466b8b6611ce0db863708e50be617c89ba8bd700340df867b00021ae447f85eb1fae030c02f94e68bd700340df80010bba182473181b70c8226d20dfc1bf000217bc282d39d001a098c5ba41bf96ce003405781430a0a000447f81be8a0b000447f81b70bb216cc2ff85030a0a17ac945859b0c1e19ac70c85d92d861c7cb4945eb8bb218242f5868a837f0f4406181bf02164e34858450f8a1e5b0a2f5c5570bba06dc46485ea8db315c46c146b58b0e19722f5cf9f18a61c8439493388ae3257c22984411ae514667c482111ec5076e88081db232100d601a8980871700042de8099011a22a2178c5dd036e1a24a1d422da72e365a08ec35904dd026e4d4848c81331344271945c801b026c04c867b001902ce222845b1b19003600080b3001a17ac08e400d813600343ad8000816700342f480010166047447f8518823b003417885e88167026c00080b3001b08b4000809b01321bd408e838b0ba616cc47f86090d12028c36c800b0eee00f42b8907321461ad432983b10506003236cc80b1369047608e822d800223fc04c86f50db2202c39a809b0c121a2434280a319d9047604c86f516ea026c133809b0002174c2d988ff0c1208b408e80af0a0a3f442cd81b910161d1c005422d8b66103c11648238e0226ea405c98f133a1e644cc475b8c1241f405d84668bdf02c44cd40b38c1241f405984668b4316842f792e5214d17be2f78b0e8717103c1c547478216237a3a2c23107511d0ea318dc31bc210fc6f8464ba2d6410c252917489bb1c5c84544158a065a621a9c78d143d040e8e980fb9f6a0eac8e5409981f6040c04c809b000226941e88b670c121b6400585d300b61a2c06b864a81f702641e880fb02060bc64d286d8852736a492f40fb81f60264000809b0c1216cc2e98f9f0d162f44116c0af26f9045e00083c90f82103cb4d87e302f2311a07dc103013200041e880fb000223fc000809b0c1202642e9868b1f3e48c42d986a907a2040c00588e1023a1ddc08b803d0d6a15c2081c1030132000447f87430bd5040e04c8001013618242d985d31f3e1a2cb1d823905e103ee47f86d880c302249a2850300c20f4a07ccc73191e1e4464440998002026411d81028133026c33e8677045a097c13380010d721af430480fb013216fca7c409980b6050c05180011c3219ac04880f9007a026405e94070c86101c20a92f30106140c44a85972bba1d1a07dc143013619f4051867700021ae435e829301f606d42df8eb11fae06d499282b719dd03ee000809b0d7a1ae4149867d045a097c35d88eb1fae191ca3b82bd01f652a2116c001020608ec00081030b7e53e4116809b00021ae435e82931fad08b6081800101361aec08e8677135e0002114c789142d05a60a7816883b708448b5411d86da0dbc95741038136000435c86bd0db2040c33e80a300023f5c3208609037219dc4da41038002026c35c86bd0db23f5c32481430c8e190435d860911d619f433b80a328ee152c763810681370474145855902060004114822d03b615dc86489170a8e1cd41a9809a8453076c11480010206183c26e85e90db208c440544dda73a04720edc00103b60004081811d012a4f5c20042c1848a4a2c0dc8243288508a6081811d048615da08ec11d045213740818b6700020f4436c8293045a010416047438a320f42354c8b72b9a2c3c3c78b46845313740008103045204745b38505048a4a2c30781b9135a1aa4326840f2432101c3d196190bc6208c26b8eda8d5319642b7c5bb1899137600088ff023a000426e856f0c2f103c36a456f80021374323861689bb137408e856f0db23f5a2b7c0010206183c26e82290cba1b2466f829b011215ba30bc6171fad15be081811d01921aa226ec11d0ade000408187430c1e06e432093210f461b5423d89ad01fe1cec13882fd19de4c642f184d109ae1374395875b20b51d0e08180010c920ea408e856f020606e457686d500021924b4b860f037219043d189ad0fc6313417c87270bc65a643a1456f8002040c08e81b915da091436486490d1a15bc3f182430536032427488f9057a1d147da80551bcd15be08683a8897308b42d9860f037217cc3d181d10b363df400982af0801047600088ff000204740edc2310205045e3338b6708b6045a08ec1db023a00042d981030c1e196425c85f70add0c06180827090473c1c77c82371c79076e08e800102061b1476081db0462273c00086c7298a183c2d9865d0be6208c363944e939f000430781b90b661b14760847287530254946411d8752047400583d089e7165462544b996ce183c0dc86590a0a312c90c43a98206047400580010d8a3b040edc5fd00021b142d9860f03723f5c3238aed075231d425c920b18f2)) (q (ReplayFast.packedGroup 6 0x30dc2768bdd04ee2d6c5ee831317f2228419c8149183a1e861b18079263d1126192811b2112046c84681570892046c3cc8c4106760cbc18995bf18c1055e99a81568f37228403c8d4e895f2c8403c8ad882af046c22484af0966380c1928d6b065e050c38b831315c6055c5a48df715ea09f42278339112512be3cc811a88931e5c08d4381a09a469c25291b485df13b4a5e42c5894a426a14ecbb31b2907761a282ee82371c7438b81dd1a36367c5d08c7b053a304419284b31a8636541a28b31161e046c4508d771b2a1a1c0588d8d0a76360a08dc71d1a36304463d832f0e3a12cc6ca83251a860d145988b0f0292283c506811b058a4e6c34286811efa13742fd82b525c10b16b3382c509b9046e2578d9d04f6367c3128d950e2e35dc03c84490aee4e6c3cd8523049e0e046c69651087610dc32d92e709a2046c4cb8fcc8893179c33086891b1a2fbc224885511861ada3cdcd9f095e36546ce827b1aee01e4312939b0a460e046c6965101ae196c9738437234e29347d1438189e20e0214ed3350e3a07741978ae3053a1c745078a0d267a17ec38284dc853b0a745878d9d18f612bc13d8d9f0c4a2e846bb80790bce02249818fa31f4238ac66341dd8e2e0c9425981dd174a2e145c68b9f0f422d4c0a6815f068a59244508b990f36258454c479b97321a1c058879b17351e8643081dd89660c9438b8859112a22840ee8d4717fa34346338d3b0a62051c97692cb15f202c469e41dd8e2e0c942598859112a228427a81dd18fe347c60a8d7b029222ca0eec717064a12cc42c88952a3a1cf445081dd1386271468c8bf31a2a0f1c0a3815f27b219ec19b818d087a118436a829b15e1077638b83250966216444a951d0e7a228427a871d0f4207740a4871d271e06ac044815b0fb20b0c162925b1e6a3d6c57793870fc6303c2528f5283bb1c5c9ec833702921a1c05888b703ba35d4604857125f122de29892cb199e35fa3d0c1490e2e2f4c63c8991131e31cc0af8345078e063421e844708a64f6433d8c7718ea1e84b0c48958e3a225445b8c7f1a3e36646d18c15029214b4b1a815f068a2c4c0c68459089a361cb288d90916f1c742f4966b0e3a052445b8bb30f26304c0af8345031a2cc42d095df1b1e1104afa48b7829213d43c98c131af222ce993938690b34cd442c48a98c564cc41fc485989661c5c38e966b0bd22ecc29688590f2658d45718b1290b359ac2f48859277a113c0ab8d8e90b3062442c48a18bfa33e244fc707263522566a38793203d21865d28793266a2e8a42ccb1115c6304a405c32f064a3322343d3130a46417a283c46108b635c21f3c67b0a0e0f9c23689a30c861a1a283c679198a4f421ffc281018e0f8407983ff0f86141cb3b47b5818e01cc08f47af867631823cdcb8d173a14ec5cf46b586e614cc35a4777a366216a3adc62310ed1d5e1f0838f087e21e442d83f88deb01e437a474789de22ca38fc0c72c5a1f0cb134621a5fa558a148c9e50c420a4238ec5010a7e2fb237ac4f70f6a575a35ac38f11b514ee1f0853a8cd701d4acb44e986e613a2324cd7d0f0e35ea310c9e50f1e1e545a645eb8f2a2f3a2f0c147067e231a28cc0c70a1e14622b9cbf108e514663e190808a1f58243b8962c8a0b0c2c5d344f382920ce446344e981ee0ecc3e341bf8a6a06fa212c42524ba0d6a043c05f010d0d6e228835a899711742318d70898b14dc0af848289630cbc25744819e9e427c0f9905c88e70cf4a518d2088df089458a4415982a0d2c68f419382be13140c94225844a2aca19ec71d06790e2e1a48b528703112442c433da8ca2fca178c34306790af61a0834317f108961a48af883b73d3c84d83ab213d06fe29b82f482ef14fc0d392b30ac9047e7988f2703ce3c9207cd371191d02be0298176801b11645844001801a02bc1258001040e02ba000c00111fe0034057826104ae01940db95d329ba15f42c580c319d60f447eb8aed0c921f8c0a1811f082a03e208bc52f2595040e17c88a4811b02340814107814a48dc0bc942a81f715f435a40db82ce0c32057c117001a3a1c000811703b623fc36481bf001a092412680fb01b6188416d80af08260f5c0468630815f06fc07d8001022e076c47f86c9001a092412680db0c420b6c1c58239015e197470b858703c103ee0008117015e076c323854b0c6e190400681b70eae23fc364824d251609240df8aed020e1f8c2f083d7087203ec310808d19e215c42408b230f222c7207dc3d70002191ca5484e901f20af407d91e883b7000408b8239015e0a7208bc00d015e4f740df80af001a000417881170daa23fc20780c303b63f5c06d8c87000e148c6d78225091e1f8c3838d0883b706fc00082f1022e1b54207928b015e00340db86410c6e2bb43f1854b020e17844118224823f047ca2d83ab03b50bc60df80af0002045c35d867b0f8252a447f80c2822f00040df80af11fe030c1788505022d0bc6057800109620bc49324117822e32e217cc8a10c610bc63cd87c0837f06fc00680af05e2017c01e87ae85e300040df86c70d8a1f0400681b70d724a2c74280af1a0606fc00086b90b6600349458472837f00042d9800d0bb202bc0db85ff0a0606fc126928b053a132c31e92170f46041c24f850e846f0ec45a141bf800200342ec85b3015e06dc0df928b2186) (q (ReplayFast.packedGroup 6 0x58aa405c0732cc107e60fc8dc308ae37823dbc0c720dd1e8609981310f491e6e0399535204d1d0e2a993c129f91cbe35291948bbf177c549453b8a0614ea042d4db010918f631e92170f46597a38fc147088a58b4ad387d90976056a35ac7511fc1120624086b51e9207d483442958d3e0a52387c2c72a7d0e561ca8399092115062a08ad88e171b5c20585c68d6b12040f881ef1ead1a1e07a80008ccf03d475e465180ee19422e5c5f90b8d167eb0f9624801b1194006454d889e363a29dc719135513ce2fe95b289c31e2469042298452287a258c55d0cce1e346c444738a661eda1ffc44307fd0bc6222871e844b0bc4112429583d20a52223c04328910c26184889c8587172c1614423862a111a210c43f0d6902be07580ae85270a4c3a141f981ce07e207fc0ff139110760fa8a628837167c9f842fb85f64a1a1f3c4e111910dfe07a870a85ab03d416a437b88264faa19cc59924ad0cce39b8cee865f1c745af40d381ea034a192c0f51d350c264768d8085871a3c6614093814e024a15ac1eb189d0a9e1bf837a81b3038c05180d881eb0ccc07a427786e61bd20dfc4530319055e03490bc8237114c58340f581ea1c740df8d310e3a03d40df8d9f065e050c0ab8b4504fa2f1c08d8e0d096637fc278831320e201cc65741578e3a06fc07a8bc71b3e0c946b3832f02860c4c1f3815705361c740df80f51b3e046c259832f028629e453b81a501aa2f9c05888d509aa139c6578489132e09dc081909a837f046c0df80f5054e311415a83251ade0cbc0a18313179e111c65b42b5823606fc07a8da6854f03d408d81bf1b4e0cbc0a182a7169a09f41928d6f02ae0c4c2598bcf1c0e34e419c84f3112637342278cd71bf50a9e08d81bf01ea2a34544853b02ad06fe3c8854d01ea0c946a38ba51a3e1ccc1a384f50e2605240df8c1502be483c3f387e924b61fbc259888b11ce36649e98773093214b421e884f10f60e3420e83df061236420dfc0f5174a347c0ab84b31b3214b40df8b1318fe25349de8d87089e2b9c6c841bf81ea12cc6cc852d1a3e2e940ab8be70162139c63f88a11b0e4b2c6bd414f828e063207ac0f50e3a046c20d8bc9029e0c941978d05062612cc70084f1037e2d1c13e8d3315f60d8c41e889b204e32c20dfc0f50e3a046c20d8bc9029e0c946b4832f1a0a29ec53e831305860ad46588447187e2084923933a829f03d420d811b0e3a368207ac41b037e1e2c0a7841b0e3a2e8468d8b0f0966365427880f518224de43f4889b204e31ea07ac41b09621c740a78b0f01ea09e463d40f582ae106c38e8ba11a36053c58784b31b2a13c424c834702921c4c397855118f601cc81387d90fbe22d443c87c90ee603d46c68ae719ae360c3358d7681eb108c20e80f4829f106c0a781bf8f160a9a0a7c78b02ae0b8c14d811b08360cbc259814f06b2108438e8ba11b2a304468d8d8d09e206fc6bb850302ae17f4244829b065e02c467c95b30daa138cac786710cb9053e38e8be7104203540a78e630f16283499d41bf86921cbc29a814d0e2612642a881bf2539106e19287970f12106c08d8d4888370cbc20d44498bba1b5220dc73105c614c42a6815702361e24343844906b21e6c0af81470f2e12cc69084731b364e1c0c684990fce1fa443d889b1a421c7427a854d190240ac58a815b0536108403c8d930c62106c38788a08f371e5c60b46878f12055c08d871d08921e5c690868729861e6c22d844f114a2b9c6c9479b8a624ef46404687943e2fa429dc0d505364b3446a44498e3a046c3c483eb174d108633e8dd920bd0a9e38e83251a8506fe0a6849902be13bc1c7884f10fe1fa4210968a82af046c38e8b6682370a9c38e8157037e2f1c08d83251ace0cbc0a1831307cf30f42238cae854f4cd40ab81bf0e3a2f1c0df871d02ae046c19781431c1209fc1928d6706260a9c3d78c3c854f06fc38e81571a62046c0ab81bf0e3a0c946b38339096637fc278832f0286382413f831315c62d141b1883d1136409c65741bf8e2e055c08d871d037e0a9c1f38325096635745c884f1266a300463582770e3a2e4463581470626343c450833f0f42352a1f3c11b02ae06fc38e83250f2a3592153c71d101506fe0ab811b07ce1e6c38e832f037e2df438b93d9066e1c741898b5716d20a9c5c341bf89660cbc38b871d06264f644508337028606fc2248c6117ea30642798abc889309dcb078ad4837f1c7438b88a106261a1c05881bf0a76111c6198c1918561124611453b97b6329464e8c890a76324a3cdd33507cd1126278807906e610fc1c783e111510f9e0ab811b07ce1c7422443e787ce055c08d871d06260cbc3ca8c3b1a02111c65643e782ae046c38e83e708931e545e243e782ae046c38e832f0966050c95d87950bd254cc2788af506721c741898363107a226c8138ae31685055e08d83130e2e0cbc19284b302ae11243cb814307ce358460284ed18de2e5413b814720ea0d8c41e889b0f36056a1f3c32f02361e5c189885907ce050c5b68b8b06760a9e153898687cf216408d832f0f2e050c189844713420c4c08d832f08921e5c0a18859088e12cc0a387fd24b6222c0af833b0e2e22841f34447867609dc63043e790c232346549079031a325c22383e7194121868998a6c90b30cbc08d815708921e5c0a184b30e2e) (ReplayFast.packedGroup 6 0x2714069802b14e602ec052892112c20d4457a80e3054226c438082b190b20b52150d6130566163c3728e0e81c72f140a48d9d136a2d0c069876d1356050c53984a1248e0a7c15889af105a0a8462d8dc3242214ec48840d99356050c05a89b516862f140158d9d14e602fc06c80e3027a491c05d8af5053e08dc0a489af105a1f2c45980f2938b058401589ab028629cc05a89c5030e029409e89c981b221a24e2c76d0a962d9a4dac9ab129126ce6ce878b279238224d8c76d16cd00ae3b689ab0056050a4d7c341285d26ae6ce89ab1c120c6c34349aba79236746b283150d0d1fb619d87ed0fe905ae0b5802c934b08d44d2821304223a424d2cecd042e3a321c8c391012a08fa4d1c0bd0ae5267e022817525e64d724cdca9716c201dc5c74999933626648d7499b842608848c24999843645824cac10f2aad0f3695083cc9327060ca094991a3aa440c10f919290c321848599061043e425a188c6150b35006600c8310930f0064a8b483d803220f231ec0190c79037600c80dc820f006408344b9803212e2458c0191161260600c89a291a30064468497d8032510a4b4c0192a6124fe00c893e90d30064434496180323c0a4afc0192185257600c90b68c7f006431f40a9803202a2176c01905d9256600c8e4892ab006468347a380321e8a06fc01901bd254600c8a70928700646724933803233aa496c01916e5249e00c9318854b0064152470d80321c32490c0192589246e00c963e922f006478d491180323442484c0191d09240e00c8b1a91fb006448d48f980322c3247bc0192cf123b600c966691c3006499d48df80324dfa46dc01918a9236600c88d891af00649a0412580320492050c01901411bee00c86fa91ab006471c416f803205ba464c019288121d600c8874819f006406748c780324cfa461c0192775230600c93248ed700643b548b780323df21e3c019078d22d600c92789143006491b4853803248f241bc019242d166e00c859a805b006401646598cb2447c10b91848cb3088c10d90e8851b1964882828d2329196632c821d044646ba32cd11f044243d22ccc2131ebd165610d915c8b23442c892822121f5162e2be857f041a006c0f04583ac3659bc58743b1803238ac32b85930c12430a11bc583076208dc222844f1bc108de11b8583aa36160c22684511651160ea8d8b2508ca37421d8cdf10762116c6e944c18e3a214a24ec0f522dd0dbe196836e87f71d0473e417781fa04540bb436f8e7639f21b6c0a502850dae0638e892ab90ce60a392232c5502f629f871d034e50a2056d0090285028e28a9434804f114c9cc40218a7a561a00cc5910b2a16642c58583004200640138eb314ea1e443cb8a8518b22a02015c33516cd009e00c802109810066481801880430db405188c1003302b4450833906de00ac1b58a0f015a289451780190042020c05185950b32160c01383fb14fa2d049b38741251615dc4f58509062e03d441b4027815a00ac1b58019004e02f453c43fb86d600ac3c58a0e86d702b49f380a2867300ac05680a327ce2482015c02b0e922fa40158531015a0dbc2ca85990b0623f49b3843d251615dc05f833719b6222c92d962b0f2e1272015c0ad01460fec01589332d0624b2015c0ad07f60dac1b784f5003216540158599004e160c0108659151a29249b39395251615dc44580bf066e496cb1583392a1d196605683fb06d6006401380bd954202f21b5c0a306d60db44d993d115190fee3c883fb015a127619c896887f70dbc27a80ad0f22242450d88ed14064e54445925b26f22a6c4ed436f815a028c4a193e712a20dbc4ac968311850dbe4a180a3015a4f9c87540ad815a250c4aa8a3f015a250c4aa8c590f1e2572056c02b00420fec29f88b707f6140457980ad06d6028c1fd86592b320dbc48489ff144601d4231800508d612743c38a1a893b25a41b580a32b3227fc511945f15363a7c4ed834914a10dbe05683fb0cb20dbc3c7893286df0dac051959913620dbc3c78a3a86df051c051855706de12743c78c5b0fb2496c3fe89fb1db62732056c36b01460fec32c95991426249c5198075133e4d4c141843d08d629140568a8509d222d245bc71724962f840d38152916b1e2c48846598032008404043fb970229941fd8a750cb2116c05d8a448cb32e0453a8a130cb21e5c4884659970229d450993d31116496c32c8a81153627bc3fe897d281222da32ccb8114ea1e5c50943fb81ea050c2c8858307f6195c32c840f26be130454d8b81116a27ba461c79112b922de3c88a84916b0c5400043fb82865a5c2a488f707f62a6caa788b509820c5465e89ea916b5a5c47b800087f75a5c47b8143116e22d4461899507f64edc18d831513e5230e47b8b66916f5a5c05188f70356032c5b348b591ee00640158027004254444ca8b6690f321e49db48b386c20002454c33502852286051846d0cfa3b021fdc3fb141d1746207920c8a8b151407a950686d3452c7e381ed23e1016681380590ba20da2188c20906212276228844b1af12256348869723d9224e8a981e51fb51aae34f86ab24091b668978fd325de315a2cfc59f0db121fe10d8ff490f355bc1098e5c90c3218410e82232141218682e822120d503e607c8ada83f307e458b8b1d1c6a2d0a42cc23b0ec520f6992943c83f327840fc4821ab7a)))) (q (q (ReplayFast.packedGroup 6 0x13a44778147068626fc855962d05e212ec3ec963714aa1e2c29f9277191923be27483430f1614fc93b87e5140e23bc5538bb7175e4f9c5dd838f2b8e569a477ca5527ce13a41a187e5140e29344a388ef05e2252a274c78b1ed213a45ad8935149913a647984b711e613a47b48975149923ce274878b1ed212cc61b44e994c61e2c3f28f69140e13a45608c2700ea4f9c3a38c2e89d3298c3f28f6914aa23cc03a827d14ca115c2744a65940e25bc5264a638f1614fc93b8f69183a25ac5264a51924e23043b348f391e62936280876a94930a7c16a4a459e463d8251fc235147e084c10d8ee0947f3b3410a8f009477079c7bc4a339e5a086c7944a2f80da00b2224c5d9089128ae6348c8d062e31ca512c31b1699288e9c78b5494370c149df49df93be3a3474e82211d21277e4ef821d04463b824efcf01043e3b32453cead1d5e1d54752451d8a3e14744ef88a71df51ad6673874f0d69284e67e909d1fde03a47aa4a0f916e0aba501c0771bbd27ee4fd91aa93ff04fc09e802c93df27fc50189ef1ec1280e10f82211ec527fe7d18f6d043a3ee24fdc22321e527ce639845718e927be1118f9a93d742e481884a5217d27a67a58f4f03c63d224f3d149222607947e249e585660b524f0c4011481080e303808f040501960488065005900be02a802f2bc5277e78c8f170a51276e76a962e885b3b7476f85288623174c18843ef885a0fba4e8d64b16cd1bbe0f586ee939f23745838373161102ce0598efe89c3347c2708d1a939b114c2208b18938b11546bb442f8aae10ba08cc1190355153644c8fd6821304240d544658a06123208dd48908b6046a006c44d001a160a226c44d161e1174015444d88b61164588400d88ca11349d5800d1b091136226854d162111960158d83275611362268d8d08a22c3a226c465089a2c2a4dacdf7089e2d2248bc67b122d23364668523168110869cf842110ce1d349f247d789da3a843eb49b3825a00b24cfd45d0f950cb639d832d01b5254e30a820c866316fc198483b841a05b44b043638b524ba2189c2c7056e491a158c2b10a7e0c4a158c2b10627254c01542b185623a045ac415197460ac45ac8151179a0c4c5e5831706aa2e4a189c31302a22f3439a8ea285630ac45d18363211a00aa1b1c36325c62a921b1c2b1179605445e68ba32c962e4c18b833b15ea4e1c92d883b133e0d8a4d8c80112bd267e5d1828316d5254e158908d17451fb62a5854381ea553a158c15118b22f320a8c30b27921db4185854b0a862d645d1895317261e4401580e30e3a14040268bbf15ea05349c387e70fd21c042f8882b0eca1d8c5b58283135e1fb414f831510c60ac40a18bb5025e05445d6454397461e4401581a717461e2c2bc8bca80cf019c01642a78e2a1c6446085430ed1050e153814285630ac40a1420f841e267a4d5c20f1d7126561078eb492d3083c4ca458b841e162a1d8c20f07612576a0e814281f7083c07d492d841e4dd2083c107028524661078e168753083c1d44911841e4a9247bc20f12d1238e693814290cb25740a1463f8c7e050a054c0a90285218e735814285db0bb40a1485b841e246242cc20f1d75212e1078cf2907b083c8394401841e100241bc92d028520b61078ae48257083c09547cb841e4df2233c20f08cd1d7e10794f8877b083c1de4709a43a050a37dc86302850ca619481428dc7083c73d465d91ee050a32dc20f2d29195e107956c8ca7083caac40a18142050a327c6fb0285191610794fa8c7b083c9404639841e4d8a2a8c20f10c90cae19581428a8720dc0a1423b8476050a115c22b028508ce1198142847308e40a142318462050a05ac0b50285089e113814283a3083c0e844fb8c72050a14cc29902850a5e14b814289f3083c32d4409841e1972106c20f04190cd63278142866719140a14331841e195a153c7370eb21f2a026d2290a7213e438e8c470dfe517c2a182a709821d8c026873908124ee431e84fa85c320f40a142a78e3a3dd438490de81c700ac07192e31ed22afa071c0e325c62d2a071d2e316220a44071871d2982194c0a18e69154a2c042118ad681c715e49a98b1106862a940c4871d1656038c59a8471163e050446e957706e639a41ac8ad7268601e47df41418e3a1bfca2f8f7519fd038e59593530a02248c29f871d08320f8424880e311ba1bfc153854310961d8c31e873909f5038e1a18aa5093214cc06c8e69160103663998742817710fc1b9853309321d1c91a885b10be49ec3af815502a102965e580751b9101660f99178805702940158e0b00b226ac0a1833514e6515446f82ec814b00ac70580590e6a26ac0a183350dc5016607a8e091b3a01640158e0b1356050c8048d6480b30c5c000402b8eda2d9c5e28d9d1366359402c8c3b0ffa12cc6fe84f10fd220ac44d8147068600ac4d581430e022bd438982df280a0a7c09782b080b326d45a18161178a00ac2a889ab0286367453980b501b2038c20c80a515ea25841a0871302920d446b289b10176238c44d882b18b60b846e1934d1bfa12642788059109d02ee39987130ee6198405d870113765182071c9ab02862f146ce8a731be2038c09781411bfa12642788af5280a0d0438981490fb220a493d82df0f16370c14f8e090e020cc419985030f97193c31e40e381b226ac0a18161016a) (q (ReplayFast.packedGroup 6 0x11dc2428b0b160e273c210876f094e05347b48ab2894f13bc24c853724f6146443884a6829b05345784495801e281c58489050e3a4d7c98b84c115da10f423b8b070dd223744e78add16150f561ea849512561e5c4834495892a3164498449587aa1e4448343f591521d9a1eac90707ea24ac1ea892518b21e3c49843f587aa24943ca890687ab247c29f8367140e4f9c93b8f69121e23c448a890b11ea051c37a88fa86c755245c54035893601fc942804711fe08cc07a928f03a20b1c15b857f06c6265411a89130466144407a8521058e061c08893d5008e23fc28f928f0ed2126c26c8035125a093c503877f012d00d603f851101ea148411982c7030e0444044804703a215fc15b8363132a08d494188ff09364a141ea8f111cae3bbc78b8e431c5e048c01a43d58466011c0e8857f01ea0adc1b18995046a0b1c9479283093601fc942821b092a3bb47288efb1c76048c77a80351fd2388201ac367007200d4378884286c7148428f8eea861f21241a7407f80fe212424d807f069e013a172c49b0fc501fe163807e83670c8472f883080ff0b2403f40a186da00b203fc363014206cc03f81131d0506ce1b180a10c3608d477480f51e12084c11d8f210a3e14443b4823d1e260d9c72c8039008e293c0da84d7099a06cc1ec83d51c62147415b82351e12148428f84a1061e3bc4174812305ca39140328eaf03d238a4633828918d90b960d8808f05ca014c3d641b386c60284789861b046a3ba407a8f09042608ec79085a91cb200e41d081b5146e3914172880d108e0dd41fa8f15079e3c7426f81b286c7011c52784d7099a4a0c11983d912d20f4a050c61b07420284769836301ea18121b1ce4f01ea3b3411d8ee10eaa25b2050c61b046a011c07a8a4f036a147c26b8511099a0d8c77a8213047608f43b48f110b4e1d54050870d0c5e4884456927d05ca38fc51b85ad07a918be346953b114e0a1c63f45ad8942135c2668a3700ca0f647138ea90a3a25f21b1c0f507420d8c7288495059a210c93e85ad00fe044c737407f836a128426b84cd07aa0f4c322807e8b5b03d40da849b09ae133446e85ad07aa3bdc51b80ed1c7516b624d88dd0c3603d42d6860591fe28fa2d6c23501ea06d424d84d7099a08ec11e8f010bea0b9428e8e3b146e0f621b1c5ad0c3608d402380f5149e06d428f8511042608ec11e80a10ed2290c25287550c0a1c345288a371c660b9440992a306c618bc1fa86a71ca60f3c72a4a518942135c26683d907aa384428e88a701d238cc0328e4b12fb07a4ac58c7e914f38a4589828516911c3625084d7099a01fc1ea811312f9186e07a8a4f036a148425084d70a221334b1481870e1a3afa050c1b5093e126c250823b045608f430d807f11ba17d405083cf1049028626b84cd27d901fe03f80a08c37126c26b84cd07b20f5428e85f5129223722fac5f505060a1c6cb45f598f20a24653451d8d7e17d430d41b39e263c842d48f210d4e391430285210a220b9440992a30c5e229c28e81eb0365293e1a7863d09b213344284a4d84b2226251ec8eb0d5e516a2ccca45043a1662517c0f51d8916662cc8f6094370c6457c4927924e42c2507c293054526fe887821722ed26be73f8e5b044639ba4c0cf811eee086c7b9497d9cee391c2528e8292b316fc488494ba11e42bc10b9066928f0174040483f8dc614a226dc4db09ae128451743a3907e0e8a451cfff1146088c43f42a38546251c10d822321cd251e8c18217223524d67af821b1ed921fe43f8ffe924f424410b88ff20d1244e24a821b1485243609280bc920313e430689bb0b7639b2314c6590c5123ce30785bf0811008e29e84cf16e10056011801527c523be10d90d090d70874872483f907e086c10b9112907f4394111917a90533d3410b8f48889320a43e285f30cee112431648298de61bf45288eb12559209675886ce8f8b1d9449387628ecf152c3d487630ece1bf4379873912b2197233cc7c327861f12219cb410a4619e483d8825086511ee5a085230cf211ecafb907b104b02640a04489891220921f4c3e90b351c6648c93448b2f165c50740bb89ee02ea316c7190c5900660dc80189017039c405465188c619423bbc149107d1b963728a1a8eaf00ecadd4065836e0192188c1b9062103fe02380fe8a9f06ec36f859a8a33153c3ab44e9888a300a25dc44b0a3108160bf8204868707aca0d41938692064a083c0b5020d05064c0897c826f11141b9874701d21ddc91a40d990d658aa007c4e911de051c3c5853f24ee1f9450393e7001e03645968b37164212ccae186f515b1036600785010fca281c06c890d0ed5036650387e50a7e49dc27488ef27ce1404007814111ba04dc24c83430a660f8406c93c912021daa09bc9130ed5003e29f850127ce23bc27483430f1649dc503800f026e050417a84bb147a1daa25dc4f1018e0ce403a8073190504de6d889bd1ba9003e9f384e911de0d0c3c584bb11e613dc03a8339018a030409b8a5b14be01d427b8147096637b449a8d2902b62d443ec87db026604c441485f1001e26bc4eb92892a0524d69a58ca0826f01d49f3853f24ee1f94503871d028255dc526801f002e0dbc4f18a4f0106295418a81368983140438e84c10ec64b74493c737124d23ce28093e70a7e49dc6dc8a270ed512ee29f92f7087a) (ReplayFast.packedGroup 6 0x9404484ad0afa26e438b945d04ea0cbc38e810702aa0b7c0e087fd0fd21fac44d87c9076a12bc62d82fe876b056c07b8cca85bf1c7419785010e2e12b4a2e8e61004a00a438185150112158c9ea8523069e124408381550d121e0c127843b071a10f42f282df183a2b0462d84f700ea210216fc7170052140438185150ac60094256945d27aa0d3c24886890f06022438e86b5169e14420aac149028e055435a8bf8820f00a4381851524961c742808717095a51742b1802527aa0d3c248868902f2022419781070292051c14fc56b155d041e0148e610e061454925871d0a021c5c256945d0ac600949ea8523069e12443448783002e093c21d84e50736041c14f8179066e02242be89b904ea0cbc1da856b0382057c3fe88e50fd212f427b882b05be348a2b5cb4f0d6a3d147a385198d2231021dac32f076912b67308025002e00a428082a50bfe093c25685d727aa14546d7856309570d3c24843b591ba13c40ac87d924b61fd42888ac085ff2d3c03981c119190bee3ca8b5a82a701dc5b64025912200a4730801711da17ec15287030bee257c280832f10ae377438e855904ba08fc17d804700fe0b3cacc8204802f00a4280871d037606d40dc815310ae0bfc6ee823f004a005c44883af82f20b52012c1110ad5005e7b481b90e3a06d4280802902a6215c17f8ddd047e09d429f83fb2b0e005c508896713b225044828a05131e01cc21240178e3a140401482ff02a6215c0dc81b51bba0fec7b4823f04ea005c158897b14fe07044f640178e3a140401482ff02a6215c0dc81b51bba224439287072712007c11f8017127626a41c68f69004a14fcac380e507f606dc1d783b512c624f44c687b513c50ed63ca897f148e255c2158a5c875f0bfc3ca892885ff1c041974153837206d401485010e3a1d840a9823f05d317446ee41539ed209d43b081b5037600a438b85010e3a14fc9a988bd07f612cc925843d02a6512c0bc82d50dd21a243c1833705d2285c4f88a6b125225fc4ab934b13410ba617483af05fe0ac43ca8940875f25d44b7875b12f50bfe17f89d9120a28241cfcb31131d0bfe0e08bea85d327744fe896b128a070618b87ae82a7140445e87610052054c0e0879514ba24a44bf8957076a28d20e0c905140a259c4a089bd13f9054e158892312f6295c4de8a3080531c5c280871d2b6a14fc579935324ee070400f858d00520e7c17486c302a64e6a174c1b9036a00a400f8717047e55e40a9c15316fd070628c8c590a7e49dc28088bd26a62bcc50395b50e2e1c742ac89032a3a398428f873d0e7e1c1416488b726ce250c2e485a703820ba417f86c90532093c45142ff81121a34367840906da018c17f8f2b1e6207c486d42ff9446205480c8361201d0ba60e0850115e61c5ca8e871d26a6240c73082c90e0a1cfc28f88bd0a7e49dc0448c59140e56d42ac82e908121b241b680631ff23c941d78ff6838314649a989030a022bcc38b951d0e7a3984382936712861c7416585a70e7e22dc16486e90a7e49dc50384b3132e316421e88bd2b6a1db405f81c105d2187420486c9016a0db413694e102420bfc255859715562f5ca5b8bd88b2f165c43b8acf018e32422cbc8dd018e326a255cacd17aa031c64242ff8112030c17f90f51ed60ebe1b08a2285ff0bfc7af8f611ede023c33642ff80a607d487c90e1206e43c40d8808f19a600c492942e98a324d4c481850115e61c5ca8e873d1cc21c149b389430e3a169c19b82c90dd21cfc45e853f24ee02242598c59087a281cada868d0eda1974367862905b622c41c682e9209e24d4511831b062a3014ae3859685d3022417490e322123d8c9c190d485d3022449a8a2b144618cc25583ab075e0c6c18a93b31ab1070628c93531206140438b951d0e7a3984382936712861c7416585a70e7e22dc2e482bb05921ba445e853f24ee022450384b3132e316434685a90382197436786590446085c16d85a505fe44aa0e0c0bf0b92022421e868d0c3a102436480b506da09b4a7081210c0a070440a81f11e763e641748f84838316b401981ef231a07048b04605811228ac86d85ad0c6621dc25545ad9f5a3d0c7c882e9806e070604782e9038116a634690390b52102436480c303861fec3f98883103216b47d98f9b1f6e3eec2d892c68b5b2054a0791948b531a3432e86290af616940f994f68b4f090c4d686ce8a331c743a08e7d0a31165e6ac8d552b4e2c0a28ecd4f26da2c0a28cc7172baa19cc33788b70b2e0f1c730451186ae1e545578abf0a7e56d4503927715722adc4b98ab5094e05241b986f5155513360a68b4c894f2a642538aa715460534554964b152e2a642808af3151e057c2538aa70e6212cc46e8a9519b21f9c26682b12b6a281c54f8ea11539133654c84a72125130650382b0894f053462c8aa8892b016c016414d8eda053435483470f221e2c5a2868727922bfc210c31514a90d1e482876d029a3bfc35480f50e020dfc576876313762b2c323863716121e8c9a4811b0112288c4e795771f92123c36286c90d761cac7e58f9d1f9e13440f5877108763dec1308fbe829b1db42ae871d029a0a44071878f120a013446e87011cd21d8c5788af90e260d1c54c84f102923da4559938702be23943f4812f10560b7c47f8a48829b12cc9a988dd001e12545898a071612))) (q (ReplayFast.packedGroup 6 0x1c049e48e750f8a24b43168cd1049215cc83142c1a0ce249c41483ad0c610ae605984d90f46182c0c1820e82ab140c1ed84e30165046eb5a80890a061f3cb0240af8d921af4363829b048a183c16083ed0f4602bc044850301670b2c39540af8482169c36c8f7f06ba1dc46d096111629028e02183b50d0e0a6c05786c10d9617f404480b30372028a059c0f529820a6c14c89350b2e12ba051c04305720b2c09f83b50d0e02bc2fe84b3094617cc36580b30a92028c20b93a907d102ce1da8687008602bc14d85fd01121b2c07a94c1027a04fc14c8919005a025405984ae815f02bc0aa81f70d9902be09f829b053202240408503003e0b2c39587151d6214443664043876a010c0fb868702aa12cc07a829b0532046c057833706ba15dc77f8597000a3dbc16f869283ef093436081f681670ed4343835d066e055414d82990a3212f432d874f12863f5477f88a500e6280c7b680051ee218c436380b30e4e4fd208dc701279239d429582d5002a3c3a057c15505360a642d286c70d7a169c2d48249049e1b647bf80af1e6e3dac7928f5f0d3222e494887e304060f5c7b383150072046c17940af8db216b48748ffd0fc602bc1eb85d1862a288a2d6d24303da40d48688ff301d6014c047869907aa237425387a1117516a62bb91111eca1f8c84283d70c61169e121824108c116960aa829b095e06e41238243048a15ac83d910f1eca3fec2fe863101d6167e03c84a6895f03d414d8299054624d41d1824f04a221fc36680eb0bfa129c511831b095d055607a829b05321b2436186cb298215ac314893503da165c1d1824911de05522cbc33706ba15dc7ea80731dfd15ae0dc82430482250c0aa8f7f08c21d441ae92ea8a331d441ae84bc88c311848884043853602242fe83b50d0e12cc19280430536022414c851188fe1c62021c061053602242fe85030532010c040801f0fc61b34123867114521e8c02e44bd9b0e367c5898d1f129a2e92256c1ed20b1118686b81ed1ec905c614d8c7b1596113c230817118ee57e463944ab940e00021dac91105310e564f98aca85ff152cb3e89aa85f7167c174401380260742174c0891446001216fc461089e116c3188e932bf22292150d6b9053f1184b11417182e231ea139c14d1629095657e827283ef226414c86bd048e07dc07a862883ef07dc0f981e701ea26020fbc15503ee07b449a817d9ec605f47a441f7a1a2086c0ee817d20b1077682781f303ce3dda0aad0dd223e07b47b640a9a3b625948e74029812a090c3c08cc10dc5009681290190436401a00bd35301524b8c012801700521c5c0ee88b70e4a4f5416d8685069e05520eec73f0e05051633f8683116d02a629f8025002e02a437b8705100102a6054871d028a08fc04a85010ac64b8c012801700521c5c3c193ad27361cfc3718255069e1c940aa88b68383269c35886aa82ab0e542f1414585920092094c56b133502a601280290a0217440544107a3223e6c8ca89652259032e253814702922aba054c7011bb900969718024814b1854304823e804b02a40128e61019602a40128e610052140438e85150a3e149c3a08563020e1de42808741014a02a4012832f00521c741748089076a04a42b586b51ad654ec3ee4129811212f2052c0a9004a398405280cb80521c7496d939b1f3e4cbc12e823e814b1404197802905d21c7401480171cc2009405482e30a2a147c293924b0a02158c0838779066e0cbc1ab84b30252257c2dc85b7047e05e40fb8653069e032c052814505620bec3ca95c6828b02240a4814702aa0a7a065c08914461ad460a8ba5162636645988c7e814b1564730851f038a1c7428080a90a2a1de41ab8563087a0094044832f0052051417f80a5019612bc2cb40cb8e5a00a418b85110f2a077457a40a581120294074828905061ad465940a5811202945a786b51f4a14647d140a58112032c0e080a4828b022425382b105f62a4416f41298e3a00a4730802501520b8c28a851f0a46149c92585010ac6041c2ac87790bae17540a284ab047e05e4329825b05aa0d3c21d8129054112ae38e85011cc202a4171851f0a2a00a401285270ac6041c3bc83570ab212cc0e28337087a0cbc50582c70c7a08ac1a7826d017e12ac17f84a705620bec548863485ff14042b1843d004a0224054832f00521c742568633014a0c5ca95887d03d21e5470d40a5895e029403a953b05fd12b635a84ad0b2f2d24ae1953b1f3912b607887c30f8e496c44d87f518b63072255c08914461ad46bd8c15174a13dc41741078aee3e7c997823f0ca61a2425540a9804a398419780290e2e140438e84ad0afa51744dc81070e06145429385970ac602249ea8a2301521ad460a8c7f174a2c4c6cc834f1662124419b8ab08b2f009404481070a021c5c256945d065e1c743a084bd876a4e3c35a8d46820f3984256857d137216dc280871728ba009419780290e3a1c0c9ea85150e82158c0448107069e124434483b5097a15ae564936d2bfd12f635a8d6b2b1a3f3c3488fcc876b2e544cd86b4820f00942808717095a517401493d50e06145429380a90ac610f40448275065e1c7408384a705620bec16fc0cb0f2a054e0a98bae81971ad407b95c72bc21f0a054c5010ac6005c0148357019615dc24882530cbe02a2083c5011cc21c0c28a8563087a) (q (ReplayFast.packedGroup 6 0x12e2c28313039e037a01ac043004a16e42e1803524560de201ac025023603d4021811f04a20d44ab880010086073c14d8161008616e414c855b023e00d400a8156806b0a6c0b082991092156c573803500c20f5c065804b05d100d601a806882af0a6414d803500d2010c2dc80350532212408f858505360fb40ab85032c660f4c271894682af022406582fb0097012c18a831b0a39046e02180250b72170c91580a397ca093c66840258086028c2df8299023600942bf80f5053606ac16382b707ca15cc4ca81568147028c36480430b7a1b1c14c829b004a1af4321857d123207840b883d70b76046c08f915503563f5c081863120fe42147a9417187520952051c0430b0a15fc2be88b70145036e20a8da68147046c01280f505360a6405183a301b60df42b981670a2a06ac0c340a380860a6c12385cb0b6e028c36640db8746036c2b9411ba6a6010c08d84770d961b0c3648a07004a010c14d82990afa05c405196290b8d05c648c948112ed046e2c2857f0afa22da034c17f1059009603482b900d212cc50380430e0a17e412886cd090a4e9c14d8069008617e412886cd090a02242598705048603d414c8849058e0adc012811b144618cc161831b0c95046e79c86b51f1a3e5c4a78f86804b090c02187050bf201a4127824905360944366848501120adc07a835905320b1c42482e30b3a009410d811b043211dc2428a0705360a6451182c3001e18ac67b9371165d046e80c90011466061480a4025831606f408d950302e24a2401290031e66200c0d7411ba40e3f848f1811b22ad06f682b8f4520a6046c81f418ba37a3ebc8dd9137023707b408d41718db6540c41392890f66203c3768203094a47e2034c0430e0a0d641718251049e090c07a829b053206ac0348171170639748668ff1219e0b1c15b82032066080485441718486047c02180f505360a6436485bf0c86337c4a58719114a00047eb863106ca01e4414411f86fe010a065c0cb0542286c58940cb862a0c6c5818d59089e359a05dc1ed21a1028e20580492abd01ae4d683590ae626fa02cc315063627c2021c29b05320c9402180a300b201ac34380bb01961b1c2fe80890389032e14c8223042e06f407a80cb0d7a093431481e72255032e14c821701ea0a6c08f824b000e3a1c06586c908720f6c51182e91f2a3ca420f8170823f0b7c044871908fe09dc36640bb837a03d414d82990372091c122824101761b1c364860f0f460564511808905d2047c7bf841f02e25864ad48823081105c61508b0a82b3140c16040bb8482090c1238299044606f407a829b2982056405d86cc82b315dc2fe8725144602247ef86b525d6279a035c059014631744c7817103ba31fc14d8acb18f60a645b1853109ea052466d92ed039622344478c7300de21742f8889b0a0617f49fa815918ee04bc0c58c7508fe01ac1eb83db18f20dc4271934f2c29077607a829b0e02530431b86c90f464d2417440598146016407a80af0001016602c86cb0d92028c02180f505360a6434380bb819614440444059808606f419282990176088c0ee81f700b21b340e2824304820d744f341c58446085c0de8a291f2607140f2912a80b30a6410b86c705b60d7416f824900b23e2a16fc2df225207947c842df83e6079c7b942db848609041ae82cb8596451c0f28fc2859707cc51d41dd8532088c10b829b011217f413b81dc85831cacaa388b684ef1c64209806083bb1b34123825106ba45ea065c2230196090444981f303ce3e02065c223042e06f431481f31f2502ee34380a380860a6405182c3063602ec9a981bd01ea0a6c14c86c90d96121404480c9048215ec0f9862881770a64161831b002e0a6c13a9353090a3da40078bdf15b6323c63285e116dd028e05d8043057214040de80a3140e03d414d82992d021c643658485144615ec7db824103b9028e280829b0532085c1119359144602247c9968104821b2c7c081e71fb5010e14c80430146032c4888299053603d413b82c10a02281c14d82992d02246436486c30d9612149a28a230ad624d213bc501122209dc242968084ef288c0448f628197028c02180f505360a64161831b001e005c50384b326a64f9c7b486c9090a0b2c46e84a71672032c5918277165d0b2e1658db3177230a44de8dd6859718ac4889106858703d41608017140e0a6c14c800f1bd62d3469c93e71ed237ec622833f05e1028e021829b0532046c05142c1a6be1b24a6040bb802e31746408713140e31d4259935327ce2d8c63c848518ee02ec63942b98d924d4a08dc501002e281c13a96810cb64f9c7b484850ed6046c0aacc81063632da08dc00f068e31cc63b8b6309762f4a051c0430a02281c07a829b05322444b4087190d921b0c36584851ec6441c88491051446003c161404385320a6c07a804301461a1c057811b0e0239d44dd94c10c6e1dac4aa86c90a0619d417d411b853231fc18c811b18cd02be14c8315063602bc637811bac963f5a057c70118b23134a5840a3931e000418a831b131a0dbc4d0404381ea0a6c14c83b50d0e010c09f80a30d8e02bc00f81b7037202040bc8927095a20a2057c0a30d7a1b1c021832505360a6415c80af05b62342057c3250086028c14c829b01ea0ed434386c70d9204fc09e80af0966046c15c818302f213540aa86bd0582) (ReplayFast.packedGroup 6 0x171c0ee80950566250c37291a1075227bc8aa89df08c20cc49fa8a23005218cc1a0846706360d8a233c0f5018654ac13e8ac688c303d4430445f81ea0b54165823f13be146c0ee846d122e1b941988860855f0094157445b81ea2e0a159c2fd0566163c10642af81ea18f411f89df0a360abc227c29b10c10abe07a863d047e17cc2fc809511ee277c28d81dd0e420abc2cd86192a6e2182222c54116d910960bc8860882f044c24043ef804a505a1f5c45d08b600aa1f4c03d012212521e9c10d04050ed67ea922507d50e8e20183ee872f487c2704223a09a41241119036868b102c0248978866302540b9953705a65692192d30718890b0603a8424854b420c62b40b380962d9a033c2c12221012e1e9804b0166019c00b8b751b4634bc6a2819d81ea000418c894881674b6c00b8b7507ba02cc067804b00ce368c19885a101ea00042f4815100e6022435a40cf91da1372033cb75002e012c01583dd0166019c5d98d2f082a1e5c06780f51882000401a83150bd225242d08b312119033e5ba80171a5e10541ee80f500020c5405a819d034a033a0cec01716ea4b6c1ee80b3009634bc07a80010bd200ac20a8315016a42343cb8067176614b4291851f0e2e1684039866502922b14976843d136a2ffc46493fc8097012c059cb75002e0f743828932809734bc025879916ea1e4c6a3801707ba4b6c293871700ce2ecc05984dd0e5635ec22f8ba5033a30540af8147068a06320cec45f09aa14b40ce81a3034a02fc9e985a1111e225c976807510aa1f3425f86b12c0502ce5ba804b002e0f740338bb301ea00043cc879306624b6c39e85770bca235447683b50b3a16dc6bd85e90746117c1a7902f174a270403c87e1026625243d384972229019e96d85150e2e0e5c152931a809703d400b8b7507ba4b6c059804b016a0d3c1b68949205e168422e806711da0c92033cb75002e4b6c28a8527030e0f740338325892e02242f482f30009019e96d85270a3e005c38b84dd0a060aec03381aa80972dd400b8331000234bc96d80b30a2a149c0c3851f0ca615dc1ee83a3076a0c94023857725b6005c5ba83dd06620e8c1da85270e2e074442884d500950c96088811313320c9435794b88097012c0d543b591da4cba059c33101660b1c1d140b3802e2dd400083dd06621c5c96d834f129205e481785a108ba0ed4b47849711da02ca1dad0c521761d441ae8d9e86630cc411c8017066203d400083b516ea0f4c1f4802b02a217a4843834f0bde40bc4a685a087d3005c19880f500020ed41b080350aee4b6c39e8b7507a60f741f4919f1a5e105418b87170f3217a42f38dc509ba0d3ca084415a11242521dac33104760ed21f4c5b311a90ed600b8b7507a64b6c2bb8611076a17bc32a8ddd205e5a3c66f844d05d10f4e38b93d886631c5c9ec92db0aee18445ba801706620f4a1f2c673106d0e8e96d85770c2234bc4ca801700022dd4697823f07460d741ed83e507d2350c6a387510e9e1e4c9ff8d450e0a250a1f4cb75063230541a2c3451a3d0f9643a820287b7276418c8a1687a713e41dac34f01ea2d9c69789ad081e15dc23380b10b420004101883d04ee17a451e8a4500e605421d7c0f523810e562a8883e872338944c98e5b1cce0874737437d9e3e34d476e868f1dc90dbe2bf8910861b088410d904085f70c3417d436584263e4a1a3d04704264132192c3251332088410d86a522bd0c9619286ad0e5d0c968e986a723250c4e8cb91db0d36478217dd62105f646d2186d6210442084c8c442fb84364592179cbab00e6489a161c2c32ad50b6e3a086e28597152c1c842c38b22088c10f919a8583451c0f1919e85730b4c24742a188b227120b6d4390ba602943454067a48e2584033893e803303d40b683510cce0064186429b812a15443719536850b0a1410f822122110a6649080de850b478410e912284ab1a4434b911e844b0094412421980b6017c134895304e1080e01293d484031d8c0a1876483ef0a0413f827283db0a14143827283bb06d40dc823e83970b2c23041c5932227ec110821d223506f644e8d8f08c635ca0abcb0f02ae2c242988af10966129c0a481c5037a2c1a0e2c4a715e2045c56541bd84e624142538b091a12140c2fe88cd0dee1c149c48b0b26ce11044af81cb00de5a620abc68704e6055cb258af882af0c641a740dd81ba554401640f981ea12aa014c0f902e22c8c0398bb0804b00a428a8c87004900a60ab80f50536009401481bd030e4cd40d541bd804a149c6434029858e00a20d7c0dd07d90656023892c81470894a6a846e80871cec371402981ea055c14d80a30356000414c8043004a19ecaea802917061b1c36486430b7a1c6441483d70ba204a20c5c17f25324bcc707417181f24dc42cf4157802e009208fc9550811032e6bf80c7181502be6b884451ae5028e99a8024806b0d740004025806a3da401240358d0e047c021829b053200d4364864319be022405188a50c62280c77f814d1449028e14d80af072a0ba201ac157006a009405180430bf200942c280f50e0a032c2e34157808616142bf857d09aa139c2fc811b916e1caa065c0cb06a24d5c1228307055a01244a840cb804a05842ad811f00860a6c14c9571019612840bf83bc8197010c2c082b3075d00d608d8043004a058401a824f032a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b8c8ed405381ea04047dc8053232e02a4074901b005e1984082914100d20664115826a833303d401781011f72014c8cb80a901d2406c082914100d2066414a406981ea12bc424863d00d206520ccc0f502023ee40299197015203a480d825b22e212540cc81052282578c3ff9291006e09f4144950527060b8c3b68358820b03d40808fb900a6465c05480e9203600bc023810503a215f4ae9410581ea00bc16491e3020a125401b8179069e554c82987bd18f212948e7410581ea04047dc8053232e02a4074901b04c20d7c8e240a9806e12bc343814d0151040607a81c32282068402d8053232e04048b88607005e010401b8661095e0414a1383a1078a476c18991cf0b460d8c1a183f10329070e01784af09bd068607a8053020200bc25781a109be45020d0c66103a609b2080c02f045603d402984af232e20f4017864527e502a600b8ada80d30fc40544037806e014e01784af01d500de07a8037203600bc257919700d23ee402980e9095a0f5411582c722e20adc82981b1011e334c8dd8031020101a607a802f008e465c33084af09be45040f591db09c2207201bc0f5005e00dc0348fb882033cf4406406981ea12bc034919701d7080c119406981ea07d40f491db1dc6450201bc02f095e0104ab0402f81ea441c075802f006e01a47dc805b01ea3c04782942723b6079c117406981ea07bc0f281c2806f03d47828f01095e03ac0178037047e024424a81a11f7207741f4806900b6465c8838447239e16c40e387fb110604041d083cf292a476a034c03d02f20ea40b9829b00d20c1492384c908d204020d0c0f504ea45040758037232e00bc88384af0066578c0d087ff048a1fcc25542d9aa6e0c1414d427581ea03ac01b8257047d068607a8037232e00bc88395e325e2068201bc0f5220e00dc7dc8033005e03ac257824b228252943ff87f3034212ac122c40b007f0124496403781ea00bc0759107095e00fc1019053006e092c122914122e20f3416c87f1249a476a017c0f501d600bc0f1c2071f71070e8cb824b228100be07a81e3005e465c0759107049645040e1824522e1070e0f28033079a1fc40e141e381ea00bc2719196805f03d48ea91070cc212bc13a80ef0d4207bc01786d115ad00be07a80eb04ea08fc26380f5220e07bc8ea80ef006600bc1d083a7239e16dc02484a3071103ae07a9107203603ac8cb823f03c63ee401981ef0832475420f86a10602503c40d881724d622042b6946c860303d48cb91d50d42406c07480950cc23c04782839b228200bc98783ad074e18048ed91cf041a12f4208840506010e6e07a919723aa406c20f80e90cc212bc7808f0515a210e421b839b0a26148c29283bd239e537420e91da89574dcc8e7441981ea406c07581e31f72441c20c80f501d6465c80d81e31f7212bc11f8345239e10748ed80e9220e07bc34f8ad70e4a0aba20cc0f5232e07bc0d087f310321a7ca0741a181ea33d40e391db0342473a0f1c0f501d6465c883841909ce13d4028805f2282078ca4287ff0fe612ac0e391cf034250348ed44ab81ea00f411f8095095e12ac9f144f589ce106407586611009139e07586610da6106607a803d01d6465c80d8661095e10648ea80ed083e1a8459a924508720e6c041441981ea03ac8cb901b220e12bc20c914100ae078ca4287ff0fe6139c0e391cf078a0222273c0f5220e03ac8cb914103c6406c11f84af068a1be48e74419895e4f72075c0f52036441c7808f0501d63ee420c822722e2334c406929f09ce475427a822f845e450227ac0f52922079c16c91da89cf03d40758fb908321a7407a901b083e089c8b88cd31026221430386690b9e3a1c8a0441981ea03ac1e98fb881d701bc07a901b220e3ee420c80eb23aa138c113917119a620349358cf523b606843ab91ce89c712bc101441981ea406c88384af094e009410180f5000212bc1ea8053035a089c1a79171011e5ab46698419083e20348ea926b092233d427f889123b605e40d090531dce1e8446e44e18c7a08aa25fc4190d1512f607a9574897716d42a744af81ea12540d48000895b03d40fa81ef23b618f488344a381ea48a4000449581ea42ca240c0f50fca00020b8c0f5011205c47dc410180b60404a90447f88da39b2107c0f51c322694107447781ea127c4d281b90c1e166a237c0f522b6084c435411daa6e28ba07fc0250b1a19dc48d811c8173135c30480ff00fe02e2011c54b0ad205cc011446d81ea182c7514467821628ba22fc1ab145d109607a887320150e0607a90b086c71734a2885ec85730d8c07a876316ce1c5c059877d04ba03d43b18b670e2e1df4000842505f61d3c22f83411b3e368c15c84b31766168414080f5047e212431e82c713321a8c1c0445f81ea1d8c4e8442581ea1d8c3818b6686c703d4000876301660f745b385150a3e148c29380cf0ef21d04329834106c64f5407a80b10222045407e8187086e0b1c507436381ea08fc17d863d0e9e07046d1434181ea000418a8414857303d43b18b67057202ca198c0f510f10ae607a87790ab2097412886810d1228fc0588e0f10f10ace012823e855f0acc10182af0dad0ace10180f5055e08fc28d89df068a171c15985010a061b3c04a89530cee059c33e88f705710ace07a842501ea08fc28d845f002a0b5416582af068a) (q (ReplayFast.packedGroup 6 0x23b42c845978b06163415c8597057202cc1ee89490b2217dc4af825d25c20adc11f45978bf625242c8d02f0bd2168424b81f90112280c4058bae8b0b1ca42c2458d8b061ca4343874f0ea2433c2c2cddd0b660ec41a745838e2e137498d86650bd21a1c2c1802b05622ecc29681490b0a2ffc3cb811725da2d24058902e8b0b14b46d18d790e9e1ddcb1890cb0fb60e9469b45838bd2160c14e85850f2614b46bd8ccd174916163438d771b3e179c3a790ca8b07139c3ca8799178e371403c85e7213e3fa47ab409b8876026a2bdc293054515de0b789b28adb3f143a8828e81eb23fc198408b8ada022a046c0f501190e4607a8390844703d411142fb81ea0bea165c0f50595022e07a808a8adb03d42e2403581ea00d22b5c0f51ce90b0e07a82c283bb03d40ee42ff81ea0bfa064c0f50191154607a8a448a9f03d42cc454181ea277a142c0f50509041e07a81068a6303d4aed420181ea0802052c0f50149149607a89ae8a3b03d451f444981ea112228dc0f50d69146607a87c08a2f03d44f742a381ea0a8a289c0f51201144607a87c489eb03d442c41c581ea0712153c0f5054d139e07a88b287f703d41fd428d81ea0a32271c0f522b50b8607a82e089bf03d44ae44c981ea26ea061c0f501850f2607a83c8898f03d4a9544bf81ea23aa25ec0f515d912be07a95dc895b03d4abb44ab81ea54b2251c0f51c31125607a851a88d303d47ba445181ea516a227c0f52341111e07a8516886f03d49f4443181ea4f1220fc0f525a1107607a8852883303d486a43e981ea3bea1eac0f520290f3e07a8fb2879b03d48c843a381ea42b21cdc0f523950e2607a8ef486cb03d480b436381ea47421afc0f523ad0d1e07a9198868703d47dd432d81ea4772195c0f51d2108fe07a823e862703d4824430d81ea3b32184c0f5231d0c1e07a8fa6860303d473742d381ea388215ac0f51c45061e07a8186856703d471d429581ea462a147c0f51f6109d607a91d284cf03d48ca426581ea466a129c0f5225908be07a90ec840b03d48c941ed81ea44f20f5c0f5220507a607a8f7683c703d484b41d381ea3d420e1c0f51f35068607a9018833303d47fc419581ea0c1a0b8c0f522d905b607a8f88827303d4796410581ea08fc4ef851b089d03b607a80ed0006410c10a9048820304041b28fa28203086c1108f8481db0c341a340a386de2652000c0a90c9a18ec051834f0a8e103c05880a7016e03d49af870101a60c9c3b2851f040620f4475800108be28bc0bc805712aa248429d80890b06291418a812881d703d48e99181042e4462066c7370eb22792054c0f52981028e07a86470565023e07a90ae80f7103c203802280d3029c05b89c880c703d4207823e80af06ec16a405388a21ec2028c0f5061100de08783a8805f1cf438d400b802e14fc93b84a71ed2281c139800f16462cbc561814709664f9c46e8b3906e61bd456d400981ea002a001c0f500064784017867b001200bc01b8686805f03d425780510d0e005c004802f238a028c2ae80e30006478402b81f7232e091c029405781ea12bc0288687002e002401791c50146059c1958290805f0144343801706b203d425786870012005c139855d01c614fc017800323c23c0478282e302ce48e4128826704c609748cb901b228245c413f81fb00ae023c4068811253e1efca4580cd0b9212fa028c0f500a21a1a017c0f50d0e1574004800323c212bc017801701c607b48cb8251238a018c05181a715bd018e07a800323c21a1c2ae8009005e005c07184af03da465c123825100a70cb4148402f81ea00bc3438009006f12bc139800f0a7e49dc0b88b22805f000c33d91e0801303d400080f5005e00248cb800323c212bc29f8037203603a47dc90b3007a05e4029868d0d7e281c93b91db0f0a4e9404191cf00be168c15a914080a703d40298009232e00dc80d90b302e600bc2b080e91f7200f429f800323c212bc7808f0500c601a4041849100ba1dd4169406981ea14fc01b901b005e00248cb90b30ac205cc0298063034e03a47dc800323c23c0478283cf08fa476c10286b10ef247141af8c13018e363a031c0f50012465c0748fb9007a00bc00191e1095e3c04782923f02da17242ee85db23b6450402e87d503d61ac4041880707420f1444191cf0b4617b2029c0f50a7e00248cb8037203642cc01780e91f72561c9a1403781ea00dc028c1a7216500de07a802f00064784218853f0012465c0ee84af1e023c141329141012252041d184c900a23ee40f490b30ac205cca9b80630bb61dd4370923f1d621a3435f859d2a1a476a017c0f50012465c8ea80ed01de078c80d400981ea00bc7dc800323c2091c8b88009228212bc075910703ca080c12992d9203500be07a849500124504257820301ea0004257802f011205fc919402f81ea08cc883800323c2091c8b884af04a6406c04480f5079e0f148ed88ab239d002607a8003049a4782001c4af000602a410180f5232e000c02991d5005e198425780ed01de09f4023901b1f7242cc048819500b61914368800d034e04e49b5400381ea014c8ea8037005e08cc115919722e21a84001901b01da520a001c0f5005e011c25780032ac23ee2001c0f5005e08cc8cb822b22e2014c8ea86a1006e03bc9fd828f0006002440d88170f720f3403d9141075a) (ReplayFast.packedGroup 6 0x1a1c21080048167033c62f8c5d1fca033c0598c631316038646b8004819f317400b8c65001e49d2059cc5d17c6347462f8c5d001e005c632400d89822eda002c0cf000a00345b380b301620732067c00d16ce033c0a0800507ba029c070870507621bdc0a2858713610516382820d1222116a0a0c00d052e2d9a070c00d13a1033e1a78004801b0014431800501524f243268547016e074427a8000800b1a1c0068005019e0384015878f0a06051418a814f028235a20a7c717273a267c3f64145819e0384015878f000a00342a58c590a0629ec0a240e181c2033c3c88799000a003434385150e6a1cec5418d6d0a060c540a240e19d560032067c00d18b20384006854b000a12c4297814f02a202a4380884b0a5659a406788c10b5e11a466f89a9087a01bc0bd878d158a0ac20bdc52f158a2e9a0a8c0e1029e0014281800d0a9605120a7c35314210386006854b000a053c0a8817b1742360c0d2844d01c21aa4015800d03ee12dc6ca83d11a3613c43cd417b82a200142818a0d001a152c0bd80a9096e23f43f18719019e4e020bdc1610a96061c022855b0a0608044a4836d0dfa1bfc3799389124221a4170853b146e17dc9c04151800a00342a5814f1742304400280e10056283400681411a8655a40548701096e212c2958d9507a225641ac860b118209ec5988cdf132a138c08a8272829f140c50681458e020802070c00d01c2152c39a8fab141a237a070c00d0a961cd47d587ed0b7628343be846d1169026e2ac828b0efa4a6445a4005800a3164006406b8f321e446e5400580d607e424b86a907a20224002868680d701ac4a4400590160ba400281510f320bca035c00d0d0e0504070803501521c0425b817b0cae212c289852b11823f641e885bf013248ac0a2820317ce04341ac85bf10963f640e5824b049a10ec04d829300d505160cb88c081c30504006868701521c0425b817b0cae212c29588c11fb20f442df922b028a12c4070814f032f065c0ce88990b1611420cecf5d03c2162c008801b003a153c9f1898703e607d41ac857321dd065e0448d2b17ce010c0c0c3590ae611ba0a7c20317ce0d642b991e7221a07cc1e98fbe828b00ac6c192e71aee2e84150827b0bce01e48f991a527de3f2a0a0d3c9001903866108373045a1e346be40cf886e1c942fb802791823eaa006d02f004e0fac2d08b67001a033c22c844108a61e5cb2c95df17fd033e006902f004e0fac2d08b670056110c22a87951be6577c6e2400da05e009c1f585a116ce0034150844308b2577c6c6402796ce02cc1ab89d1004e40bc5b380e100561e541688c3d028e0f7420a87f502be12cc3f392bb028a1bdc38280cf1be63a8439692d4819f1c1437b819d16ce0f740a088c3032e033a0a2cb67033a1c5c0c0872a81c302cc19b86870a5e1e642c1879f19b6222c92d94fd13a21052013c02713a2351c6cf8b6701660cdc2598bb306ae2e946cf8c1502be053a013c9d1033a03840a2802683032d9c0ce8ddd16ce1c9414b82b901660d5c4a481aa804f2d9c0ce8ddd205e0f749cd829d11da1c9415c8181287e0d04015800d17fe009c5d984e706e608cc8d1434196ce06746ee902f068211943cc8795077e4aea1a0d1f50d2247da013cb67033a37748178687005600345ff8bb3004e0dcc7209115119e47da14ecb670e2e4eb42f4819d1bba40bc14e802b001a14bc1a082b10cca25249de85a0853b0a74351869123f90a76900869723f5079e12e823e833b2d9cb25850309a22d9c0ce81e703f2500c14941418e0a1bdc461939b0a4605020f3c50309fa05ec0ce8b670e2e40bc0598687053a10bc74c85bf0b661c142f4848307061d3c88e91ff03e2079c8d6824922a1120e88a91f303e2079c8d1824922990a7628184fd02f6067481786870ea20e0c14e82d10e5217a433291f30d4600ac08b8bfe853b140c27e817b033a40bc343875107064304275800d09060a72217c50309fa05ec0ce902f0d0e47d41c1874f0e4e480a1c1c4fd0a06270495d8373085d05ee02793af070605ec1c282d50b022c9a241c0b3066e1a8c3118d9f1a8e2e946bd93d31116223c92d885529fa0edc60a8075034a1682232d2e70f2627020ced68f033a065a217cdc50f322ffa168d08d178d06765b385030d1212320cbcb6701664e6c0cb84d108ca035c6d7419796ce4e6c29385151bba027c4a4811502260ae416d82d1030d033e5b380b307ba124c24b819727360e4c28a8527019e22fc6d7414596ce377405983dd001a051424984970726065c9cd88ed1b5e093c0e0419796ce1c5c05983dd0cfe1a0c45b872b0bf60a5c2cd81ab032e127c2174145801a17a45b38ddd022a252408993b12ae503865b380b306ae2d9c343800d0f26350c18c8ddd0ea21d3c3a9874b205e30440af894918222e845b383dd0b4206ac24190cf028a3632006c00d01c227446a240e1833a368a006c5090cc200346c7802b16ce02cc19b85a1126e0382284c00d1b1e1a1c6d1802b16ce1c5c0598337275a351418c84b3053a25242d0947b01c30d5c609400d9b462d9c38b86870b0a4eb46a2831912921a1c5b3858509660a749cd85270a4614546d1874f01660034a30802b0a1203840c345858d122d9a2c1c1510f2642345d24297852e16142c1429785720d3c15c858d0b060f742cb82970e06))) (q (ReplayFast.packedGroup 6 0x94432b84390af503865d28319171900ae0b4816a8017002c9e4802a819f0eac01a400b801631640154029802e0382005c14d00162c1413980cf0055002e0a2814d160a129c13987fd0fd2226c4978147001600ac280804d11ba13c40ad8701015214ac56d80290846050a0a2c14d1ed22b0a015c02b031a055c1508017028a1e5c57f402b831a005c38b83fb02ce00149d6815100550636148815680570a740158545131206aa015c15705421e543cb82910e2e005c0a28aff123a00ac34394ff032e4eb446c831b069e0f1c9d283e503190a7614e815784e6005c0ab82a0853b0a4400b82a1058a0a741aa829185421e2c3cb829100162d1a162c79705430a8426642b986a22432150c2a115820d5c02542a18e2e0a847388b028543005c5a28af7162606240d584a7249204bc3438005062a321c1a780b506da14542939512853b051457f415782ae001214bc4ff00690846919803483ef0d5c48641cd804a3b420decb0900ea2e6a0bec5510a9e05f4108816c80ff104c012884900fe059c082405980b20f6a03fc0b1109201fc209840b055e170401282af0dba077411f809511ee3ac42f986d080ff104c0de807f0a82080c0de81cd00ff126c03f9284839b104c2a081110a4906f6202841101a614a20c9c53f0009050601a802900ee0532035c1f700a30f5c01ac051006a005c0a0819300d6372c15c82a1140e36cc0de8d511472014440f850127ce06a43b582971646130c6e6419385720a840a08192837b014401a81bd00d6050400b8dca837b06f40a08051140e4f5c6d9881f27ce069c0d48297183e2c8c178833f1a4906f6028803500d605040de80ad1b9506f60de81cd129205040288a070016005c9f38c1f1b660a5c6928029067e1c7a0e6c141039a005c5d841bd80a23da401a406b80a200d400b814100a201ac15081bd1cd20b120dec14105a22c8c174812f00a22ec40de8d51053a37346238dc12696323a168c14100d60b4415042e980a2050403582a1176206f4692833f14721a343ca8dcd009a370427886eb279235420dec14100d606f415042d1853a2e246e6406b8d1a01ac02842c58f2a373214ec79500a105060a0829d00a215e401a429d80a21e2c01a878f001e37220a0c14100a20a74150800f1cd21e3c028878b1b910a763c880508283014414e8051058a05041688c1a858b014417482c50eda01443c580050f221e3c14f8a311b92038c0268dbd2696322a174c05105a3003c01a42c58f1e353215cc0510aba00d214fc00f05610a760d38034839b00d402841bd802e064e7b48c1e82831e3c02840af8aaa18e2028c0af000a27f40288d75032612f46bd4051832635ec05782a113fa14b4276800502822c1c028855f111e2e6444d81bc8283064c6bd82b90281014614f80510a0d064e0c98d7d015e1e241504193815e001499a81418282064c9eb829c832702bc31893c9028334ec0578141160e30241508d15270e1fa444d84b305de064c5cc414198120b146be80af054227f41688d7505de126429680052ca607342a5843d0ed60c9c05487010abe2e6426987290d7605042b98511111e051c57542d1815e27f431884bd00090b1660480af13fa1a1c002871711ae11ec2598d7b052e1d2c1628e711a750b166ba80af0542057c18c87d7249e35c215cc9fd11f90a7600280af8a0202bc45e8b06815f2e642598d7509e202bc3ec81bd9a2a064e8138c72815f06f40c980af002e35f414b8f690a1e30220dec017053a4f9c0de429d802e35f414e87131a290a767b48c091cd234ec0af81931ae22e6400b8d7d26f21f9c2a9873313fa0d249f38d79009a35d4a8c83df09e2126474a8b0709961fbc47387e9028e1dcc42786610d3e0e34556843a8327005c0c98a07037b19246bc4193832611ac9af41938326005c6be41939ed230245038d7914c22c1c5cc8297037a051c06381931a7614fc3c383271af50a6618c8002831b08f42e3414f86a212bc1a8816709be0ab405a836d053100d61508687000a00d40a7829d05421a1c002803506aa053e99a8791057100d61508791006a1e5c0028687029e063415cd653084235420c6c2b91a9e307451a831502be12cc5d78dbf028e063421e834f086636c4220829685731bec18a89dd11ad053e0a7829c85430a846a5829d0542592c6a542a19aee0a840a28dc485430a846e38a2d01c10a866bb876d0d0e00142108630814302d4050429da79218c214bcd73052e36d400b8dbb001e1e3c6db42979ae61e5c6dc855d144e35cc002879111ae36ea149d497139a525c599427b8a7a14049af870114aa0804248426d8292316a116d0a5058a40b20fcc20503860e9c1e641f7897e11441d6854f011907d64ca823e83bf0e740ef85e2810f07d401e808683eb08c4a91826c839b00942a58448837f22844d9419d82ce10720cbd5d502f734240a8c6730cde22da0a7d3d70009051618b868681ab03544344141828a05045c48c59029e23f44ea89ca829f2fd43c88bfa828b05044e188fd17e505060a081451712346a0a2d3c902822e2434380050842343a0a0c141028a1e449e48c591a2505160a093c91a1905060a2814105c606242b9815f0aba00143c889c3097a34642b5876b170a345c2818147037e34520a2c55d0a961a1c00285430df6547c18a89c3118d0506690855d019f) (q (ReplayFast.packedGroup 6 0xc1441e844f077a088c25584a50e9e34b203ec01700c2145c00480d3047e150414d820b0156077438288b70dee01f42fb8a2302820c6c222407d851a140428b823f03ba4d4c1128345107a12acb4c80ce80c3034c11f85410536082c05581dd007a140403087050f46251a030c3a902e605e406982d5059e0b6403e840500c102ae05c84b3015502e60858460815708fc04a81dd017227fc47080ab0162039408282ad05aa4e2406140e5806a041428b81dd0172238411f809513fe0ab416a84610e4a044c14683ad038902e605580b1003a118408581130012145c0e284b301ca00d49d283a70956088405c40e5847e02540ee87cf0a065492061c09f13fe06fc16a8725286502e6255821d222d02be0a18213044245fa049cf8f043602464c291f4811b0444101407d881a100c16c81868013002410180090222045493086868067063401a4031822a080a004c009006616f4209803f00fa0024019803106f501fe1ec803480671a1c0048033012201fc2d9808d0b7616fc2f7846d2436027c073855d0aaa4944ab2832f08f200d4071868b029a05a40a28edb0d3626b42284091890200ca03fc0b102a100ce019807da6a61a1a023c091140e4f9c7b4891901c900ce00580090066011c0578169079a00d40188009008e099c11781c30186103c27c846d1cda16ec132807d27c60114426831280fb002420784f908da39b42dd82650e92002c04883c902f225b41894047881e16cc362803f9cda11b427c40338012103c02385bf27c6034c01986c51cda02e404940338012034c207804727c616fc00580af02d20c3401a809300631214343400980fa01fc004863d02d200d4018803f041a00240198919122215f40f0407f9092002203ec0090c7a00c4106800b015e09142058345084a03a40cd40338066002403e807f1092099c129800304e606141e6407f8c7a002203ec00304e60024018820d001603a421282450c7a02ba019c0090062083400583452c520fc431e80af020d0026106800b0006145c11f8009050209e410f80e90332097c142860304ae106402a937b04b61dc422740098a2e12542a08031041a002c004807d0bb201fc019807707ce00d439083ba80ff083411f800902da0c4c03e8031068a0f3428b800b00060f2c01a80750e460abc16582c3098e3bcc42d8e64806708342a08495047e00240b6831300fa145c117803300620d140058ee700fe1fdc3fc87d325be072409c82952d3a01d407741398bb2002c25d861905b204e20e4c313079a000c15782cb0586131c42d83b882db002c0bc813984ae0f22077c003045e16ac01983cd00fe1fe496f837507e22464a6e407f800657b4117407d800608fc0048259068e00c41068345045e16ac28b803302d20a340618f8280e3010ca8440098062083411f834500e200d40b4851704a60154004800b000601f40bc83c904be096c09c407d801600d403a8313045e00cc11f80032bde1fc43fb92a10fa604ecb4e84c7052a16d436f8311294a0d1a038c51704a601540048003045e16ac0198031041a08fc1a283cd012a0e8403893e3008a0c4c03f82cd06ee0b0caf787f10ff24a8494987bb057601f414a8131020a0b8c155857503b101fe001822f0b5600cc96f87f9039101c6018803f88fa1a1a018c20d0016146401f807102f2000c03f8517047e03bc12f8313045e0d1c12b80310b5600241298f0b294901fe31e8849011901c60e980ef03c500fe01f83a1041a002c28c8003040a4af40e28279042a05c412f835f04ae07b4af188071106106c31e8274807f08340058519000600d413e803f04f2085403f92bd02e201c412f835f04ae096c30181ed108a0eba03fc003041a00fc10a800b04f209f428c80ef08960b4c15a8517033605b40e9825f0686095c12d860303d20a3c9b488bb253e1a5416b83070c7a0b64202808c807f002c13e851903f2070c01f807500fe0ac213ec28108c60812106c20d11961a1a139c1c3042a05b2106c6870226207a0ded34d009d0536169838907560fa209cc3470612180c348884481f3034c76d40af850209f4073808d0272284407c82d3056a02bc206840f0006145c10a816d029a1a1c15c847d265a304c1588035034326f46c7414d812a05341ca40af85a6066c05786868337000c28b82152c5205b2057c4f908da02bc73689ad0b7e05f209cc27d01ce023407c8687079e281c9f384851ed2246401a9481079204e418180cb27160dcc0638d8a81f30a0407c86870336068442b803500ea0ac20d0c0e7123224b429f8045056202f403a9481033f561c01a419b81f21a1c074828104fa023421e83c905660f540d08561075600d442b880907b236146c7838d2b3e0f840d388670562304c42e842b205235140578da281f303a413e80e7011a03e448c868727ce12147b480350d66520403a81bd07aa0dcc5cf4169838605a4133419785921c3a0c6c4ff2d0105de26b849b2c0903d607a8a2e8057006c048802a82d711fc4a4416987560f320b2c2030471055e2de841302a3252423f85ee811f023c1d183a5070105360b2816706de08320a2c34306c60eac1964143879a16548d3408d87ae023401a40fd9cce0c041108e7e81ab027c05580d5037206d44a48a2f02c215140dc81b5016202ac4a4819b021a045407e817709aa13940cf9525004a) (ReplayFast.packedGroup 6 0x1b3a009c03d00be004c008883900820074002802504b2097c12e8677116e3f5c91583791d6e019c3778fe680bf010400e8011000a0094032806b0f460ed403188b71fae1cac281805f0cfa00441a78949114a002c149848f1015017e0028011003a0104012806500d6018c7eb83b50f4622dc3958503006a01e425980970daa1b3c471843d114a4e94081805f0476021c7ce81f11ecd018e0028025002201940028011003a19dc47188a5004a1b5421e80410b12089430e806b0f46077c1da86870966025c05a89490fc6028400584a100c600d4081808310ee01d43a78f9d06c2367a031c0d30a0605644a3968c807b010400e8011000a009471b8063114a00f401a850300ca01ac47c87a30cee077c96e889f02b212249a293892d1901ae2c784fb0449019611e8333047d018e71b802511c64aa43388677047e08f447c403d807a0e840088e3705c60014012868707e212cc9d2810300c6367c19084e71062053c84d915d234649f40fd81092019018e2598097007a1a1c030c75100d5010653b8a0d0f1629ea01ec01d00220014012843d0dae1b5427d92a9066619dc33e88f914a6229200ec011000a00942f285fd006a007445284b3012e4e94081803d0082017c22b803680bf00d434387e108e604bc374874f1b3e139c7ce91a3268608b2020c4ef0a66114c9d183b6807b00147eb85fd006a004403b80379292002a00ec34f0023001400e81b9007a183c008809b13290046020801d007a183c0dc8005004a01847eb80370022006c20088f90c86018c36a806500be105c48c406b8e9e21da032c0050daa25a42a64063807a007401b801b080206e40028fd70082009412c825f04ba019201bc01d007a183c0dc800500c23f5c020802503c200dc36a825f04ba01944ca4037800a00940208061003a00f430781e10a9a2654002801d037200f430788f90c8600da030c03d000a009433b861701f5010600e803d0c1e06e40028025002612e42df88f90f4619dc0ef80a4807b00740dc8005004a006403680130c2a097c12e8677041201f40308041002220ea00ec005004a007411f8687109224442e182fb058e12d40768097094a02ba00ec8ff000a009400e84b30fc60214055803d00c602c413b806a807b102404c8cdf135200f44b440ab800a009401a8fd7076a01e40be8467011102160028025003a16cc2fe86b9081200d47eb80b70162002c03b808502f9028e43b803480db001401280190d9e004c105807c802701b4270801280db028c11e4013836a001401280ab0f46004c367822504be097437b85af245601b415b81a30a4e1b9a009c9e100262902036c005036a02ac3d1889f012e0ed47eb80250d9e1b5c112825904be097437b922b0e560b1c15b85730eba140c01a807900da22bc2b68fbf1f520da479f82f911a501b6036934313d502ae2c7860f04490106002820b00fa38dc02080a5002207442df85c30d9e48ac2d782590e2101f60da85b900f902961048e37041606d400280610afa162433b82250daa103c4794061836a22dc47c82c7056e48ac0e785768083082471b820b036a01043af86450afa170c030922b058e05bc01682b70259026e2d9807d8be623e2032c0050d0e09a4138820b1c6e19dc33e801911f21aec35c864319be109c4528035087e114c2b8831b1be50186002801f1c6e23e432282c70b7e1b5c15b8119083e56e200ec23f0c161834052858f0b26161c0308837003a536c05c80a1094201f40c98528803b01844a485930b0e163c11f863f106e11b42bf806502ea060c04d80ab094200742ad929a815702ac03281790306164c2c3858f047e018431f894902ea02d41b688370c16183405280dd046e124c73c40ab847e18343058065030605d426781790acd026e2c780ab00ca05e42c98587047e018431f8949016a0db441b860d014a09bc4348359002e002c6e78a1280cb019411f853f00c2161c2c9858f019d019603080b50b2608fc055860b0c1a02942bf80c302e6037c2aa80bd2a6e12840728065013609aa072c26f0137026c1ac40df80c2164c2c3858f047e033e41b8004803b007425094810aae4a6a061c0610b26161c2c7823f106e061c0b18161000a018405a80ab014a033c03280c304d5033e05580a504de030e00b835880c308fc305860d0b0e15fc03040b9807a536c45040ab817202ac51740b9847e161c2c9858f106e064c2c38593047e02ac0b3857f033a0b8c305860d014a180419484cf057e049c05080d30c26536c4c987e3046a07f4406926b1c26030c72d40ab82ce08fc2c785930b0e05fc05c883700fa059c0bf80b90b0e164c2c7823f106e183430584cf01560b8c23680a50c0254dc96784a1046a1f8c05081fd29b62034407926b106a033c3ab80c31c4d033e746831d0655030e437875703de276a05cc23f0c1618342c3857f08ee128c29440ab847e182c2c3857f0a920d3c20980630162083c0c3847709464c0203ec5550009018623b84a30239006611f809505fe0414055806100fa0d4400c80ab00c2001415d82ae803302ac03080190a2e002c21883b500e63f5a00cc061015608fc04a81dd007a04140b3807d12420d4400c80df024a0c14096407d83561182030c461047e025417f8061001205cc2a080d3047e0a6c0bc81a70a7e02ac00b84b300fa0abc16182d505fa)))) (q (q (ReplayFast.packedGroup 6 0x13c40a396370fbe1f249a9843d01ed00c600282b1005213c46098c7d00623694158855d01c614fc9a99587087a363c28787d9204e2bd2018c0311b0a00846d180050aba038c07380290562304c63e80730a6a369401a9397136e2bd43bb83b30fb61fa442f85f1241e275c285874d07f100c60028c1300be00d4158855d01c6342c0d04029805212cc6cb4029804212cc96b8e04804300a4010801101c500862a5802114220014018832e805300845088029007a0ac40a38043004228442a580051d561cb439d8d4516ee057ca7e87e7009a365c0228d851d42363cac38c5b00690116000834e80871f6457a801324b6008401e8da506960ac4a7e93c91a8901061cc9656804300f49e4801300822ddc1ac8021000a157407180e7009a357c29e800110c609ec6a99587006a12b4094808927ed008600282b115ea01042ae80e301ce00043fe87e9113609b401a802110ae09ea020c0050aba038c15889ed096e299c9a5899c807f01cc410403191be00c201ec00512f600f4000864e807b00147348b7712f6310c002804d186a304c3c880e30a02207c9a9854b00021c044318201268630941ac80b5006a2d3c1c293f6806300041768542805f20349358756805b00d4243800a8057121401a402388fa00d200ac9990006099c10a849c800302a400a8031004600bc3a4800103721d1404a89ad0c1e193420984070086059c015802d13b6034c46d8edb0bb2174c51b827105fa399c76581791c9e253c3928ee8805b005401880010e8a191c018883c8057005401880010e8a191c41e80150062000404a89ad02ce1d14203802f0086133c209840f004603e40bb802d0069000601588ff000100b6290851f1da63b641d2842c805700c438c8015808e008c01780152a1208fc04a8042802b0014023803d001200c4011802f008213d40008919002a195c01f85bb065e060405e81a715e6011426a802b00590106002803d005e1cec7d585bb0081011e47f80a8808301ec01f403d804600bc01e81dd2a1229a439c873b0e6e07d42e1863d044900f600286370c82191c018865b008e047c7b48e690c6e19044d680fe806300c4011803d066200bc02c803d807a002423680b1008239b42de85b311fe008c02b803503b601ac10e806480af00f401180b100c6221c200804324fe23fca05805680cb3d241d59064807b221c031840124fe010c23680b1008239b42de85b311fe008c0878391013a00f401a808f00ca01ac1d2909b043a4192035d069043a427a032d067043a4272031c8ff004628ba02bc09d072101069618004806306a40024023806202540208023081e0bfa011c0410062025402182ff080e008c00240418062025417f8031039a15bc4d6403180ae00c41018025021a02c4020846d025605ac0ab85bf00d5010610180b1021a00c402b82a300c60104032406b801203ac1eb80351f1e085c1524041808200d494380930011019e503800480cb46048fd821b04e9018e94182a280bf215c0024059812a01c201ec0d708ea00f202bc005087a4d7a025c3150011010694181bd07ad00f61c9802f248a10d43e585230b763eaa017c53d0009007e2388034803b003c0024013802e0012008c55d0009001e27b85df0951001600393c9000e02a40028007135a19043d48011004a1a1c488801d18b20602008c007000a0dfc52a80a90ad61c0410186370022196c4ca8919002a244422f852b0ed6033426a8179027e00ac4ff4011a792001e0088005005e001c9a2801f00c9001e01e802f000a004425980130bfa137416483ef02ca1f8c44c80071351004e01e802f00160014008804b0e2e00d403b801302ca23fc02085f90be61c9402c806700ae05e44f4404191fe05940028899000e098c36a840f00c5004e00280110082004c0da82b715c20f1c1f74013805e002c01e803500ee010428d800500220abc1a7805f0026291c53b89d3022e255a033c1b704c6257a02fc00507de0042020c00500221c941f7403d800a00f4012805e807b0014008802f0d0e00f403280b3001612cc16488ff1e1a00d4020851b195e2db4654852d21b1017e0028011005e1a1c01e80650026017a032c7170ab202249a2850302f60a2c02e403d87f600f202fc005002219ec0178005002212cc02587170d9e1b543f1840f00be001c4d48063891e09848d8405f800a1b3c36a840f00221c5c9d689ad27361cfc39e802f02b20104247817d066620dc1cc88b080b31ae4484403d807a263a020c035005e002c03a815321ee288a017c0050d0e004404f802500822524643802f0cf60b6c1e386d5022603d2020c3fb00b2252201ec98d062e268200ec1a501a9004e01783c680230ed401e801300be00740088005004a0e5c031806b0f46227c04b80410b1219dc31682250daa238c0ac86e90c3a10f405188a48083004c00e800500be00f41cb8063002201ac3d1889f012e14b40a488b70e56140c01a92ed0016493c02088a480c7004c00e8011000a009411e870506661c2c2a686d71fae2294087894d0015017e1148791265100f601e839680833f5c1cb80130022253401b403d800a3f5c0db8013003a0044012803d006a140c1a788a5129a002c279848909f6219433b811a807b004c25980970a5a3f5c0a4801125da045c005924f1149004e002805f003a004401280130462) (q (ReplayFast.packedGroup 6 0x542c5dc80b91735017e0048061000a14fc0108f6900be01b46058c27003a02bc614406d89de024c22583730e8e4ecc03a86e900da2d6a02fc0d302f2001429f802100923a2c0308f6900ee007461c80af186d0126004804900be0e1c2e0959a80ef034c0bc80050a7e00847b48c0f014a48a2030c00901a605e4002853f00423da406e809300ee01d427b80a700c2303460587470a6e303cac9933280c3002405380050a7e0084049807700ea3da406e8061019635fca85844b06d60e3c3e1850b0c41018604980050a7e008403b8075013e001429f80210126115c053807700ea034c0bc80dd25ee039c7458d8b06e602b403083ce815b026c04940a78012001429f8021012601dc03a802501a605e47b480dd003a004c05389bd1bae026c049807501ba26f497b80e71d1637bc1b98f9d0506328a053c00901ba30a4618874725ee30e4052c0e71d15027644d8a5880ef034c0bc80050a7e00847b480dd0126027400e8077002600245dc8b5d177a027e9da930d272502760048b9b16a62e7429b93b510ce2174ad1837106e63a2c5cf40778126001429f8021000a005c002807700ea4dc405c8b6281270014055809301ad0026004935300090056346801481331a3404e4021819e0082049c0930041007600e8020801f0294007406d80da008204bc68d0be90216346850480f701ec010408385c6268a035c68d00d50196032802080e30b8c19e406985c615ca033c2e3278d0176346807080b7416c0074059acf6003a025d3c9001d010e193800e80473134007401b82ce003a00cc2e306b10026004834e802b0084282830b0bd5002600280150116103c0ee8097140e008c23580210502006400480bd034e04f40344019804602dc053808b081e077404b809f00b600640d38868803300540458097016e008c04f801b081e029c2358a0700420d6414081dd03ee002404f8019020a006c322877b018500662aa809f020a191400c805d0ac205744a98330803314744a9837c802b025c00a80050136008a00ac40f0116006400a835101c500560258971081e022c488857d0afe030c00a80b7014e022c20781dd0806097c12c84db00860164033868a80b3025c2358098802b103c205808b0106005402c814307560382025c971000a102c0458097140e008c010828103b500260048001001e012c18c8c15010a0b046c8408b811a034a044c6250531016604b82810199010e2ac87412a6d00d61a78005009200ac021838700be170401a81d68087001414b802b2d0100d60bc959a805b09440f3402b811203a4002802b004200b400f803500b2010c02780eb01da03bc05d80c904920904045408781b60af4043408b811602b407c86a31fbe07cc89140f9a40a47bc7ee91870ea20d741738073174a03d6b3e800e815b1a5c34888951fb646141ae877105ce01cc00780ad174d03267bf86970d22224c12a40bb81de15541268251048e03240e580bb05ce003c0568195088e0aec39585db02ce48fa077c0210382293411f40ed81d20014021853f0ace01240bc80e9000a00ac0108023002e03b4af2853081db03b463f8787190103b605c8795196d03ae00280e9008600d424d84d900464e24395408981d2001401182e50a7e007c015855500861f8c7e087e302f205cc04492710eb24b3a05dc2df1ebe02ec87440e9800a039e2058049070e017c2e0898881cb007c002404f800a0c3c0278539032d038e07184d515e60012071d67300090386011800481bf39a400740dda7ce008206cce37001d030e0e080c2804b009401040d7a4c20012069c81f00090336033802081871b3c01040ab811e0012022c53f011e02aa007c005002e01146898005001e00843c780c2801f005c0618045001e344a061c0451a1902e600780cc808b028c00980d317fa15cc00280d3008a030c29f8a0727ce02e40678d3d1a7e031c06c40d3808a030c002853f001e005c7b493e70172033c60389bd1ab501160698005002e011401080a30f1e301a069c04501462ff2022c0050172062400b85730042030c9a9843d01ae034c144878f1ade27dc4fc89f5000201140268d571ac602cc00f8d5b2c5a031c3e1893918e102ce0a4807516f617845a880c1018a02cc19040d7a6a6030c0c4801706b215cc4ec8d490f0e351c0008045009a34f46a080d51a7e007c03a83730152026c03180b5256e3efa06ac0c70f6e4d94b5040d38f2a0082067c02b042102ae14b80aa819b1e3c01040c3800a030c5c6829f002e2e5a061c005171a005c3c78b968173023c40f40b38f4220ca058c08f0a7e14040058564815f0c7c01040ab805a1592052c2b906a212ba040c05d0101008601080a39ed20012050c7310989027e07382f6813b039c1a6408181ce020204dc0e70f55026607381aa801711e400540978162002a04ac1150015024e245800a811f06a4005408982e6062a043c3251b4d006e00d8218810b000407040838202002203ec00102a901ee00083f480f314cc09b404d897a0132038c001276101b60328a6880d7000427c406580021ea2031c0010669017e1d08384806b0f0c01a4059878a00d202bc5f70069011e2fd803480870f0401a403d8a7e0012018c001054d00a600082e08043004c0148cb500621e2c0148021196500a60188021261600c4002855d01c60a0c15880730052) (ReplayFast.packedGroup 6 0x6cc00a8007036202ec2a9815f05d600b443d80c501821f9ca6687f5101a052c3d2402f91fe0072016c0070aa6057c0c782eb2b11007606b801d011a00d4016401d802a00b403d801d006900b60088007002a01ec06b80cd0aa600bc10291a321e600741b385b1035a00ec016804722be05e482587570fe21fdc3fc927d0fa620d496f83210676057c1759401018256840ff814b07c61fd43f387eb2a321f241bb866b0275011e00a807b003a08c2016c0150022001c03d80cd005e468c879803b035a0d9c00e820501ae46ac0ee80b502f2412cb6087f10fee20d4190833b02be4674a00802d2b4204840d7402f81ae02340288239005d00fe29f819e805f005403d80d7011a00fc1cd81eb06ca000c06080bd044e05c401781fe807f005403d80d7011a00fc88a902323ea030400a80bd02f2089c82a917d05ba0aa201fc0d7011a011c0088321106620c4935927d0eae00fa023c007002a01ec066833b02be500402a8015000e01ec88d803b035a0d9c06b808d0eae1fc4ad0814b0fea1fac46287c924fa033407b822700de015c0238cd300f10156003833b00aa090c00a800707ee0fcc060815f067601ec06b808d0aa605e402b94cd05d6203493587d10eae3a5c81d850d0e8600e43f7813502961fd202bc015000e01ec06b8179011a02d419d805506ce439c82281ad00761d5c3f895a10242048c8b381bb005a0fb202ac01500f6035c0469021221e47ac06087570fe249f411394cd22ed0146003801500f602fc0668051067618d2028c015000e01ec1278051073607ac1d7833f040e4af412581ed03ca01540ea81c680a3004400a800700f6093c1908833106249ac93e803f0eae0d748f2403f802a01ec38482271112439a00ec06b038900460368007803a001400b80070966366a003c015003a001400b80511b4e14dc05c881f011e2e9c9a9803f1b26007c7b48c17028e00441b98007025e348404193850fce217406e4051802a001440f808f002e00745d39353007e364c00f807509ee3da460b8147143e2874510855d00221d24026879d1b3623a42998373000e04cc09895a1105d00fe00a8005002e00745d38f69182e051c008815f143e207c0479353087a140429f83e10142038c21496771b4e00ac06487c30062038200dc01500f600fa008c013002a016c00e80511b4e02e40358003002236845d384b31b3613c400d8d2100ae01f200dc01d0162006c6c9405b803a00dc2598d9b174e13c46908c8100af005403d80db0f350146008801d18b2037c6d040478bca024402840438056532a00dc0150036011409780d0803b005406980430e6600743b68941000a069c047838b16a6057c0429353009a2e7c24c853309d22e7400f84ef06e62e1466e87e910aa039c5b14043803a1db4025800c803b001403b93530086007c00e404381a6023c04d8042803b0054021806f003a034c047807b034e305463f8d9101b6030c624404381a6023c021804700ea051c00e81a70eda01dc02d805717ee4de202dc06b00ba033c0458fa280af005450c8a150a0214fc2b18075028e01ec01580d9010e12cc6cc853306e6001c1e78f8d026604c4191883124fa5684444867901e1011e00a8043028e0074069808f0a7e069c3b6829700ee158c00f8d9101d2031c43687ef010e0642021c01d01a6069c03b8c14806301bc03a8026803b0054000935f0056517c28080d3011e01ec29f81a70aaa1db40218701015201c400c852b0992018c00e8031181e282468c809718f2230406a80731b162084020c0bf008100c6018839f12cd00c600a851f118200c4395808127f2015a00ac01500b6011c030806680b7028c00a805f00b6029c27880a5028e02b406d807302b60094a9a405b802a011c033809f009a001200ac047002a00a4002805b00c3000401b405b808e005c032400b8aaa14fc047803700d6032c2b4800b012a03f4198805b2131011e03680468037023c29f8037030e01ac044801a808f004c03b80ae806711b44aa402780660086010804700ae009a019c03300fd012638080a91f561cac39c80630f4500ce38085ae802b001400b80150052140457980b6802b005c01480490066019402680a701be00a49a58060801b0054006408981120032004c00d0012026206ac0d500190346068800c80a7014c0064097812e0032042c085001901ae004806b001903a63db800c81cf194400640e387fe0032070c35b00190176006800900b903761fe800c80b7002402d40db850e0032067c28100190336144800c819709fc00640c98d3e0032061c663001902f630f800c8177189c00640b98c46003205bc009185102be0048d88815b002463a40a780120bd2052c0091815027e0048a0081271154006407b88ba003203cc6b7001901de3c3800c80db1e5400640678012361a032c0091bd501860048c9880bf00245cd404980122ee2019c009149500a63c7800c804b00140068463087a00ca010c4370de6015c014401d800202d2006c00d000a018406e80211b22007400b8dfa8043019401281dd00f500360698179000a14fc01080491d160184049844b00be031c006809f276a01d443687ef0f9a03cc03c8bc1173e01940c780f4801b017c03080050a7e00840498067137a0032033c0090126017c06380050a7e00842258065015e03d4033962d0f86))) (q (ReplayFast.packedGroup 4 0x2427b80df01521c0402a80630066132402083388017028c0058029000a005c5ae400b800a005c000800b00ba00da005c0030016012c0af80290002000c0228025052e14f44ad935f003e00ac5de802700ca031cb3b92148017000c0008189000e0154964857926be023c0158019013600a45e1937100ce3efa003c04b000500060008003801a004403580470006016c02b8005001601440078015000e296497f80708023002c01b800d00520174002803b002e3da4016806100be006c01a804f04da00443ec925b00dd006e002804326a5003600280170019005601480170059002e00280170052001414b8af3008a017400e8077001a00b401c80c7003600ba003c00b000d00460038015002202ca03bc011010d01cea5b801480e319ac00a406f8ffa001a036d34b000d019e1b9801480cb0f8400a406180222a2a02fc011150d0176066800680b70c5400340578196001a02ac33b000d01461ae8006809f004469c40478176005201dc093002900e60088dfa806b0044703402f802232da014c029000d00b60088c44803b0394002935f000a271c0038011003a001400b80291889007600e80ab01ad007606b8179005e007406b802d011a08ca016c007002a004403d80cd040a3b5c8d5904b0176013c8d1836707e60fdc01c822b22be) (q (ReplayFast.packedGroup 2 0x19c06f809b00d200647df4007800e0014004804500ba01540af801300a600f400280010006002c00482970ac600aca2f8045007e00a46f7806d19450026009800b000a034c0478009001a01bc04e87e8801b00f4001805900461874374807280130004002800300164d7c015945f005229bc069808f00ea) (ReplayFast.packedGroup 1 0x28c001803d0052001c0098983000200840028003007a14040244001800200f40058003000a004c28080070052260c069808f26be00ac018804d1872)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38987 : (runProg 6 (evenMask 217) (s38987,get4 s38987 0) p38987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h87 h90 h92 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u90 Z1443 90) 92) 124)
  have u96 := (R u124 (R u92 (R u90 Z1452 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1454 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1455 90) 92) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,Z7086,(R u1 Z3 1)⟩,⟨Z1067,(R Z4558 u96 96),Z7837,Z1067⟩,⟨(R Z1969 u6 6),Z5263,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2681,Z5856,Z2681,Z2681⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3733,(R Z7316 u16 16),(R (R Z188 u76 76) u84 84)⟩,⟨Z1217,Z4716,Z1217,Z1217⟩,⟨Z2089,(R (R Z5381 u84 84) u96 96),Z2089,Z2089⟩,⟨(R u87 Z2828 87),(R Z6280 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z384,Z4006,Z7454,Z384⟩,⟨Z1506,Z4855,Z1506,Z1506⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5499,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 (R u90 Z2985 90) 124),Z6586,(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4248,Z7618,(R u78 (R u70 Z714 70) 78)⟩,⟨Z1774,(R Z4964 u76 76),Z1774,Z1774⟩,⟨(R u113 Z2508 113),(R Z5762 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3261 u128 128),Z6802,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3555,Z7146,(R u65 Z27 65)⟩,⟨Z1110,(R Z4587 u96 96),Z1110,Z1110⟩,⟨Z2012,Z5286,Z2012,Z2012⟩,⟨Z2744,Z5994,Z2744,Z2744⟩⟩,⟨⟨(R u70 Z276 70),Z3793,(R Z7339 u16 16),(R u70 Z276 70)⟩,⟨Z1266,(R Z4745 u76 76),Z1266,Z1266⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5401 u84 84),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2850,Z6350,Z2850,Z2850⟩⟩,⟨⟨Z406,Z4032,Z7480,Z406⟩,⟨(R (R Z1544 u14 14) u26 26),Z4874,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2324 109),(R (R Z5671 u91 91) u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z6694,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z775,(R Z4306 u84 84),Z7663,Z775⟩,⟨Z1837,(R (R Z5016 u76 76) u96 96),Z1837,Z1837⟩,⟨(R u49 Z2524 49),(R Z5782 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,Z6824,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,Z7215,(R u65 Z64 65)⟩,⟨(R u87 Z1175 87),Z4628,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2051,Z5308,Z2051,Z2051⟩,⟨Z2771,Z6148,Z2771,Z2771⟩⟩,⟨⟨Z302,Z3825,(R Z7377 u16 16),Z302⟩,⟨(R u92 (R u90 Z1344 90) 92),Z4782,(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨(R u43 Z2216 43),(R Z5454 u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2873,Z6426,Z2873,Z2873⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4082 u76 76) u96 96),Z7535,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1579,Z4893,Z1579,Z1579⟩,⟨(R u109 Z2360 109),(R Z5711 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3147 109),Z6758,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z896,(R Z4472 u91 91),Z7770,Z896⟩,⟨Z1874,(R Z5045 u76 76),Z1874,Z1874⟩,⟨(R u113 Z2556 113),Z5806,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3390,Z6857,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3675,(R Z7298 u16 16),(R u65 Z118 65)⟩,⟨(R u87 Z1191 87),Z4668,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2067,(R (R Z5359 u84 84) u91 91),Z2067,Z2067⟩,⟨Z2787,(R Z6240 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z345 87),Z3881,Z7411,(R u87 Z345 87)⟩,⟨(R Z1385 u28 28),(R Z4803 u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2237 107),Z5474,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2930 113),Z6478,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4196,Z7573,(R u109 (R u78 Z648 78) 109)⟩,⟨(R u64 Z1640 64),(R (R Z4941 u76 76) u84 84),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2479,Z5741,Z2479,Z2479⟩,⟨(R Z3205 u128 128),Z6781,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z4524,Z7791,(R (R Z986 u84 84) u91 91)⟩,⟨(R u45 Z1892 45),(R Z5210 u91 91),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),Z5828,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3437,Z6879,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3517,Z7103,(R u1 Z8 1)⟩,⟨(R u87 Z1082 87),(R Z4566 u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1981,(R Z5268 u96 96),Z1981,Z1981⟩,⟨(R u113 Z2708 113),Z5864,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3756,(R Z7321 u16 16),(R (R Z192 u76 76) u84 84)⟩,⟨Z1221,Z4730,Z1221,Z1221⟩,⟨Z2094,(R Z5385 u84 84),Z2094,Z2094⟩,⟨(R u87 Z2833 87),Z6298,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z388,(R Z4012 u96 96),Z7458,Z388⟩,⟨Z1514,(R Z4860 u96 96),Z1514,Z1514⟩,⟨(R u45 Z2308 45),Z5505,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2989,Z6594,Z2989,Z2989⟩⟩,⟨⟨Z724,(R Z4256 u84 84),Z7628,Z724⟩,⟨Z1781,(R (R Z4998 u76 76) u91 91),Z1781,Z1781⟩,⟨(R u113 Z2512 113),(R Z5767 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 Z3267 64),Z6809,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R Z7174 u16 16),(R u65 Z31 65)⟩,⟨Z1125,Z4596,Z1125,Z1125⟩,⟨Z2020,Z5291,Z2020,Z2020⟩,⟨Z2753,Z6006,Z2753,Z2753⟩⟩,⟨⟨(R u70 Z283 70),Z3799,(R Z7349 u16 16),(R u70 Z283 70)⟩,⟨(R Z1278 u26 26),(R Z4750 u76 76),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2177,(R Z5406 u84 84),Z2177,Z2177⟩,⟨(R u64 Z2854 64),Z6374,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4042,Z7496,(R u65 Z446 65)⟩,⟨(R u78 Z1553 78),Z4878,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2328 109),(R Z5691 u91 91),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z6735,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u78 Z818 78),Z4328,Z7673,(R u78 Z818 78)⟩,⟨Z1852,(R Z5023 u76 76),Z1852,Z1852⟩,⟨(R u49 Z2528 49),Z5789,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3323,Z6831,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3637,Z7229,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u87 Z1179 87),Z4644,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2055,(R Z5316 u84 84),Z2055,Z2055⟩,⟨Z2775,(R Z6172 u16 16),Z2775,Z2775⟩⟩,⟨⟨Z315,Z3842,(R Z7389 u16 16),Z315⟩,⟨(R u92 (R u90 Z1348 90) 92),(R Z4788 u84 84),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u43 Z2224 43),Z5459,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2882,Z6442,Z2882,Z2882⟩⟩,⟨⟨(R u43 Z522 43),(R Z4092 u76 76),Z7542,(R u43 Z522 43)⟩,⟨Z1588,Z4899,Z1588,Z1588⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5716 u96 96),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3158,(R Z6764 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R Z907 u26 26),(R Z4484 u91 91),Z7774,(R Z907 u26 26)⟩,⟨Z1879,(R Z5050 u76 76),Z1879,Z1879⟩,⟨Z2575,Z5812,Z2575,Z2575⟩,⟨Z3395,Z6863,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,(R Z7302 u16 16),(R u65 Z128 65)⟩,⟨(R u87 Z1195 87),Z4680,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2076,(R Z5364 u84 84),Z2076,Z2076⟩,⟨(R Z2810 u23 23),(R Z6248 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z359,Z3887,Z7418,Z359⟩,⟨Z1471,Z4808,Z1471,Z1471⟩,⟨(R u107 Z2241 107),Z5479,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2946,Z6486,Z2946,Z2946⟩⟩,⟨⟨(R u109 Z657 109),(R Z4216 u96 96),Z7597,(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z4947 u76 76) u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2485 u128 128),Z5746,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3209,Z6787,Z3209,Z3209⟩⟩,⟨⟨Z995,Z4534,Z7803,Z995⟩,⟨(R u109 Z1924 109),Z5217,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2649 u60 60),Z5834,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3463,(R Z7055 u16 16),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,Z7119,(R u65 Z19 65)⟩,⟨Z1096,(R Z4574 u96 96),Z1096,Z1096⟩,⟨(R u70 Z1987 70),(R Z5272 u96 96),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u113 Z2718 113),Z5962,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3761,(R Z7327 u16 16),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1225 u23 23),(R (R Z4735 u76 76) u84 84),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2098,(R Z5390 u84 84),Z2098,Z2098⟩,⟨(R u64 Z2842 64),Z6314,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u70 Z393 70),Z4020,Z7463,(R u70 Z393 70)⟩,⟨Z1518,(R Z4864 u96 96),Z1518,Z1518⟩,⟨(R u109 Z2314 109),(R Z5659 u91 91),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3015 43),Z6638,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4276 u84 84) u96 96),Z7653,(R Z749 u16 16)⟩,⟨Z1807,(R Z5007 u76 76),Z1807,Z1807⟩,⟨(R u113 Z2516 113),(R Z5772 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u64 Z3274 64),Z6813,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3598,(R Z7180 u16 16),(R u1 Z37 1)⟩,⟨(R u70 Z1131 70),Z4606,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2032,Z5297,Z2032,Z2032⟩,⟨Z2757,Z6022,Z2757,Z2757⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3813,(R Z7365 u16 16),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u90 Z1290 90),Z4773,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2203,(R Z5411 u84 84),Z2203,Z2203⟩,⟨(R u64 Z2858 64),Z6402,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z463,Z4047,Z7506,Z463⟩,⟨(R u90 Z1563 90),Z4883,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 Z2332 45),(R Z5700 u91 91),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3115 45),Z6743,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4344,Z7679,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1858,(R Z5028 u76 76),Z1858,Z1858⟩,⟨(R u49 Z2532 49),Z5794,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3327,Z6848,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3652,Z7260,Z88⟩,⟨(R u87 Z1183 87),Z4652,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2059,(R Z5320 u84 84),Z2059,Z2059⟩,⟨Z2779,Z6198,Z2779,Z2779⟩⟩,⟨⟨Z331,Z3849,Z7398,Z331⟩,⟨(R u90 Z1352 90),(R Z4792 u84 84),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2228 107),(R Z5464 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2889,Z6464,Z2889,Z2889⟩⟩,⟨⟨(R u107 Z556 107),(R Z4104 u76 76),Z7555,(R u107 Z556 107)⟩,⟨(R u87 Z1612 87),(R Z4922 u76 76),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5724,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u64 Z3173 64),(R Z6770 u16 16),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4500 u91 91),Z7779,(R Z932 u84 84)⟩,⟨Z1883,(R Z5193 u84 84),Z1883,Z1883⟩,⟨(R u49 Z2591 49),Z5818,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3415,Z6867,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z148,Z3707,(R Z7307 u16 16),Z148⟩,⟨(R u87 Z1199 87),Z4692,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2080,(R Z5372 u84 84),Z2080,Z2080⟩,⟨(R u87 Z2817 87),(R Z6260 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R Z3975 u76 76),Z7427,(R (R Z375 u6 6) u16 16)⟩,⟨Z1494,(R (R Z4839 u91 91) u96 96),Z1494,Z1494⟩,⟨(R u43 Z2246 43),Z5487,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z2972 u26 26) u60 60),Z6526,(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨(R u109 Z664 109),Z4224,Z7601,(R u109 Z664 109)⟩,⟨Z1731,(R (R Z4954 u76 76) u91 91),Z1731,Z1731⟩,⟨(R u49 Z2492 49),(R Z5753 u96 96),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 Z3220 64),Z6791,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z1002,Z4546,Z7810,Z1002⟩,⟨Z1943,(R Z5247 u91 91),Z1943,Z1943⟩,⟨(R Z2654 u60 60),Z5843,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3488,(R Z7064 u16 16),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,Z7140,(R u65 Z23 65)⟩,⟨Z1102,(R Z4583 u96 96),Z1102,Z1102⟩,⟨Z1996,Z5280,Z1996,Z1996⟩,⟨(R u113 Z2726 113),Z5976,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3765,(R Z7335 u16 16),(R u65 Z231 65)⟩,⟨(R u87 Z1231 87),(R (R Z4741 u76 76) u96 96),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5396 u84 84),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,Z6328,Z2846,Z2846⟩⟩,⟨⟨Z397,Z4026,Z7474,Z397⟩,⟨Z1528,Z4869,Z1528,Z1528⟩,⟨(R u109 Z2320 109),(R (R Z5666 u91 91) u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6676,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z758,(R Z4294 u84 84),Z7657,Z758⟩,⟨(R u107 Z1827 107),(R (R Z5012 u76 76) u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2520 113),(R Z5777 u96 96),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u64 Z3284 64),Z6818,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,Z7193,(R u1 Z44 1)⟩,⟨(R u70 Z1137 70),Z4618,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2047,Z5302,Z2047,Z2047⟩,⟨Z2764,Z6124,Z2764,Z2764⟩⟩,⟨⟨(R u70 Z292 70),Z3820,(R Z7370 u16 16),(R u70 Z292 70)⟩,⟨(R u92 (R u90 Z1336 90) 92),Z4777,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u43 Z2210 43),(R (R Z5444 u91 91) u96 96),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2867,Z6416,Z2867,Z2867⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4060 u76 76) u84 84),Z7531,(R (R Z484 u14 14) u26 26)⟩,⟨Z1573,Z4888,Z1573,Z1573⟩,⟨(R u109 Z2356 109),(R Z5707 u91 91),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3139 109),Z6751,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4362,Z7700,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1866,(R Z5035 u76 76),Z1866,Z1866⟩,⟨(R u113 Z2552 113),Z5800,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3353,Z6852,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3660,(R Z7293 u16 16),(R u1 Z104 1)⟩,⟨(R u87 Z1187 87),Z4660,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2063,(R Z5325 u84 84),Z2063,Z2063⟩,⟨Z2783,Z6226,Z2783,Z2783⟩⟩,⟨⟨(R u87 Z340 87),Z3868,Z7405,(R u87 Z340 87)⟩,⟨Z1378,(R Z4797 u84 84),Z1378,Z1378⟩,⟨(R u107 Z2233 107),(R Z5468 u96 96),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2893,Z6470,Z2893,Z2893⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4116 u76 76),Z7569,(R (R Z588 u16 16) u28 28)⟩,⟨(R (R Z1621 u91 91) u96 96),(R Z4933 u76 76),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5736,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3189,(R Z6775 u16 16),Z3189,Z3189⟩⟩,⟨⟨(R Z959 u23 23),(R Z4514 u96 96),Z7785,(R Z959 u23 23)⟩,⟨Z1887,(R Z5202 u84 84),Z1887,Z1887⟩,⟨(R u113 Z2605 113),Z5823,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3432,Z6872,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z161,Z3716,(R Z7312 u16 16),Z161⟩,⟨Z1213,Z4704,Z1213,Z1213⟩,⟨Z2084,(R (R Z5376 u84 84) u96 96),Z2084,Z2084⟩,⟨Z2821,(R Z6270 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u70 Z380 70),(R Z3986 u84 84),Z7431,(R u70 Z380 70)⟩,⟨Z1500,(R Z4849 u96 96),Z1500,Z1500⟩,⟨(R u107 Z2269 107),Z5494,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2978,Z6580,Z2978,Z2978⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4236,Z7607,(R u78 (R u70 Z708 70) 78)⟩,⟨Z1756,(R Z4959 u76 76),Z1756,Z1756⟩,⟨(R u49 Z2500 49),(R Z5757 u96 96),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3252,Z6798,Z3252,Z3252⟩⟩,⟨⟨Z1050,Z4551,Z7827,Z1050⟩,⟨Z1964,(R Z5256 u91 91),Z1964,Z1964⟩,⟨(R u124 Z2665 124),Z5849,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3495,Z7073,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,Z7091,(R u1 Z4 1)⟩,⟨(R Z1068 u23 23),(R Z4560 u96 96),Z7838,(R Z1068 u23 23)⟩,⟨(R u70 Z1973 70),Z5264,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u49 Z2682 49),Z5858,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3735,(R Z7317 u16 16),(R Z189 u76 76)⟩,⟨Z1218,Z4718,Z1218,Z1218⟩,⟨Z2090,(R Z5382 u84 84),Z2090,Z2090⟩,⟨Z2830,(R Z6286 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z385,Z4008,Z7455,Z385⟩,⟨Z1507,Z4857,Z1507,Z1507⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5501,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z2986 124),Z6587,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4250,Z7619,(R u78 (R u70 Z715 70) 78)⟩,⟨Z1778,(R Z4965 u76 76),Z1778,Z1778⟩,⟨(R u113 Z2509 113),(R Z5763 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3262 u128 128),Z6803,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3557,Z7152,(R u65 Z28 65)⟩,⟨Z1113,(R Z4588 u96 96),Z1113,Z1113⟩,⟨Z2015,Z5287,Z2015,Z2015⟩,⟨Z2748,Z5996,Z2748,Z2748⟩⟩,⟨⟨(R u70 Z277 70),Z3794,(R Z7340 u16 16),(R u70 Z277 70)⟩,⟨Z1267,(R Z4746 u76 76),Z1267,Z1267⟩,⟨Z2155,(R Z5402 u84 84),Z2155,Z2155⟩,⟨(R u64 Z2851 64),Z6356,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4034,Z7483,(R u1 Z414 1)⟩,⟨(R (R Z1545 u14 14) u26 26),Z4875,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2325 109),(R Z5678 u91 91),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3092 124),(R Z6732 u16 16),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z776,(R Z4308 u84 84),Z7667,Z776⟩,⟨Z1841,(R (R Z5017 u76 76) u96 96),Z1841,Z1841⟩,⟨(R u49 Z2525 49),(R Z5784 u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3319,Z6825,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,Z7218,(R u65 Z65 65)⟩,⟨(R u87 Z1176 87),Z4632,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2052,Z5309,Z2052,Z2052⟩,⟨Z2772,Z6154,Z2772,Z2772⟩⟩,⟨⟨Z304,Z3828,(R Z7379 u16 16),Z304⟩,⟨(R u92 (R u90 Z1345 90) 92),Z4783,(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R u43 Z2218 43),Z5455,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2876,Z6430,Z2876,Z2876⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4084 u76 76) u96 96),Z7536,(R u90 Z505 90)⟩,⟨Z1582,Z4894,Z1582,Z1582⟩,⟨(R u109 Z2361 109),(R Z5712 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3150 109),Z6759,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z904 u26 26),(R (R Z4474 u91 91) u96 96),Z7771,(R Z904 u26 26)⟩,⟨Z1875,(R Z5046 u76 76),Z1875,Z1875⟩,⟨(R u113 Z2557 113),Z5807,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3392,Z6858,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3679,(R Z7299 u16 16),(R u65 Z125 65)⟩,⟨(R u87 Z1192 87),Z4672,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2068,(R (R Z5361 u84 84) u91 91),Z2068,Z2068⟩,⟨Z2795,(R Z6242 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u87 Z346 87),Z3883,Z7414,(R u87 Z346 87)⟩,⟨Z1466,Z4804,Z1466,Z1466⟩,⟨(R u107 Z2238 107),Z5475,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2934 113),Z6480,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4210,Z7574,(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R (R Z4942 u76 76) u84 84) u96 96),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R Z2482 u128 128),Z5742,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3206 u128 128),Z6784,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z990,Z4526,Z7792,Z990⟩,⟨(R u45 Z1898 45),Z5211,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2626,Z5830,Z2626,Z2626⟩,⟨Z3439,Z7044,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3519,Z7109,(R u1 Z9 1)⟩,⟨(R u87 Z1083 87),(R Z4568 u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u70 Z1982 70),(R Z5269 u96 96),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2712 113),Z5865,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3758,(R Z7323 u16 16),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1222 u23 23),Z4731,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2095,(R Z5386 u84 84),Z2095,Z2095⟩,⟨Z2834,Z6300,Z2834,Z2834⟩⟩,⟨⟨(R u70 Z390 70),Z4015,Z7459,(R u70 Z390 70)⟩,⟨Z1515,(R Z4861 u96 96),Z1515,Z1515⟩,⟨(R u45 Z2310 45),Z5508,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2990 90),Z6612,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4266 u84 84) u91 91),Z7634,(R Z746 u16 16)⟩,⟨Z1782,(R (R Z5000 u76 76) u91 91),Z1782,Z1782⟩,⟨(R u113 Z2513 113),(R Z5768 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 Z3268 64),Z6810,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R Z7175 u16 16),(R u65 Z32 65)⟩,⟨(R u70 Z1127 70),Z4600,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2021,Z5293,Z2021,Z2021⟩,⟨Z2754,Z6008,Z2754,Z2754⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3800,(R Z7362 u16 16),(R u78 (R u70 Z284 70) 78)⟩,⟨(R Z1279 u26 26),(R Z4768 u84 84),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2178,(R Z5407 u84 84),Z2178,Z2178⟩,⟨(R u64 Z2855 64),Z6384,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u65 Z449 65),Z4043,Z7497,(R u65 Z449 65)⟩,⟨Z1554,Z4879,Z1554,Z1554⟩,⟨Z2329,(R Z5694 u91 91),Z2329,Z2329⟩,⟨(R (R u124 Z3099 124) u128 128),Z6736,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R (R Z828 u76 76) u96 96),(R Z4330 u96 96),Z7674,(R (R Z828 u76 76) u96 96)⟩,⟨Z1853,(R Z5024 u76 76),Z1853,Z1853⟩,⟨(R u49 Z2529 49),Z5790,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3324,Z6833,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,Z7232,(R u65 Z69 65)⟩,⟨(R u87 Z1180 87),Z4646,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2056,(R (R Z5317 u84 84) u96 96),Z2056,Z2056⟩,⟨Z2776,Z6178,Z2776,Z2776⟩⟩,⟨⟨Z318,Z3845,(R Z7390 u16 16),Z318⟩,⟨(R u92 (R u90 Z1349 90) 92),(R (R Z4789 u84 84) u96 96),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u43 Z2225 43),Z5460,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2885,Z6450,Z2885,Z2885⟩⟩,⟨⟨(R u43 Z525 43),(R Z4094 u76 76),Z7544,(R u43 Z525 43)⟩,⟨Z1591,Z4900,Z1591,Z1591⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5720,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u64 Z3162 64),(R Z6765 u16 16),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩,⟨⟨(R Z908 u26 26),(R Z4494 u91 91),Z7776,(R Z908 u26 26)⟩,⟨Z1880,(R Z5052 u76 76),Z1880,Z1880⟩,⟨(R u49 Z2576 49),Z5813,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3397,Z6864,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R Z7303 u16 16),(R u65 Z130 65)⟩,⟨(R u87 Z1196 87),Z4686,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2077,(R Z5368 u84 84),Z2077,Z2077⟩,⟨(R Z2811 u23 23),(R Z6250 u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z360,Z3889,Z7419,Z360⟩,⟨Z1475,Z4809,Z1475,Z1475⟩,⟨Z2242,Z5480,Z2242,Z2242⟩,⟨(R (R Z2968 u26 26) u60 60),Z6488,(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R u109 Z659 109),Z4218,Z7598,(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z4948 u76 76) u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2486 u128 128),Z5748,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3210 u128 128),Z6788,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z996,Z4536,Z7804,Z996⟩,⟨(R u109 Z1930 109),Z5218,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2650 u60 60),Z5837,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3464,(R Z7056 u16 16),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,Z7137,(R u65 Z20 65)⟩,⟨Z1097,(R Z4576 u96 96),Z1097,Z1097⟩,⟨(R u70 Z1988 70),(R Z5273 u96 96),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2719 113),(R Z5966 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3762,(R Z7328 u16 16),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1226 u23 23),(R Z4736 u76 76),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2099,(R Z5392 u84 84),Z2099,Z2099⟩,⟨Z2843,Z6316,Z2843,Z2843⟩⟩,⟨⟨(R u70 Z394 70),Z4022,Z7464,(R u70 Z394 70)⟩,⟨Z1519,(R Z4866 u96 96),Z1519,Z1519⟩,⟨(R u109 Z2315 109),(R Z5662 u91 91),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3018 43),Z6646,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z750,(R Z4278 u84 84),Z7654,Z750⟩,⟨(R u107 Z1815 107),(R Z5008 u76 76),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),(R Z5773 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u64 Z3278 64),Z6814,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3601,(R Z7184 u16 16),(R u1 Z38 1)⟩,⟨(R u70 Z1133 70),Z4608,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2043,Z5298,Z2043,Z2043⟩,⟨Z2759,Z6102,Z2759,Z2759⟩⟩,⟨⟨(R u70 Z289 70),Z3816,(R Z7366 u16 16),(R u70 Z289 70)⟩,⟨(R Z1306 u91 91),(R Z4774 u96 96),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2204,(R Z5413 u84 84),Z2204,Z2204⟩,⟨Z2859,Z6404,Z2859,Z2859⟩⟩,⟨⟨Z474,Z4048,Z7507,Z474⟩,⟨(R u90 (R u78 Z1564 78) 90),Z4884,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u45 Z2334 45),(R Z5701 u91 91),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3121 45),Z6744,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4350,Z7682,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1859,(R Z5030 u76 76),Z1859,Z1859⟩,⟨(R u113 Z2549 113),Z5795,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3328,Z6849,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3653,Z7261,(R u1 Z89 1)⟩,⟨(R u87 Z1184 87),Z4654,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2060,(R Z5321 u84 84),Z2060,Z2060⟩,⟨Z2780,Z6210,Z2780,Z2780⟩⟩,⟨⟨(R u87 Z332 87),Z3854,Z7399,(R u87 Z332 87)⟩,⟨(R u90 Z1353 90),(R Z4793 u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2229 107),(R Z5465 u96 96),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2890 u128 128),Z6466,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4106 u76 76),Z7557,(R (R Z559 u76 76) u91 91)⟩,⟨(R u87 Z1613 87),(R (R Z4927 u76 76) u96 96),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5728,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u64 Z3174 64),(R Z6772 u16 16),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z936,(R Z4506 u91 91),Z7782,Z936⟩,⟨Z1884,(R (R Z5198 u84 84) u96 96),Z1884,Z1884⟩,⟨(R u113 Z2602 113),Z5819,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3417,Z6869,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z158,Z3708,(R Z7308 u16 16),Z158⟩,⟨(R u87 Z1200 87),Z4694,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2081,(R (R Z5373 u84 84) u96 96),Z2081,Z2081⟩,⟨Z2818,(R Z6262 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3982,Z7428,(R (R Z377 u6 6) u16 16)⟩,⟨Z1496,(R Z4843 u91 91),Z1496,Z1496⟩,⟨(R u43 Z2247 43),Z5490,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2973 124),Z6572,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4228,Z7602,(R u78 (R u70 Z699 70) 78)⟩,⟨Z1742,(R Z4955 u76 76),Z1742,Z1742⟩,⟨(R u49 Z2495 49),(R Z5754 u96 96),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3237,Z6793,Z3237,Z3237⟩⟩,⟨⟨Z1005,Z4548,Z7818,Z1005⟩,⟨Z1949,(R (R Z5248 u91 91) u96 96),Z1949,Z1949⟩,⟨(R u124 Z2659 124),Z5845,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3489,Z7068,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3547,Z7141,(R u65 Z24 65)⟩,⟨Z1104,(R Z4584 u96 96),Z1104,Z1104⟩,⟨Z1997,Z5281,Z1997,Z1997⟩,⟨Z2731,Z5978,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z237 65),Z3767,(R Z7336 u16 16),(R u65 Z237 65)⟩,⟨(R u87 Z1237 87),(R Z4742 u76 76),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5397 u84 84),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,Z6332,Z2847,Z2847⟩⟩,⟨⟨Z398,Z4028,Z7475,Z398⟩,⟨Z1534,Z4870,Z1534,Z1534⟩,⟨(R u109 Z2321 109),(R (R Z5667 u91 91) u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3037 107),Z6678,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z772,(R Z4296 u84 84),Z7658,Z772⟩,⟨(R u107 Z1828 107),(R (R Z5013 u76 76) u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2521 113),(R Z5778 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 (R Z3286 u60 60) 64),Z6820,(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,Z7196,(R u1 Z45 1)⟩,⟨(R u70 Z1140 70),Z4620,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2048,Z5303,Z2048,Z2048⟩,⟨Z2768,Z6134,Z2768,Z2768⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3821,(R Z7371 u16 16),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u92 (R u90 Z1337 90) 92),Z4778,(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u43 Z2212 43),(R Z5449 u91 91),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2869,Z6418,Z2869,Z2869⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4076 u76 76) u91 91),Z7532,(R (R Z485 u14 14) u26 26)⟩,⟨Z1575,Z4889,Z1575,Z1575⟩,⟨(R u109 Z2357 109),(R Z5708 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3141 109),Z6752,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4364,Z7701,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1869,(R Z5040 u76 76),Z1869,Z1869⟩,⟨(R u113 Z2553 113),Z5801,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3357,Z6853,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3671,(R Z7294 u16 16),(R u65 Z115 65)⟩,⟨(R u87 Z1188 87),Z4665,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2064,(R Z5326 u84 84),Z2064,Z2064⟩,⟨Z2784,(R Z6234 u16 16),Z2784,Z2784⟩⟩,⟨⟨Z341,Z3875,Z7406,Z341⟩,⟨(R Z1381 u28 28),(R Z4798 u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2234 107),(R Z5469 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2902 49),Z6472,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4118 u76 76),Z7570,(R (R Z590 u16 16) u28 28)⟩,⟨Z1627,(R Z4935 u76 76),Z1627,Z1627⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5737,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3201,(R Z6777 u16 16),Z3201,Z3201⟩⟩,⟨⟨Z960,(R Z4516 u96 96),Z7787,Z960⟩,⟨Z1888,(R Z5203 u84 84),Z1888,Z1888⟩,⟨(R u113 Z2612 113),Z5824,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3433,Z6874,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z164,Z3718,(R Z7313 u16 16),Z164⟩,⟨Z1214,Z4706,Z1214,Z1214⟩,⟨Z2085,(R (R Z5377 u84 84) u96 96),Z2085,Z2085⟩,⟨(R u87 Z2822 87),(R Z6272 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u70 Z381 70),(R Z3987 u84 84),Z7432,(R u70 Z381 70)⟩,⟨Z1501,Z4850,Z1501,Z1501⟩,⟨(R u107 Z2270 107),Z5495,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2979 90),Z6582,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u78 Z709 78),Z4238,Z7608,(R u78 Z709 78)⟩,⟨Z1768,(R Z4960 u76 76),Z1768,Z1768⟩,⟨(R u49 Z2505 49),(R Z5759 u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3255,Z6799,Z3255,Z3255⟩⟩,⟨⟨(R Z1063 u23 23),Z4552,Z7833,(R Z1063 u23 23)⟩,⟨(R Z1965 u6 6),(R Z5257 u91 91),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u124 Z2668 124),Z5852,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3496,Z7074,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,Z7098,(R u1 Z5 1)⟩,⟨(R u87 Z1070 87),(R Z4562 u96 96),Z7843,(R u87 Z1070 87)⟩,⟨(R u70 Z1976 70),Z5266,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u49 Z2688 49),Z5859,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3737,(R Z7318 u16 16),(R Z190 u84 84)⟩,⟨Z1219,Z4720,Z1219,Z1219⟩,⟨Z2092,(R Z5383 u84 84),Z2092,Z2092⟩,⟨(R u87 Z2831 87),(R Z6288 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z386,(R Z4010 u96 96),Z7456,Z386⟩,⟨Z1510,Z4858,Z1510,Z1510⟩,⟨(R u45 Z2299 45),Z5502,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u90 Z2987 90) 124),Z6588,(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z4252,Z7623,(R u78 (R u70 Z717 70) 78)⟩,⟨Z1779,(R (R (R Z4992 u76 76) u91 91) u96 96),Z1779,Z1779⟩,⟨(R u113 Z2510 113),(R Z5764 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3263,Z6806,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3559,Z7163,(R u65 Z29 65)⟩,⟨(R Z1116 u6 6),Z4592,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z2017,Z5288,Z2017,Z2017⟩,⟨Z2749,Z6000,Z2749,Z2749⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3795,(R Z7341 u16 16),(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1275 u26 26),(R Z4747 u76 76),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2175,(R Z5403 u84 84),Z2175,Z2175⟩,⟨Z2852,Z6366,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z434 65),Z4035,Z7484,(R u65 Z434 65)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z4876,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u109 Z2326 109),(R Z5679 u91 91),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z6733,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4310 u84 84),Z7668,(R u78 Z805 78)⟩,⟨Z1849,(R (R Z5019 u76 76) u96 96),Z1849,Z1849⟩,⟨(R u49 Z2526 49),(R Z5785 u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3321,Z6826,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3633,Z7221,(R u70 (R u65 Z66 65) 70)⟩,⟨(R u87 Z1177 87),Z4636,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2053,Z5312,Z2053,Z2053⟩,⟨Z2773,Z6162,Z2773,Z2773⟩⟩,⟨⟨Z305,Z3829,(R Z7384 u16 16),Z305⟩,⟨(R u92 (R u90 Z1346 90) 92),(R Z4784 u84 84),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨(R u43 Z2222 43),Z5456,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2878,Z6434,Z2878,Z2878⟩⟩,⟨⟨Z512,(R Z4086 u76 76),Z7537,Z512⟩,⟨Z1584,Z4896,Z1584,Z1584⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5713 u96 96),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 Z3151 109),Z6760,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4476 u91 91) u96 96),Z7772,(R Z905 u26 26)⟩,⟨Z1876,(R Z5047 u76 76),Z1876,Z1876⟩,⟨(R u113 Z2558 113),Z5809,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3393,Z6859,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R Z7300 u16 16),(R u65 Z126 65)⟩,⟨(R u87 Z1193 87),Z4676,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2069,(R (R Z5362 u84 84) u91 91),Z2069,Z2069⟩,⟨Z2801,(R Z6244 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z348,Z3885,Z7415,Z348⟩,⟨Z1467,Z4805,Z1467,Z1467⟩,⟨(R u107 Z2239 107),Z5476,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2937 113),Z6482,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4212,Z7576,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1678,(R (R Z4944 u76 76) u84 84),Z1678,Z1678⟩,⟨Z2483,Z5743,Z2483,Z2483⟩,⟨(R Z3207 u128 128),Z6785,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z992,Z4528,Z7797,Z992⟩,⟨(R u45 Z1904 45),(R Z5212 u96 96),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2628,Z5831,Z2628,Z2628⟩,⟨Z3460,(R Z7053 u16 16),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3521,Z7111,(R u1 Z16 1)⟩,⟨Z1093,(R Z4570 u96 96),Z1093,Z1093⟩,⟨(R u70 Z1984 70),(R Z5270 u96 96),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u113 Z2713 113),Z5868,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z194,Z3759,(R Z7325 u16 16),Z194⟩,⟨(R Z1223 u23 23),Z4732,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2096,(R Z5388 u84 84),Z2096,Z2096⟩,⟨Z2840,Z6302,Z2840,Z2840⟩⟩,⟨⟨(R u70 Z391 70),Z4018,Z7461,(R u70 Z391 70)⟩,⟨Z1516,(R Z4862 u96 96),Z1516,Z1516⟩,⟨(R u45 Z2312 45),(R (R Z5653 u91 91) u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u90 Z2991 90),Z6616,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4270 u84 84),Z7638,(R Z747 u16 16)⟩,⟨Z1784,(R (R Z5002 u76 76) u96 96),Z1784,Z1784⟩,⟨(R u113 Z2514 113),(R Z5769 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 Z3272 64),Z6811,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,(R Z7176 u16 16),(R u65 Z34 65)⟩,⟨Z1128,Z4602,Z1128,Z1128⟩,⟨Z2025,Z5294,Z2025,Z2025⟩,⟨Z2755,Z6012,Z2755,Z2755⟩⟩,⟨⟨(R u70 Z285 70),Z3810,(R Z7363 u16 16),(R u70 Z285 70)⟩,⟨(R u90 Z1286 90),Z4769,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2201,(R Z5408 u84 84),Z2201,Z2201⟩,⟨Z2856,Z6386,Z2856,Z2856⟩⟩,⟨⟨Z455,Z4044,Z7503,Z455⟩,⟨(R u78 Z1555 78),Z4881,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u45 Z2330 45),(R Z5696 u91 91),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3105,Z6739,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4332 u96 96),Z7676,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,(R Z5025 u76 76),Z1856,Z1856⟩,⟨(R u49 Z2530 49),Z5791,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3325,Z6834,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,Z7234,(R u65 Z70 65)⟩,⟨(R u87 Z1181 87),Z4648,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2057,(R Z5318 u84 84),Z2057,Z2057⟩,⟨Z2777,Z6182,Z2777,Z2777⟩⟩,⟨⟨(R Z323 u23 23),Z3847,(R Z7392 u16 16),(R Z323 u23 23)⟩,⟨(R u90 Z1350 90),(R Z4790 u84 84),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2226 107),Z5462,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2887 u128 128),Z6458,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4096 u76 76),Z7546,(R u43 Z531 43)⟩,⟨(R Z1594 u23 23),Z4903,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5721,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u64 Z3169 64),(R Z6766 u16 16),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4496 u91 91),Z7777,(R u90 Z927 90)⟩,⟨Z1881,(R Z5053 u76 76),Z1881,Z1881⟩,⟨(R u49 Z2579 49),Z5816,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3399,Z6865,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3688,(R Z7304 u16 16),Z139⟩,⟨(R u87 Z1197 87),Z4688,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2078,(R Z5369 u84 84),Z2078,Z2078⟩,⟨(R Z2812 u23 23),(R Z6252 u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z363,Z3970,Z7425,Z363⟩,⟨Z1477,Z4811,Z1477,Z1477⟩,⟨(R u43 Z2243 43),Z5483,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z2970 u26 26) u60 60),Z6498,(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u109 Z660 109),Z4220,Z7599,(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z4950 u76 76) u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),Z5749,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3211,Z6789,Z3211,Z3211⟩⟩,⟨⟨Z999,Z4538,Z7808,Z999⟩,⟨(R u109 Z1931 109),Z5220,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2651,Z5841,Z2651,Z2651⟩,⟨Z3465,(R Z7059 u16 16),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,Z7138,(R u65 Z21 65)⟩,⟨Z1099,(R Z4581 u96 96),Z1099,Z1099⟩,⟨(R u70 Z1989 70),(R Z5275 u96 96),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u113 Z2720 113),(R Z5968 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3763,(R Z7330 u16 16),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1227,(R (R Z4739 u76 76) u91 91),Z1227,Z1227⟩,⟨Z2100,(R Z5393 u84 84),Z2100,Z2100⟩,⟨Z2844,Z6320,Z2844,Z2844⟩⟩,⟨⟨(R u70 Z395 70),Z4023,Z7468,(R u70 Z395 70)⟩,⟨Z1521,(R Z4867 u96 96),Z1521,Z1521⟩,⟨(R u109 Z2316 109),(R (R Z5663 u91 91) u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6666,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z755,(R Z4280 u84 84),Z7655,Z755⟩,⟨(R u107 Z1818 107),(R Z5010 u76 76),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),(R Z5774 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u64 Z3279 64),Z6815,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3602,Z7188,(R u1 Z39 1)⟩,⟨(R u70 Z1135 70),Z4614,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z2044,Z5299,Z2044,Z2044⟩,⟨Z2760,(R Z6108 u16 16),Z2760,Z2760⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3817,(R Z7367 u16 16),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u92 (R u90 Z1334 90) 92),Z4775,(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨Z2205,(R Z5414 u84 84),Z2205,Z2205⟩,⟨(R u64 Z2860 64),Z6406,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4054 u76 76),Z7513,(R (R Z480 u14 14) u26 26)⟩,⟨(R u78 Z1565 78),Z4885,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 Z2335 45),(R Z5703 u91 91),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3134 109),(R Z6748 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4352,Z7683,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1862,(R Z5032 u76 76),Z1862,Z1862⟩,⟨(R u113 Z2550 113),Z5797,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3339,Z6850,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,Z7272,(R u1 Z91 1)⟩,⟨(R u87 Z1185 87),Z4656,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2061,(R Z5322 u84 84),Z2061,Z2061⟩,⟨Z2781,Z6214,Z2781,Z2781⟩⟩,⟨⟨(R u87 Z334 87),Z3861,Z7402,(R u87 Z334 87)⟩,⟨(R u90 Z1358 90),(R Z4794 u84 84),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u107 Z2230 107),(R Z5466 u96 96),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2891 u128 128),Z6468,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z567,(R Z4108 u76 76),Z7558,Z567⟩,⟨Z1614,(R Z4928 u76 76),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5730,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3176,(R Z6773 u16 16),Z3176,Z3176⟩⟩,⟨⟨(R Z957 u23 23),(R Z4510 u91 91),Z7783,(R Z957 u23 23)⟩,⟨Z1885,(R Z5199 u84 84),Z1885,Z1885⟩,⟨(R u113 Z2603 113),Z5821,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3418,Z6870,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z159,Z3710,(R Z7309 u16 16),Z159⟩,⟨Z1201,Z4696,Z1201,Z1201⟩,⟨Z2082,(R (R Z5374 u84 84) u96 96),Z2082,Z2082⟩,⟨Z2819,(R Z6264 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R Z378 u16 16),Z3983,Z7429,(R Z378 u16 16)⟩,⟨Z1497,(R Z4845 u91 91),Z1497,Z1497⟩,⟨(R u43 Z2249 43),Z5492,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z2975 124),Z6574,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4230,Z7603,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1754,(R (R Z4956 u76 76) u96 96),Z1754,Z1754⟩,⟨(R u49 Z2496 49),(R Z5755 u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3248,Z6794,Z3248,Z3248⟩⟩,⟨⟨Z1008,Z4549,Z7819,Z1008⟩,⟨Z1955,(R Z5253 u91 91),Z1955,Z1955⟩,⟨Z2660,Z5846,Z2660,Z2660⟩,⟨Z3491,Z7069,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3551,Z7142,(R u65 Z25 65)⟩,⟨Z1106,(R Z4585 u96 96),Z1106,Z1106⟩,⟨Z2002,Z5283,Z2002,Z2002⟩,⟨Z2734,Z5982,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z239 65),Z3769,(R Z7337 u16 16),(R u65 Z239 65)⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z4743 u76 76),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5398 u84 84),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z2848 64),Z6334,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z399,Z4030,Z7477,Z399⟩,⟨(R (R Z1540 u14 14) u26 26),Z4871,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2322 109),(R (R Z5668 u91 91) u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3042 107),Z6682,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z773,(R Z4298 u84 84),Z7661,Z773⟩,⟨(R u107 Z1830 107),(R (R Z5014 u76 76) u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2522,(R Z5779 u96 96),Z2522,Z2522⟩,⟨(R u64 (R Z3287 u60 60) 64),Z6822,(R u64 (R Z3287 u60 60) 64),(R u64 (R Z3287 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3616,Z7206,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1141 70),Z4622,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2049,Z5305,Z2049,Z2049⟩,⟨Z2769,Z6136,Z2769,Z2769⟩⟩,⟨⟨(R u70 Z296 70),Z3823,(R Z7373 u16 16),(R u70 Z296 70)⟩,⟨(R u90 Z1338 90),Z4779,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2213 43),(R Z5452 u91 91),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2870,Z6420,Z2870,Z2870⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4078 u76 76),Z7533,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1576,Z4890,Z1576,Z1576⟩,⟨(R u109 Z2358 109),(R Z5709 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3143 109),Z6755,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z883,Z4366,Z7723,Z883⟩,⟨Z1870,(R Z5041 u76 76),Z1870,Z1870⟩,⟨(R u113 Z2554 113),Z5803,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3382,Z6854,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,(R Z7295 u16 16),(R u65 Z116 65)⟩,⟨(R u87 Z1189 87),Z4666,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2065,(R (R (R Z5353 u84 84) u91 91) u96 96),Z2065,Z2065⟩,⟨Z2785,(R Z6236 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R u87 Z342 87),Z3878,Z7407,(R u87 Z342 87)⟩,⟨(R Z1382 u28 28),(R Z4801 u91 91),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2235 107),(R Z5471 u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2924 113),Z6474,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4120 u76 76),Z7571,(R u45 Z631 45)⟩,⟨(R u64 Z1629 64),(R Z4936 u76 76),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2435,Z5738,Z2435,Z2435⟩,⟨Z3202,Z6779,Z3202,Z3202⟩⟩,⟨⟨(R Z962 u23 23),Z4518,Z7788,(R Z962 u23 23)⟩,⟨Z1889,(R Z5206 u84 84),Z1889,Z1889⟩,⟨(R u113 Z2614 113),Z5826,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3434,Z6875,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z165,Z3719,(R Z7314 u16 16),Z165⟩,⟨Z1215,Z4708,Z1215,Z1215⟩,⟨Z2086,(R (R Z5378 u84 84) u96 96),Z2086,Z2086⟩,⟨(R u87 Z2823 87),(R Z6276 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u70 Z382 70),(R Z3988 u84 84),Z7435,(R u70 Z382 70)⟩,⟨Z1503,Z4853,Z1503,Z1503⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5497,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z2983 124),Z6584,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z4240,Z7612,(R u78 (R u70 Z711 70) 78)⟩,⟨Z1769,(R Z4961 u76 76),Z1769,Z1769⟩,⟨(R u113 Z2506 113),(R Z5760 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3258 u128 128),Z6800,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z1064 u23 23),(R Z4554 u96 96),Z7834,(R Z1064 u23 23)⟩,⟨(R Z1966 u6 6),(R Z5258 u96 96),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u124 Z2671 124),Z5853,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3498,Z7077,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3506,Z7102,(R u1 Z7 1)⟩,⟨(R u87 Z1072 87),(R Z4564 u96 96),Z7844,(R u87 Z1072 87)⟩,⟨(R u70 Z1979 70),Z5267,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u49 Z2694 49),Z5862,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3741,(R Z7320 u16 16),(R (R Z191 u76 76) u84 84)⟩,⟨Z1220,Z4729,Z1220,Z1220⟩,⟨Z2093,(R Z5384 u84 84),Z2093,Z2093⟩,⟨(R u87 Z2832 87),Z6296,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z387,(R Z4011 u96 96),Z7457,Z387⟩,⟨Z1513,(R Z4859 u96 96),Z1513,Z1513⟩,⟨(R u45 Z2301 45),Z5504,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R u90 Z2988 90) 124),Z6592,(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨(R u78 Z720 78),(R Z4254 u84 84),Z7624,(R u78 Z720 78)⟩,⟨Z1780,(R (R Z4997 u76 76) u91 91),Z1780,Z1780⟩,⟨(R u113 Z2511 113),(R Z5766 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3266 64),Z6807,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3561,(R Z7173 u16 16),(R u65 Z30 65)⟩,⟨(R u70 Z1124 70),Z4594,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2018,Z5290,Z2018,Z2018⟩,⟨Z2750,Z6002,Z2750,Z2750⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3797,(R Z7348 u16 16),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1276 u26 26),(R Z4749 u76 76),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2176,(R Z5404 u84 84),Z2176,Z2176⟩,⟨Z2853,Z6368,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z440 65),Z4036,Z7492,(R u65 Z440 65)⟩,⟨(R u90 Z1552 90),Z4877,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u109 Z2327 109),(R Z5681 u91 91),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z6734,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4312 u84 84),Z7669,(R u78 Z807 78)⟩,⟨Z1850,(R (R Z5020 u76 76) u96 96),Z1850,Z1850⟩,⟨(R u49 Z2527 49),(R Z5788 u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3322,Z6830,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3635,Z7223,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u87 Z1178 87),Z4642,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2054,(R (R Z5315 u84 84) u91 91),Z2054,Z2054⟩,⟨Z2774,(R Z6170 u16 16),Z2774,Z2774⟩⟩,⟨⟨Z309,Z3830,(R Z7388 u16 16),Z309⟩,⟨(R u92 (R u90 Z1347 90) 92),(R (R Z4787 u84 84) u91 91),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u43 Z2223 43),Z5457,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2879,Z6438,Z2879,Z2879⟩⟩,⟨⟨(R u43 Z519 43),(R Z4090 u76 76),Z7541,(R u43 Z519 43)⟩,⟨Z1585,Z4897,Z1585,Z1585⟩,⟨(R u109 Z2363 109),(R Z5715 u96 96),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3153,Z6761,Z3153,Z3153⟩⟩,⟨⟨Z906,(R Z4480 u91 91),Z7773,Z906⟩,⟨Z1877,(R Z5049 u76 76),Z1877,Z1877⟩,⟨Z2574,Z5810,Z2574,Z2574⟩,⟨Z3394,Z6861,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,(R Z7301 u16 16),(R u65 Z127 65)⟩,⟨(R u87 Z1194 87),Z4678,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2072,(R (R Z5363 u84 84) u96 96),Z2072,Z2072⟩,⟨(R Z2809 u23 23),(R Z6246 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z353,Z3886,Z7417,Z353⟩,⟨Z1468,Z4806,Z1468,Z1468⟩,⟨(R u107 Z2240 107),Z5477,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2942,Z6484,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4214 u96 96),Z7582,(R u109 (R u78 Z654 78) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z4946 u76 76) u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2484 u128 128),Z5745,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3208 u128 128),Z6786,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z993,Z4532,Z7798,Z993⟩,⟨(R u109 Z1918 109),Z5216,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2647,Z5833,Z2647,Z2647⟩,⟨Z3462,(R Z7054 u16 16),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3522,Z7113,(R u1 Z18 1)⟩,⟨Z1095,(R Z4572 u96 96),Z1095,Z1095⟩,⟨(R u70 Z1985 70),(R Z5271 u96 96),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2714 113),Z5871,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3760,(R Z7326 u16 16),(R u1 Z206 1)⟩,⟨(R Z1224 u23 23),(R Z4734 u76 76),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2097,(R Z5389 u84 84),Z2097,Z2097⟩,⟨Z2841,Z6304,Z2841,Z2841⟩⟩,⟨⟨(R u70 Z392 70),Z4019,Z7462,(R u70 Z392 70)⟩,⟨Z1517,(R Z4863 u96 96),Z1517,Z1517⟩,⟨(R u109 Z2313 109),(R Z5658 u91 91),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,Z6632,Z2999,Z2999⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4274 u84 84) u96 96),Z7652,(R Z748 u16 16)⟩,⟨(R u43 Z1789 43),(R Z5003 u76 76),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),(R Z5770 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 Z3273 64),Z6812,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R Z7179 u16 16),Z35⟩,⟨(R u70 Z1129 70),Z4604,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2028,Z5296,Z2028,Z2028⟩,⟨Z2756,Z6014,Z2756,Z2756⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3811,(R Z7364 u16 16),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u90 Z1287 90),(R Z4772 u91 91),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2202,(R Z5410 u84 84),Z2202,Z2202⟩,⟨(R u64 Z2857 64),Z6394,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z459,Z4046,Z7504,Z459⟩,⟨(R u90 (R u78 Z1562 78) 90),Z4882,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u45 Z2331 45),(R Z5698 u91 91),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3108 45),Z6742,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4342,Z7678,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1857,(R Z5027 u76 76),Z1857,Z1857⟩,⟨(R u49 Z2531 49),Z5792,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3326,Z6835,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,Z7258,(R u65 Z71 65)⟩,⟨(R u87 Z1182 87),Z4650,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2058,(R Z5319 u84 84),Z2058,Z2058⟩,⟨Z2778,Z6186,Z2778,Z2778⟩⟩,⟨⟨Z328,Z3848,(R Z7393 u16 16),Z328⟩,⟨(R u90 Z1351 90),(R Z4791 u84 84),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2227 107),Z5463,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2888 u128 128),Z6460,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4100 u76 76),Z7552,(R u107 Z551 107)⟩,⟨(R Z1596 u23 23),(R (R Z4921 u76 76) u84 84),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5723,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u64 Z3171 64),(R Z6767 u16 16),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u90 Z929 90),(R Z4498 u91 91),Z7778,(R u90 Z929 90)⟩,⟨Z1882,(R Z5056 u76 76),Z1882,Z1882⟩,⟨(R u49 Z2588 49),Z5817,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3412,Z6866,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3691,(R Z7305 u16 16),Z141⟩,⟨(R u87 Z1198 87),Z4690,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2079,(R Z5371 u84 84),Z2079,Z2079⟩,⟨Z2815,(R Z6258 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z372,(R Z3974 u76 76),Z7426,Z372⟩,⟨Z1490,Z4812,Z1490,Z1490⟩,⟨(R u43 Z2244 43),Z5486,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2971 u26 26),Z6518,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u109 Z663 109),Z4222,Z7600,(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z4951 u76 76) u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2491 49),Z5752,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 Z3216 64),Z6790,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z1001,Z4540,Z7809,Z1001⟩,⟨Z1939,Z5221,Z1939,Z1939⟩,⟨(R Z2653 u60 60),Z5842,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3467,(R Z7062 u16 16),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,Z7139,(R u65 Z22 65)⟩,⟨Z1100,(R Z4582 u96 96),Z1100,Z1100⟩,⟨Z1990,(R Z5276 u96 96),Z1990,Z1990⟩,⟨(R u113 Z2725 113),Z5972,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3764,(R Z7334 u16 16),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1230 87),(R Z4740 u76 76),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2101,(R Z5395 u84 84),Z2101,Z2101⟩,⟨(R u64 Z2845 64),Z6325,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z396,Z4024,Z7470,Z396⟩,⟨Z1523,Z4868,Z1523,Z1523⟩,⟨(R u109 Z2317 109),(R (R Z5664 u91 91) u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z6674,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z756,(R Z4288 u84 84),Z7656,Z756⟩,⟨(R u107 Z1819 107),(R Z5011 u76 76),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2519 113),(R Z5775 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u64 Z3280 64),Z6816,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3610,Z7190,(R u1 Z43 1)⟩,⟨Z1136,Z4616,Z1136,Z1136⟩,⟨Z2046,Z5301,Z2046,Z2046⟩,⟨Z2762,Z6118,Z2762,Z2762⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3818,(R Z7368 u16 16),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u92 (R u90 Z1335 90) 92),Z4776,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨Z2206,(R Z5417 u84 84),Z2206,Z2206⟩,⟨Z2863,Z6414,Z2863,Z2863⟩⟩,⟨⟨(R Z483 u26 26),(R Z4056 u76 76),Z7518,(R Z483 u26 26)⟩,⟨Z1572,Z4887,Z1572,Z1572⟩,⟨(R u45 Z2337 45),(R Z5704 u91 91),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3137 109),Z6749,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4356,Z7699,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1863,(R Z5034 u76 76),Z1863,Z1863⟩,⟨(R u113 Z2551 113),Z5798,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3351,Z6851,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3656,Z7283,(R u1 Z100 1)⟩,⟨(R u87 Z1186 87),Z4658,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2062,(R Z5323 u84 84),Z2062,Z2062⟩,⟨Z2782,Z6218,Z2782,Z2782⟩⟩,⟨⟨(R u87 Z336 87),Z3866,Z7403,(R u87 Z336 87)⟩,⟨Z1371,(R Z4795 u84 84),Z1371,Z1371⟩,⟨(R u107 Z2232 107),(R Z5467 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2892 u128 128),Z6469,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4114 u76 76),Z7562,(R Z587 u16 16)⟩,⟨(R u87 Z1618 87),(R Z4932 u76 76),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5731,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3183,(R Z6774 u16 16),Z3183,Z3183⟩⟩,⟨⟨(R Z958 u23 23),(R Z4512 u91 91),Z7784,(R Z958 u23 23)⟩,⟨Z1886,(R Z5200 u84 84),Z1886,Z1886⟩,⟨(R u113 Z2604 113),Z5822,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3420,Z6871,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z160,Z3712,(R Z7311 u16 16),Z160⟩,⟨Z1212,Z4702,Z1212,Z1212⟩,⟨Z2083,(R (R Z5375 u84 84) u96 96),Z2083,Z2083⟩,⟨(R u87 Z2820 87),(R Z6266 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3984,Z7430,(R (R Z379 u6 6) u16 16)⟩,⟨Z1499,(R Z4847 u91 91),Z1499,Z1499⟩,⟨(R u43 Z2251 43),Z5493,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 (R u90 Z2976 90) 124),Z6578,(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4232,Z7606,(R u78 (R u70 Z705 70) 78)⟩,⟨Z1755,(R Z4957 u76 76),Z1755,Z1755⟩,⟨(R u49 Z2499 49),(R Z5756 u96 96),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3250,Z6797,Z3250,Z3250⟩⟩,⟨⟨Z1042,Z4550,Z7820,Z1042⟩,⟨Z1960,(R Z5254 u91 91),Z1960,Z1960⟩,⟨(R u124 Z2662 124),Z5848,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3493,Z7070,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,Z7143,(R u65 Z26 65)⟩,⟨Z1108,(R Z4586 u96 96),Z1108,Z1108⟩,⟨Z2006,Z5284,Z2006,Z2006⟩,⟨Z2737,Z5984,Z2737,Z2737⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3774,(R Z7338 u16 16),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1254,(R Z4744 u76 76),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5399 u84 84),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 Z2849 64),Z6336,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z404,Z4031,Z7479,Z404⟩,⟨(R Z1541 u26 26),Z4872,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2323 109),(R (R Z5670 u91 91) u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3080 124),Z6690,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z774,(R Z4300 u84 84),Z7662,Z774⟩,⟨Z1833,(R (R Z5015 u76 76) u96 96),Z1833,Z1833⟩,⟨(R u49 Z2523 49),(R Z5781 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3317,Z6823,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,Z7211,(R u65 Z63 65)⟩,⟨Z1143,Z4624,Z1143,Z1143⟩,⟨Z2050,Z5306,Z2050,Z2050⟩,⟨Z2770,Z6142,Z2770,Z2770⟩⟩,⟨⟨Z300,Z3824,(R Z7375 u16 16),Z300⟩,⟨(R u90 Z1343 90),Z4780,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2214 43),(R Z5453 u91 91),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2872,Z6422,Z2872,Z2872⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4080 u76 76),Z7534,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1578,Z4892,Z1578,Z1578⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5710 u96 96),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3145 109),Z6756,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z895,Z4368,Z7769,Z895⟩,⟨Z1873,(R Z5043 u76 76),Z1873,Z1873⟩,⟨(R u113 Z2555 113),Z5805,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3388,Z6856,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3674,(R Z7296 u16 16),(R u65 Z117 65)⟩,⟨(R u87 Z1190 87),Z4667,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2066,(R (R Z5358 u84 84) u91 91),Z2066,Z2066⟩,⟨Z2786,(R Z6238 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R u87 Z343 87),Z3880,Z7408,(R u87 Z343 87)⟩,⟨(R Z1383 u28 28),Z4802,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2236 107),(R Z5472 u96 96),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2928 113),Z6476,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4194,Z7572,(R u45 Z634 45)⟩,⟨(R u64 Z1634 64),(R (R Z4937 u76 76) u84 84),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R Z2457 u16 16),Z5739,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3204,Z6780,Z3204,Z3204⟩⟩,⟨⟨(R u87 Z981 87),Z4520,Z7789,(R u87 Z981 87)⟩,⟨Z1890,(R Z5207 u84 84),Z1890,Z1890⟩,⟨(R u113 Z2616 113),Z5827,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3436,Z6878,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z174,Z3724,(R Z7315 u16 16),Z174⟩,⟨Z1216,Z4714,Z1216,Z1216⟩,⟨Z2087,(R (R Z5380 u84 84) u96 96),Z2087,Z2087⟩,⟨Z2827,(R Z6278 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u70 Z383 70),(R Z4004 u91 91),Z7453,(R u70 Z383 70)⟩,⟨Z1505,Z4854,Z1505,Z1505⟩,⟨(R u107 Z2273 107),Z5498,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z2984 124),Z6585,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4246,Z7614,(R u78 (R u70 Z712 70) 78)⟩,⟨Z1771,(R Z4962 u76 76),Z1771,Z1771⟩,⟨(R u113 Z2507 113),(R Z5761 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3260 u128 128),Z6801,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z1065 u23 23),(R Z4556 u96 96),Z7835,(R Z1065 u23 23)⟩,⟨(R Z1967 u6 6),Z5259,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2677 u84 84),Z5855,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3500,Z7078,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38987 ok38987)
