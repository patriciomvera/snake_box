import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s35829 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 210255) (lf 15961199507464) (lf 3589)) (node (lf 14641550885) (lf 16521171361876) (lf 15968447265852) (lf 14641550885)) (node (lf 14114132549) (lf 22562230302) (lf 14114132549) (lf 14114132549)) (node (lf 29153899) (lf 13769684058158) (lf 29153899) (lf 29153899))) (node (node (lf 5921439234722948) (lf 215423) (lf 6485213532145678) (lf 5921439234722948)) (node (lf 5480322201191731216) (lf 6415394811697168) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 10892384785) (lf 33317483550) (lf 10892384785) (lf 10892384785)) (node (lf 63299305) (lf 17070110579764) (lf 63299305) (lf 63299305))) (node (node (lf 109189) (lf 25812566046) (lf 8386959298296868) (lf 109189)) (node (lf 8668024526163094) (lf 8458287431325712) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 111255) (lf 16515252381736) (lf 111255) (lf 111255)) (node (lf 65399513) (lf 15421642156090) (lf 65399513) (lf 65399513))) (node (node (lf 12529537205382) (lf 33337176116) (lf 8597242509288496) (lf 12529537205382)) (node (lf 17062723103) (lf 12527360043032) (lf 17062723103) (lf 17062723103)) (node (lf 124579) (lf 14591636564012) (lf 124579) (lf 124579)) (node (lf 213279) (lf 8742244364378188) (lf 213279) (lf 213279)))) (node (node (node (lf 18094597) (lf 210267) (lf 12113699413004) (lf 18094597)) (node (lf 23801976485) (lf 17488084270200) (lf 8176268870715454) (lf 23801976485)) (node (lf 29178038921) (lf 13217241782302) (lf 29178038921) (lf 29178038921)) (node (lf 63298253) (lf 17070110579758) (lf 63298253) (lf 63298253))) (node (node (lf 73231) (lf 13426105548816) (lf 8175850111400974) (lf 73231)) (node (lf 16518490706064) (lf 15412515331088) (lf 16518490706064) (lf 16518490706064)) (node (lf 15192072721) (lf 17481623703582) (lf 15192072721) (lf 15192072721)) (node (lf 30729779) (lf 17479207777334) (lf 30729779) (lf 30729779))) (node (node (lf 48575113) (lf 34142485534) (lf 6697285060158502) (lf 48575113)) (node (lf 7664325145) (lf 11565283687448) (lf 7664325145) (lf 7664325145)) (node (lf 59093717) (lf 17477328729128) (lf 59093717) (lf 59093717)) (node (lf 66973375) (lf 7473131447949376) (lf 66973375) (lf 66973375))) (node (node (lf 7663276581) (lf 30115938362) (lf 7331429738380336) (lf 7663276581)) (node (lf 34141732534) (lf 8456776676568088) (lf 34141732534) (lf 34141732534)) (node (lf 62245573) (lf 16515789255724) (lf 62245573) (lf 62245573)) (node (lf 199979) (lf 8953903038656608) (lf 199979) (lf 199979)))) (node (node (node (lf 52236935) (lf 201065) (lf 22295890956) (lf 52236935)) (node (lf 14914708015) (lf 8947295231422480) (lf 14914708015) (lf 14914708015)) (node (lf 14649952781) (lf 28476202014) (lf 14649952781) (lf 14649952781)) (node (lf 17074789935) (lf 17479207775284) (lf 17074789935) (lf 17074789935))) (node (node (lf 74257) (lf 26212318232) (lf 6696735035905060) (lf 74257)) (node (lf 15717393957) (lf 6767925729979408) (lf 15717393957) (lf 15717393957)) (node (lf 32401365649) (lf 17484844941342) (lf 32401365649) (lf 32401365649)) (node (lf 65399525) (lf 8458292531599414) (lf 65399525) (lf 65399525))) (node (node (lf 25461265) (lf 14179340426284) (lf 8389845784776742) (lf 25461265)) (node (lf 33468797593) (lf 11565286838296) (lf 33468797593) (lf 33468797593)) (node (lf 63051) (lf 7895340694935592) (lf 63051) (lf 63051)) (node (lf 65397473) (lf 8952249476235328) (lf 65397473) (lf 65397473))) (node (node (lf 24876765861) (lf 15418975371328) (lf 8386548860481586) (lf 24876765861)) (node (lf 35395) (lf 7894513913724952) (lf 35395) (lf 35395)) (node (lf 60657319) (lf 7262022529488940) (lf 60657319) (lf 60657319)) (node (lf 220469) (lf 5992631513925640) (lf 220469) (lf 220469)))) (node (node (node (lf 4758337233298133510) (lf 202101) (lf 23906509836) (lf 4758337233298133510)) (node (lf 15179472429) (lf 6063276210278416) (lf 15179472429) (lf 15179472429)) (node (lf 6020685853485732934) (lf 24442858526) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 15195755089) (lf 14045636759604) (lf 15195755089) (lf 15195755089))) (node (node (lf 12853769) (lf 17064347627544) (lf 6697697108586532) (lf 12853769)) (node (lf 24878343847) (lf 7190825392963600) (lf 24878343847) (lf 24878343847)) (node (lf 11970670340647506) (lf 22563806248) (lf 11970670340647506) (lf 11970670340647506)) (node (lf 64868023) (lf 15418957791290) (lf 64868023) (lf 64868023))) (node (node (lf 23264053893) (lf 33337176110) (lf 15965762910250) (lf 23264053893)) (node (lf 8740173357) (lf 7259820821862424) (lf 8740173357) (lf 8740173357)) (node (lf 58987) (lf 23099104300) (lf 58987) (lf 58987)) (node (lf 206089) (lf 8458844703336520) (lf 206089) (lf 206089))) (node (node (lf 14376787499) (lf 17069324955720) (lf 7331430812122168) (lf 14376787499)) (node (lf 8036632797480068) (lf 7895475986406424) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 32407670473) (lf 8953896059334700) (lf 32407670473) (lf 32407670473)) (node (lf 215361) (lf 6907837511914504) (lf 215361) (lf 215361))))) (node (node (node (node (lf 4650039322884967428) (lf 218447) (lf 7331424369671176) (lf 4650039322884967428)) (node (lf 8200149541) (lf 17483234322467) (lf 14319978842172) (lf 8200149541)) (node (lf 5912387943877872708) (lf 13766462820382) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62248619) (lf 15418957791278) (lf 62248619) (lf 62248619))) (node (node (lf 7048439728771718) (lf 11221713563664) (lf 11426507803662) (lf 7048439728771718)) (node (lf 32392960681) (lf 7189451003418640) (lf 32392960681) (lf 32392960681)) (node (lf 15192072783) (lf 14182002491422) (lf 15192072783) (lf 15192072783)) (node (lf 32409232049) (lf 17070915889204) (lf 32409232049) (lf 32409232049))) (node (node (lf 14430743) (lf 27423184926) (lf 8317827504185380) (lf 14430743)) (node (lf 8739122741) (lf 7895474912664592) (lf 8739122741) (lf 8739122741)) (node (lf 33074285718) (lf 6767928951204904) (lf 33074285718) (lf 33074285718)) (node (lf 8777846451450040) (lf 17072526508090) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 15829951136902) (lf 13426115510326) (lf 7331017421516848) (lf 15829951136902)) (node (lf 8471207455) (lf 14039194298392) (lf 8471207455) (lf 8471207455)) (node (lf 30724709) (lf 12530045447212) (lf 30724709) (lf 30724709)) (node (lf 220447) (lf 8951426721556558) (lf 220447) (lf 220447)))) (node (node (node (lf 51712645) (lf 211297) (lf 11704333781004) (lf 51712645)) (node (lf 23667758244) (lf 10464699887632) (lf 8389849006002238) (lf 23667758244)) (node (lf 7614145052117128) (lf 14591636559902) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62245549) (lf 17484844941358) (lf 62245549) (lf 62245549))) (node (node (lf 10611334667) (lf 14590444349456) (lf 8389842563551246) (lf 10611334667)) (node (lf 7932765715) (lf 12526286301200) (lf 7932765715) (lf 7932765715)) (node (lf 28105874065) (lf 17069842143262) (lf 28105874065) (lf 28105874065)) (node (lf 33081648818) (lf 7472305472045110) (lf 33081648818) (lf 33081648818))) (node (node (lf 8138255) (lf 13216730873896) (lf 8175441015762982) (lf 8138255)) (node (lf 16257413673) (lf 12527360031768) (lf 16257413673) (lf 16257413673)) (node (lf 59093705) (lf 7472303592996904) (lf 59093705) (lf 59093705)) (node (lf 130801) (lf 8950875086690368) (lf 130801) (lf 130801))) (node (node (lf 14103628297) (lf 33337176122) (lf 8598067143015472) (lf 14103628297)) (node (lf 17071673) (lf 13764315345944) (lf 17071673) (lf 17071673)) (node (lf 60132005) (lf 7261197895761964) (lf 60132005) (lf 60132005)) (node (lf 216365) (lf 12112894105608) (lf 216365) (lf 216365)))) (node (node (node (lf 43855495) (lf 199021) (lf 12667215434764) (lf 43855495)) (node (lf 14910510631) (lf 19340999696) (lf 14910510631) (lf 14910510631)) (node (lf 5984586550283113484) (lf 34124356638) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 34288819919) (lf 27669328948) (lf 34288819919) (lf 34288819919))) (node (node (lf 10876100109) (lf 26212329496) (lf 8385584908751908) (lf 10876100109)) (node (lf 15719492133) (lf 8456775602826256) (lf 15719492133) (lf 15719492133)) (node (lf 32405562001) (lf 11842312230952) (lf 32405562001) (lf 32405562001)) (node (lf 126583) (lf 7895892329801782) (lf 126583) (lf 126583))) (node (node (lf 26147) (lf 17477875334188) (lf 8315629286219818) (lf 26147)) (node (lf 17067308306584) (lf 7048439709847576) (lf 17067308306584) (lf 17067308306584)) (node (lf 24422989) (lf 8458428091505704) (lf 24422989) (lf 24422989)) (node (lf 197891) (lf 7262026287585352) (lf 197891) (lf 197891))) (node (node (lf 31321313957) (lf 16518473614912) (lf 16379155085362) (lf 31321313957)) (node (lf 11428729413) (lf 7191376222523416) (lf 11428729413) (lf 11428729413)) (node (lf 16267923017) (lf 8458428628376620) (lf 16267923017) (lf 16267923017)) (node (lf 219447) (lf 6907425195051016) (lf 219447) (lf 219447)))) (node (node (node (lf 27015844487) (lf 213369) (lf 25517651980) (lf 27015844487)) (node (lf 15183667759) (lf 11564214669328) (lf 15183667759) (lf 15183667759)) (node (lf 28105870991) (lf 14592978742302) (lf 28105870991) (lf 28105870991)) (node (lf 15195230769) (lf 16519547359284) (lf 15195230769) (lf 15195230769))) (node (node (lf 23794622089) (lf 22591328286) (lf 8386546981433380) (lf 23794622089)) (node (lf 25684176535) (lf 8457462797598736) (lf 25684176535) (lf 25684176535)) (node (lf 64334533) (lf 14591099690024) (lf 64334533) (lf 64334533)) (node (lf 13237654830239832) (lf 14045636759610) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 8033879178167428) (lf 25812566068) (lf 8175853869497386) (lf 8033879178167428)) (node (lf 21723557161004) (lf 8737564460603416) (lf 21723557161004) (lf 21723557161004)) (node (lf 120549) (lf 13766999694380) (lf 120549) (lf 120549)) (node (lf 203021) (lf 8952250549977160) (lf 203021) (lf 203021))) (node (node (lf 5372024290913567754) (lf 15420585984076) (lf 8598068216757304) (lf 5372024290913567754)) (node (lf 54366919) (lf 7895888303269912) (lf 54366919) (lf 54366919)) (node (lf 33481411241) (lf 27400366126) (lf 33481411241) (lf 33481411241)) (node (lf 198981) (lf 12112897269768) (lf 198981) (lf 198981))))) (node (node (node (node (lf 83591) (lf 212309) (lf 7331836686534664) (lf 83591)) (node (lf 14645748269) (lf 16522790363232) (lf 15970863194172) (lf 14645748269)) (node (lf 28104298181) (lf 15415736553502) (lf 28104298181) (lf 28104298181)) (node (lf 12814822679300140) (lf 14183076237358) (lf 12814822679300140) (lf 12814822679300140))) (node (node (lf 11279883) (lf 11566787350544) (lf 6697144399978510) (lf 11279883)) (node (lf 25950507665) (lf 8456088408053776) (lf 25950507665) (lf 25950507665)) (node (lf 15187876425) (lf 17068231524382) (lf 15187876425) (lf 15187876425)) (node (lf 63298225) (lf 17484844941364) (lf 63298225) (lf 63298225))) (node (node (lf 48049799) (lf 28505319454) (lf 8601226628356132) (lf 48049799)) (node (lf 8739122729) (lf 8740312165951504) (lf 8739122729) (lf 8739122729)) (node (lf 31765077) (lf 8949360036965416) (lf 31765077) (lf 31765077)) (node (lf 125677) (lf 7191381591232576) (lf 125677) (lf 125677))) (node (node (lf 5513169417) (lf 16517144830006) (lf 8597654826151984) (lf 5513169417)) (node (lf 17062194735) (lf 16513104898072) (lf 17062194735) (lf 17062194735)) (node (lf 28625445) (lf 7471616935095340) (lf 28625445) (lf 28625445)) (node (lf 207141) (lf 8742244632813646) (lf 207141) (lf 207141)))) (node (node (node (lf 69127) (lf 218465) (lf 22027454476) (lf 69127)) (node (lf 31721609892) (lf 6765864145661968) (lf 8601367556971582) (lf 31721609892)) (node (lf 8177645701662856) (lf 17477865592862) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 122479) (lf 13218583964724) (lf 122479) (lf 122479))) (node (node (lf 4866634042318787590) (lf 15412515341840) (lf 6696460157996068) (lf 4866634042318787590)) (node (lf 32528492194) (lf 14038120556560) (lf 32528492194) (lf 32528492194)) (node (lf 32405562063) (lf 17070110579742) (lf 32405562063) (lf 32405562063)) (node (lf 16271067733) (lf 8950049110786102) (lf 16271067733) (lf 16271067733))) (node (node (lf 17055257) (lf 17068646789160) (lf 15965226039334) (lf 17055257)) (node (lf 25952611993) (lf 14039194287128) (lf 25952611993) (lf 25952611993)) (node (lf 56988313) (lf 8950047231737896) (lf 56988313) (lf 56988313)) (node (lf 66974433) (lf 8739906291539008) (lf 66974433) (lf 66974433))) (node (node (lf 14107824649) (lf 13769684059712) (lf 8319478382252080) (lf 14107824649)) (node (lf 17070641) (lf 15413589079064) (lf 17070641) (lf 17070641)) (node (lf 29150759) (lf 8738941534502956) (lf 29150759) (lf 29150759)) (node (lf 198961) (lf 13487288883208) (lf 198961) (lf 198961)))) (node (node (node (lf 9808646661) (lf 209263) (lf 15965762901004) (lf 9808646661)) (node (lf 8468057615) (lf 13763241589776) (lf 8468057615) (lf 8468057615)) (node (lf 54631108) (lf 26862446622) (lf 54631108) (lf 54631108)) (node (lf 17487022118118) (lf 13769684058164) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 12853775) (lf 13426107645976) (lf 8174890991509540) (lf 12853775)) (node (lf 93751) (lf 13763241604112) (lf 93751) (lf 93751)) (node (lf 8459670569719952) (lf 7048716735240232) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 65400563) (lf 8741141899952182) (lf 65400563) (lf 65400563))) (node (node (lf 91811) (lf 42759214) (lf 12667216490538) (lf 91811)) (node (lf 8471737899) (lf 8948395816800280) (lf 8471737899) (lf 8471737899)) (node (lf 48671) (lf 8740315387177000) (lf 48671) (lf 48671)) (node (lf 206083) (lf 8739769926326344) (lf 206083) (lf 206083))) (node (node (lf 31319216777) (lf 17480559688768) (lf 13081412925496) (lf 31319216777)) (node (lf 30789702341) (lf 8458013627158552) (lf 30789702341) (lf 30789702341)) (node (lf 16270021161) (lf 8458840945240108) (lf 16270021161) (lf 16270021161)) (node (lf 220475) (lf 6203875186985992) (lf 220475) (lf 220475)))) (node (node (node (lf 20573393541) (lf 219513) (lf 31703726092) (lf 20573393541)) (node (lf 15183667757) (lf 7259544870211600) (lf 15183667757) (lf 15183667757)) (node (lf 27971652750) (lf 17479207775262) (lf 27971652750) (lf 27971652750)) (node (lf 12955629021876272) (lf 14595931543604) (lf 12955629021876272) (lf 12955629021876272))) (node (node (lf 23660403848) (lf 42753054) (lf 14315683870756) (lf 23660403848)) (node (lf 25683650215) (lf 7261743893483536) (lf 25683650215) (lf 25683650215)) (node (lf 61017) (lf 17477328722984) (lf 61017) (lf 61017)) (node (lf 13237654827085880) (lf 17069305270330) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 5298136284355380230) (lf 27423184948) (lf 8317828309491754) (lf 5298136284355380230)) (node (lf 8740697647) (lf 13214557428760) (lf 8740697647) (lf 8740697647)) (node (lf 120551) (lf 15416273427500) (lf 120551) (lf 120551)) (node (lf 203023) (lf 8458432923343948) (lf 203023) (lf 203023))) (node (node (lf 61429410) (lf 17069861826636) (lf 8317830188539960) (lf 61429410)) (node (lf 54365831) (lf 8459662894612504) (lf 54365831) (lf 54365831)) (node (lf 33481396905) (lf 33317480494) (lf 33481396905) (lf 33481396905)) (node (lf 206151) (lf 7330599735944200) (lf 206151) (lf 206151))))) (node (node (node (node (lf 3412485) (lf 210263) (lf 8388192490790920) (lf 3412485)) (node (lf 14641547789) (lf 17484863044704) (lf 16386402865212) (lf 14641547789)) (node (lf 31325523593) (lf 23097530398) (lf 31325523593) (lf 31325523593)) (node (lf 12814822677714988) (lf 17481623703598) (lf 12814822677714988) (lf 12814822677714988))) (node (node (lf 4830535838627795972) (lf 13424763366416) (lf 8386544028643342) (lf 4830535838627795972)) (node (lf 13217941246096) (lf 12526286298128) (lf 13217941246096) (lf 13217941246096)) (node (lf 15187876369) (lf 14595394670622) (lf 15187876369) (lf 15187876369)) (node (lf 32407659185) (lf 13218583966774) (lf 32407659185) (lf 32407659185))) (node (node (lf 9857679021583368) (lf 32263430174) (lf 6486041387098150) (lf 9857679021583368)) (node (lf 16255315481) (lf 8952243033784336) (lf 16255315481) (lf 16255315481)) (node (lf 25473561) (lf 14591099696168) (lf 25473561) (lf 25473561)) (node (lf 13449173917023294) (lf 8458018995867712) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 14105727527) (lf 25812566074) (lf 15966568216624) (lf 14105727527)) (node (lf 50429622) (lf 7190139271932952) (lf 50429622) (lf 50429622)) (node (lf 62247653) (lf 13217241789484) (lf 62247653) (lf 62247653)) (node (lf 202023) (lf 8742245438120020) (lf 202023) (lf 202023)))) (node (node (node (lf 18619911) (lf 200035) (lf 15964957591564) (lf 18619911)) (node (lf 14911036971) (lf 7469551592681488) (lf 8600957656027216) (lf 14911036971)) (node (lf 10891859525) (lf 25786604574) (lf 10891859525) (lf 10891859525)) (node (lf 17075330639) (lf 14592978742324) (lf 17075330639) (lf 17075330639))) (node (node (lf 27686674054) (lf 17068640497680) (lf 6204153822991396) (lf 27686674054)) (node (lf 7664330277) (lf 16512031156240) (lf 7664330277) (lf 7664330277)) (node (lf 32401365705) (lf 17070915889182) (lf 32401365705) (lf 32401365705)) (node (lf 13096641922902068) (lf 8458017653690422) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 25461279) (lf 13424770706476) (lf 8175853332626470) (lf 25461279)) (node (lf 33468804761) (lf 16513104886808) (lf 33468804761) (lf 33468804761)) (node (lf 47691) (lf 7895065817026600) (lf 47691) (lf 47691)) (node (lf 127681) (lf 8740318608402496) (lf 127681) (lf 127681))) (node (node (lf 31317118629) (lf 14182024780864) (lf 8601365677923376) (lf 31317118629)) (node (lf 50691769) (lf 7050088977301528) (lf 50691769) (lf 50691769)) (node (lf 61197991) (lf 7895066353897516) (lf 61197991) (lf 61197991)) (node (lf 197939) (lf 6694807132445704) (lf 197939) (lf 197939)))) (node (node (node (lf 4757210232804084740) (lf 216433) (lf 23638073356) (lf 4757210232804084740)) (node (lf 5444222897855681550) (lf 15412515322896) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 31730014916) (lf 30089963550) (lf 31730014916) (lf 31730014916)) (node (lf 123505) (lf 15418957791284) (lf 123505) (lf 123505))) (node (node (lf 10876099081) (lf 15415080173592) (lf 6697284791723044) (lf 10876099081)) (node (lf 5588619561984091174) (lf 16512031159312) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 42515) (lf 7893141671663656) (lf 42515) (lf 42515)) (node (lf 66973427) (lf 13769684058170) (lf 66973427) (lf 66973427))) (node (node (lf 5262036981152760836) (lf 27431573550) (lf 8597654020845610) (lf 5262036981152760836)) (node (lf 11056284949313074) (lf 11840166320152) (lf 11056284949313074) (lf 11056284949313074)) (node (lf 59093200) (lf 8952246255009832) (lf 59093200) (lf 59093200)) (node (lf 222127) (lf 8458432386473032) (lf 222127) (lf 222127))) (node (node (lf 8175442375036040) (lf 14595423774792) (lf 16242520913976) (lf 8175442375036040)) (node (lf 8036632798268098) (lf 7895338547451928) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 6489131342348980264) (lf 8741140557774892) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 201023) (lf 7329775102217224) (lf 201023) (lf 201023)))) (node (node (node (lf 22722978441) (lf 213919) (lf 15969252575244) (lf 22722978441)) (node (lf 15183667729) (lf 8737288508952592) (lf 15183667729) (lf 15183667729)) (node (lf 107089) (lf 27669328926) (lf 107089) (lf 107089)) (node (lf 32409246441) (lf 17482160576564) (lf 32409246441) (lf 32409246441))) (node (node (lf 27963499144) (lf 24470383646) (lf 16789594470436) (lf 27963499144)) (node (lf 33201942183) (lf 8950593766330384) (lf 33201942183) (lf 33201942183)) (node (lf 60951) (lf 14041341782056) (lf 60951) (lf 60951)) (node (lf 65400553) (lf 15420568410170) (lf 65400553) (lf 65400553))) (node (node (lf 5299825684776764422) (lf 30115938356) (lf 6486180168229936) (lf 5299825684776764422)) (node (lf 8740695583) (lf 15413589072920) (lf 8740695583) (lf 8740695583)) (node (lf 124651) (lf 23100680236) (lf 124651) (lf 124651)) (node (lf 214297) (lf 8951426453121100) (lf 214297) (lf 214297))) (node (node (lf 6588487181) (lf 17070121873486) (lf 8600954434801720) (lf 6588487181)) (node (lf 14112034373) (lf 8953343619162136) (lf 14112034373) (lf 14112034373)) (node (lf 8741766846058664) (lf 17066889341998) (lf 8741766846058664) (lf 8741766846058664)) (node (lf 216393) (lf 8175436989231112) (lf 216393) (lf 216393)))))) (node (node (node (node (node (lf 5637) (lf 213327) (lf 16236078462984) (lf 5637)) (node (lf 8199099917) (lf 16521179750484) (lf 16243326221372) (lf 8199099917)) (node (lf 10890807817) (lf 12529507520542) (lf 10890807817) (lf 10890807817)) (node (lf 28628523) (lf 14044563013678) (lf 28628523) (lf 28628523))) (node (node (lf 7047339141565572) (lf 217471) (lf 11289068849166) (lf 7047339141565572)) (node (lf 5480322201191206928) (lf 11839092578320) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 13040393801) (lf 34124362782) (lf 13040393801) (lf 13040393801)) (node (lf 32409244369) (lf 17482429013044) (lf 32409244369) (lf 32409244369))) (node (node (lf 55652484) (lf 26222821406) (lf 8598065532402724) (lf 55652484)) (node (lf 8668436978551958) (lf 8739762410133520) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 126663) (lf 17065010292776) (lf 126663) (lf 126663)) (node (lf 65399481) (lf 16521157978170) (lf 65399481) (lf 65399481))) (node (node (lf 15829951401634) (lf 34134096948) (lf 12668021796912) (lf 15829951401634)) (node (lf 8471211567) (lf 20416325656) (lf 8471211567) (lf 8471211567)) (node (lf 8530729332999330) (lf 15416273430572) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 215327) (lf 8953350598484044) (lf 215327) (lf 215327)))) (node (node (node (lf 18106885) (lf 212315) (lf 19074653196) (lf 18106885)) (node (lf 31856089771) (lf 10464695693328) (lf 8387375104821310) (lf 31856089771)) (node (lf 31325522569) (lf 13766999693342) (lf 31325522569) (lf 31325522569)) (node (lf 63298221) (lf 15421642156078) (lf 63298221) (lf 63298221))) (node (node (lf 6316368399) (lf 13770105589776) (lf 8386956345506830) (lf 6316368399)) (node (lf 91699) (lf 16512031153168) (lf 91699) (lf 91699)) (node (lf 6056784125626454032) (lf 14595931543582) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 64875251) (lf 7050093003833398) (lf 64875251) (lf 64875251))) (node (node (lf 56963721) (lf 11842341328936) (lf 12666679619622) (lf 56963721)) (node (lf 16255314473) (lf 11840162642968) (lf 16255314473) (lf 16255314473)) (node (lf 56994505) (lf 7050091124785192) (lf 56994505) (lf 56994505)) (node (lf 66969279) (lf 7895343916161088) (lf 66969279) (lf 66969279))) (node (node (lf 14105727525) (lf 32255041594) (lf 8175854674803760) (lf 14105727525)) (node (lf 66682550) (lf 8738251655375896) (lf 66682550) (lf 66682550)) (node (lf 62245541) (lf 17065547166764) (lf 62245541) (lf 62245541)) (node (lf 207147) (lf 8953905186140272) (lf 207147) (lf 207147)))) (node (node (node (lf 39657095) (lf 202089) (lf 15965226028044) (lf 39657095)) (node (lf 14911036943) (lf 11564209945616) (lf 14911036943) (lf 14911036943)) (node (lf 5984586550283113540) (lf 30089960478) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 6597710796861000750) (lf 25786610740) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 2285640201) (lf 11841667356696) (lf 7330053738222628) (lf 2285640201)) (node (lf 8202250789) (lf 7190138198191120) (lf 8202250789) (lf 8202250789)) (node (lf 32405562057) (lf 17074673999902) (lf 32405562057) (lf 32405562057)) (node (lf 65399509) (lf 8950873744513078) (lf 65399509) (lf 65399509))) (node (node (lf 18979) (lf 15416291016748) (lf 12117460672554) (lf 18979)) (node (lf 13219017609368) (lf 6415121007530008) (lf 13219017609368) (lf 13219017609368)) (node (lf 12182189159523402) (lf 8458290652551208) (lf 12182189159523402) (lf 12182189159523402)) (node (lf 65397441) (lf 8742242753765440) (lf 65397441) (lf 65397441))) (node (node (lf 23800924809) (lf 15419385626688) (lf 8597655094587442) (lf 23800924809)) (node (lf 101059) (lf 8457463871340568) (lf 101059) (lf 101059)) (node (lf 8671741968485542) (lf 7895341231806508) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 210231) (lf 6485212726839304) (lf 210231) (lf 210231)))) (node (node (node (lf 4758337233298133508) (lf 209269) (lf 24711819276) (lf 4758337233298133508)) (node (lf 8737021481) (lf 11564211523600) (lf 8737021481) (lf 8737021481)) (node (lf 6020121941324106766) (lf 13218583964702) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 15195755057) (lf 14183076237364) (lf 15195755057) (lf 15195755057))) (node (node (lf 21242377) (lf 17068642594840) (lf 7331015810904100) (lf 21242377)) (node (lf 24878343831) (lf 7261194137665552) (lf 24878343831) (lf 24878343831)) (node (lf 11970669802988612) (lf 13216704912424) (lf 11970669802988612) (lf 11970669802988612)) (node (lf 8953906156129462) (lf 16518473613370) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 30781297317) (lf 34142485550) (lf 16240641865770) (lf 30781297317)) (node (lf 8202775085) (lf 7470927055968280) (lf 8202775085) (lf 8202775085)) (node (lf 54851) (lf 12530044394540) (lf 54851) (lf 54851)) (node (lf 208137) (lf 8951425916250184) (lf 208137) (lf 208137))) (node (node (lf 5370334616419582986) (lf 14183643782220) (lf 8175855748545592) (lf 5370334616419582986)) (node (lf 101959) (lf 8458425944022040) (lf 101959) (lf 101959)) (node (lf 33481412297) (lf 24441808942) (lf 33481412297) (lf 33481412297)) (node (lf 217409) (lf 7330049980126216) (lf 217409) (lf 217409))))) (node (node (node (node (lf 69253) (lf 221519) (lf 8175849306094600) (lf 69253)) (node (lf 6588484109) (lf 17483234322499) (lf 15969252575292) (lf 6588484109)) (node (lf 5911824443228325896) (lf 14041341775902) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62772907) (lf 16518473613358) (lf 62772907) (lf 62772907))) (node (node (lf 7048439728771716) (lf 13420736819216) (lf 11701385712654) (lf 7048439728771716)) (node (lf 25950509713) (lf 7259819748120592) (lf 25950509713) (lf 25950509713)) (node (lf 13040393745) (lf 14594320924702) (lf 13040393745) (lf 13040393745)) (node (lf 63298281) (lf 17483234322484) (lf 63298281) (lf 63298281))) (node (node (lf 14433815) (lf 27431573534) (lf 8599302482993188) (lf 14433815)) (node (lf 7664855593) (lf 8951006083193872) (lf 7664855593) (lf 7664855593)) (node (lf 111193) (lf 7471616398224424) (lf 111193) (lf 111193)) (node (lf 33355379) (lf 17484844941370) (lf 33355379) (lf 33355379))) (node (node (lf 86569) (lf 14594749278262) (lf 8175442357940272) (lf 86569)) (node (lf 17062196783) (lf 14176633776152) (lf 17062196783) (lf 17062196783)) (node (lf 27576901) (lf 6767929488075820) (lf 27576901) (lf 27576901)) (node (lf 198949) (lf 8459670142369870) (lf 198949) (lf 198949)))) (node (node (node (lf 84613) (lf 213345) (lf 12116652214284) (lf 84613)) (node (lf 16241464267940) (lf 10464701460496) (lf 8600955240108094) (lf 16241464267940)) (node (lf 8177095005538440) (lf 15416273426462) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 31869737645) (lf 17074673999918) (lf 31869737645) (lf 31869737645))) (node (node (lf 10611334663) (lf 14594739316752) (lf 6203878945082404) (lf 10611334663)) (node (lf 15450532403) (lf 19342583824) (lf 15450532403) (lf 15450532403)) (node (lf 30253883081) (lf 17482160576542) (lf 30253883081) (lf 30253883081)) (node (lf 125557) (lf 7894517940256822) (lf 125557) (lf 125557))) (node (node (lf 16530959) (lf 15415754145832) (lf 13078997006374) (lf 16530959)) (node (lf 16257413657) (lf 20416314392) (lf 16257413657) (lf 16257413657)) (node (lf 65389273) (lf 7894516061208616) (lf 65389273) (lf 65389273)) (node (lf 130785) (lf 7473268886903872) (lf 130785) (lf 130785))) (node (node (lf 7663276553) (lf 34134096954) (lf 8177091625394224) (lf 7663276553)) (node (lf 17071665) (lf 14039194301464) (lf 17071665) (lf 17071665)) (node (lf 118375) (lf 7472304129867820) (lf 118375) (lf 118375)) (node (lf 216367) (lf 12662652016648) (lf 216367) (lf 216367)))) (node (node (node (lf 52252295) (lf 203117) (lf 22832763916) (lf 52252295)) (node (lf 8468059663) (lf 12526286289936) (lf 8468059663) (lf 8468059663)) (node (lf 5984586550283110412) (lf 24441808926) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 34288293583) (lf 28476208180) (lf 34288293583) (lf 34288293583))) (node (node (lf 4464137) (lf 21917365272) (lf 6486041118662692) (lf 4464137)) (node (lf 10844766130432562) (lf 8738250581634064) (lf 10844766130432562) (lf 10844766130432562)) (node (lf 8459670569720008) (lf 6415398032922664) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 33354359) (lf 8458842287417398) (lf 33354359) (lf 33354359))) (node (node (lf 84643) (lf 17480964701228) (lf 8597104265027626) (lf 84643)) (node (lf 8738943295639704) (lf 7892864646271000) (lf 8738943295639704) (lf 8738943295639704)) (node (lf 49759) (lf 8739903070313512) (lf 49759) (lf 49759)) (node (lf 199555) (lf 7473132521691208) (lf 199555) (lf 199555))) (node (node (lf 31317117577) (lf 16518897262656) (lf 16791473518642) (lf 31317117577)) (node (lf 5840188786643076100) (lf 7261744967225368) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 16270021221) (lf 8739903607184428) (lf 16270021221) (lf 16270021221)) (node (lf 220471) (lf 7329637663262728) (lf 220471) (lf 220471)))) (node (node (node (lf 22722974343) (lf 214393) (lf 26324531212) (lf 22722974343)) (node (lf 15179472401) (lf 6766963657297936) (lf 15179472401) (lf 15179472401)) (node (lf 32132931215) (lf 15417615608862) (lf 32132931215) (lf 32132931215)) (node (lf 15195218481) (lf 17069305270324) (lf 15195218481) (lf 15195218481))) (node (node (lf 28089589385) (lf 26216517662) (lf 8597653215539236) (lf 28089589385)) (node (lf 33201943223) (lf 8738937776406544) (lf 33201943223) (lf 33201943223)) (node (lf 32805857988) (lf 15415736556584) (lf 32805857988) (lf 32805857988)) (node (lf 13237654830239800) (lf 14595394670650) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 15690632610948) (lf 26222821428) (lf 8386960103603242) (lf 15690632610948)) (node (lf 21723960600620) (lf 8948670694709272) (lf 21723960600620) (lf 21723960600620)) (node (lf 124645) (lf 14041878649900) (lf 124645) (lf 124645)) (node (lf 206093) (lf 8742243827507272) (lf 206093) (lf 206093))) (node (node (lf 45176482) (lf 15420594372684) (lf 7331843128985656) (lf 45176482)) (node (lf 60658375) (lf 8458838260885528) (lf 60658375) (lf 60658375)) (node (lf 31332864681) (lf 27669325870) (lf 31332864681) (lf 31332864681)) (node (lf 200005) (lf 6697143594672136) (lf 200005) (lf 200005))))) (node (node (node (node (lf 99975) (lf 217429) (lf 8316999112361992) (lf 99975)) (node (lf 14642600461) (lf 17072537792608) (lf 16245742149692) (lf 14642600461)) (node (lf 31325523653) (lf 16515252375582) (lf 31325523653) (lf 31325523653)) (node (lf 6561189211801688108) (lf 15420031537198) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 10346570253) (lf 13422884311056) (lf 7330463102296078) (lf 10346570253)) (node (lf 32397157033) (lf 8737563386861584) (lf 32397157033) (lf 32397157033)) (node (lf 10891858449) (lf 17480549957662) (lf 10891858449) (lf 10891858449)) (node (lf 32408707761) (lf 17074673999924) (lf 32408707761) (lf 32408707761))) (node (node (lf 78361) (lf 30107549726) (lf 11704606938150) (lf 78361)) (node (lf 8739122713) (lf 8951418400057360) (lf 8739122713) (lf 8739122713)) (node (lf 23374361) (lf 13216704918568) (lf 23374361) (lf 23374361)) (node (lf 125164) (lf 7261750335934528) (lf 125164) (lf 125164))) (node (node (lf 14103629349) (lf 16518894641206) (lf 13080339183664) (lf 14103629349)) (node (lf 17062194719) (lf 17062862809112) (lf 17062194719) (lf 17062194719)) (node (lf 30722629) (lf 7893829403307052) (lf 30722629) (lf 30722629)) (node (lf 208165) (lf 8459670947676244) (lf 208165) (lf 208165)))) (node (node (node (lf 3936775) (lf 220075) (lf 13078728558604) (lf 3936775)) (node (lf 6589011495) (lf 7047339124469776) (lf 8177094309748804) (lf 6589011495)) (node (lf 20748875) (lf 13655070) (lf 20748875) (lf 20748875)) (node (lf 15195756111) (lf 13768341875764) (lf 15195756111) (lf 15195756111))) (node (node (lf 4866635141830415366) (lf 15419373043728) (lf 7329778860313636) (lf 4866635141830415366)) (node (lf 63530658) (lf 14175560034320) (lf 63530658) (lf 63530658)) (node (lf 30253883025) (lf 17482429013022) (lf 30253883025) (lf 30253883025)) (node (lf 16271067701) (lf 7191380249055286) (lf 16271067701) (lf 16271067701))) (node (node (lf 25443865) (lf 26217569324) (lf 16240104994854) (lf 25443865)) (node (lf 33470902967) (lf 14176633764888) (lf 33470902967) (lf 33470902967)) (node (lf 65385113) (lf 7191378370007080) (lf 65385113) (lf 65385113)) (node (lf 66970305) (lf 8951012525644864) (lf 66970305) (lf 66970305))) (node (node (lf 23800925861) (lf 13770118172736) (lf 8389847126954032) (lf 23800925861)) (node (lf 17068593) (lf 16513104901144) (lf 17068593) (lf 17068593)) (node (lf 62771943) (lf 8950047768608812) (lf 62771943) (lf 62771943)) (node (lf 201009) (lf 14311925749768) (lf 201009) (lf 201009)))) (node (node (node (lf 9804456457) (lf 211313) (lf 16240641856524) (lf 9804456457)) (node (lf 14914706983) (lf 14038120545296) (lf 14914706983) (lf 14914706983)) (node (lf 31730014916) (lf 27400366110) (lf 31730014916) (lf 31730014916)) (node (lf 16524813913294) (lf 14044563013684) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 10884489743) (lf 13770107686936) (lf 8315628480913444) (lf 10884489743)) (node (lf 7664854567) (lf 14038120559632) (lf 7664854567) (lf 7664854567)) (node (lf 8459670569717904) (lf 7189454224644136) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 66974455) (lf 8952248134058038) (lf 66974455) (lf 66974455))) (node (node (lf 84517) (lf 25812566062) (lf 6697697913892906) (lf 84517)) (node (lf 8202774059) (lf 11840163174424) (lf 8202774059) (lf 8202774059)) (node (lf 115297) (lf 8951421621282856) (lf 115297) (lf 115297)) (node (lf 209815) (lf 8950876160432200) (lf 209815) (lf 209815))) (node (node (lf 6486041818646664) (lf 17480969944128) (lf 13493731358776) (lf 6486041818646664)) (node (lf 27567426181) (lf 8739488605966360) (lf 27567426181) (lf 27567426181)) (node (lf 15194165801) (lf 8740315924047916) (lf 15194165801) (lf 15194165801)) (node (lf 198973) (lf 6485350165793800) (lf 198973) (lf 198973)))) (node (node (node (lf 22720877189) (lf 221561) (lf 31972685836) (lf 22720877189)) (node (lf 15179471377) (lf 7470651104317456) (lf 15179471377) (lf 15179471377)) (node (lf 31998451342) (lf 25786610718) (lf 31998451342) (lf 31998451342)) (node (lf 12955629021863984) (lf 15420568410164) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 27955371144) (lf 51141662) (lf 15964957603876) (lf 27955371144)) (node (lf 25683650199) (lf 7472850127589392) (lf 25683650199) (lf 25683650199)) (node (lf 45591) (lf 22563809320) (lf 45591) (lf 45591)) (node (lf 13237654558650424) (lf 17481623703610) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 5299825684777029154) (lf 27431573556) (lf 8319477576945706) (lf 5299825684777029154)) (node (lf 8740697631) (lf 13764315339800) (lf 8740697631) (lf 8740697631)) (node (lf 124647) (lf 16515789249580) (lf 124647) (lf 124647)) (node (lf 206095) (lf 7895895282591820) (lf 206095) (lf 206095))) (node (node (lf 88621) (lf 17482178690124) (lf 8388198933241912) (lf 88621)) (node (lf 60657287) (lf 8741137873420312) (lf 60657287) (lf 60657287)) (node (lf 8742248285587656) (lf 34124359726) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 211273) (lf 12662653087752) (lf 211273) (lf 211273))))) (node (node (node (node (lf 9703941) (lf 214359) (lf 8599298724896776) (lf 9703941)) (node (lf 14645746189) (lf 17074685276272) (lf 16386939738172) (lf 14645746189)) (node (lf 29180138181) (lf 23099103262) (lf 29180138181) (lf 29180138181)) (node (lf 62248653) (lf 15420568410158) (lf 62248653) (lf 62248653))) (node (node (lf 9434640309819914) (lf 21915268112) (lf 13075775780878) (lf 9434640309819914)) (node (lf 16518490708136) (lf 19342580752) (lf 16518490708136) (lf 16518490708136)) (node (lf 15192072777) (lf 15420031537182) (lf 15192072777) (lf 15192072777)) (node (lf 63283889) (lf 14043220833334) (lf 63283889) (lf 63283889))) (node (node (lf 40185481) (lf 33328787486) (lf 6697147621204006) (lf 40185481)) (node (lf 8739121705) (lf 8742236311314448) (lf 8739121705) (lf 8739121705)) (node (lf 31765065) (lf 15415736562728) (lf 31765065) (lf 31765065)) (node (lf 13449173914926142) (lf 8739493974675520) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 7661178377) (lf 26222821434) (lf 16241447172144) (lf 7661178377)) (node (lf 34141732534) (lf 7260508016634904) (lf 34141732534) (lf 34141732534)) (node (lf 64344805) (lf 13766999700524) (lf 64344805) (lf 64344805)) (node (lf 207143) (lf 8953351672225876) (lf 207143) (lf 207143)))) (node (node (node (lf 37556871) (lf 207203) (lf 16239836547084) (lf 37556871)) (node (lf 8468586023) (lf 7891764060893200) (lf 8390126299830352) (lf 8468586023)) (node (lf 14649955909) (lf 26862443550) (lf 14649955909) (lf 14649955909)) (node (lf 17075330607) (lf 15417615608884) (lf 17075330607) (lf 17075330607))) (node (node (lf 27686674054) (lf 17476662393872) (lf 6274522567693348) (lf 27686674054)) (node (lf 15718443571) (lf 17061789067280) (lf 15718443571) (lf 15718443571)) (node (lf 28105347729) (lf 17483234322462) (lf 28105347729) (lf 28105347729)) (node (lf 13096848483985460) (lf 8950598866604086) (lf 13096848483985460) (lf 13096848483985460))) (node (node (lf 17052177) (lf 13217267744812) (lf 8386959566732326) (lf 17052177)) (node (lf 25952604825) (lf 17062862797848) (lf 25952604825) (lf 25952604825)) (node (lf 63069) (lf 8739490753450024) (lf 63069) (lf 63069)) (node (lf 123617) (lf 8951424842508352) (lf 123617) (lf 123617))) (node (node (lf 24876765863) (lf 14182435036224) (lf 12668290232370) (lf 24876765863)) (node (lf 50691761) (lf 7190826466705432) (lf 50691761) (lf 50691761)) (node (lf 62770887) (lf 8458016311513132) (lf 62770887) (lf 62770887)) (node (lf 211253) (lf 7328125834763272) (lf 211253) (lf 211253)))) (node (node (node (lf 4758336132710927364) (lf 218023) (lf 13080339177484) (lf 4758336132710927364)) (node (lf 5444222897855679502) (lf 16512031144976) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 106063) (lf 32241641502) (lf 106063) (lf 106063)) (node (lf 15195757161) (lf 16518473613364) (lf 15195757161) (lf 15195757161))) (node (node (lf 12853773) (lf 15419375140888) (lf 8386134664569892) (lf 12853773)) (node (lf 5588619561984091158) (lf 17061789070352) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 109141) (lf 8456091629279272) (lf 109141) (lf 109141)) (node (lf 64874167) (lf 14044563013690) (lf 64874167) (lf 64874167))) (node (node (lf 5263726381306497570) (lf 28505319470) (lf 13079533877290) (lf 5263726381306497570)) (node (lf 11056284949313066) (lf 6767239608948760) (lf 11056284949313066) (lf 11056284949313066)) (node (lf 52837) (lf 8742239532539944) (lf 52837) (lf 52837)) (node (lf 198921) (lf 8739907365280840) (lf 198921) (lf 198921))) (node (node (lf 8175442375035016) (lf 15420049113160) (lf 16379960391736) (lf 8175442375035016)) (node (lf 7473132551373956) (lf 8458288505067544) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 6489412817325690920) (lf 8952246791880748) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 209815) (lf 8174200038640648) (lf 209815) (lf 209815)))) (node (node (node (lf 27017945737) (lf 210303) (lf 16245742149644) (lf 27017945737)) (node (lf 5478632320136138768) (lf 8948394743058448) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 10892384841) (lf 28476208158) (lf 10892384841) (lf 10892384841)) (node (lf 63299309) (lf 14596199980084) (lf 63299309) (lf 63299309))) (node (node (lf 18840155597843) (lf 26220194846) (lf 7331428127767588) (lf 18840155597843)) (node (lf 6697699689188502) (lf 7262018771392528) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 6165082517612825622) (lf 14178781259816) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 65400505) (lf 16520084232250) (lf 65400505) (lf 65400505))) (node (node (lf 24606232199) (lf 32255041588) (lf 12255704933424) (lf 24606232199)) (node (lf 17062723127) (lf 16513104895000) (lf 17062723127) (lf 17062723127)) (node (lf 120515) (lf 13217241786412) (lf 120515) (lf 120515)) (node (lf 218393) (lf 8459669873934412) (lf 218393) (lf 218393))) (node (node (lf 14642600491) (lf 17070130262094) (lf 8601229312710712) (lf 14642600491)) (node (lf 9816541705) (lf 8953893374980120) (lf 9816541705) (lf 9816541705)) (node (lf 8742248285573288) (lf 25786610734) (lf 8742248285573288) (lf 8742248285573288)) (node (lf 218441) (lf 13074970474504) (lf 218441) (lf 218441)))))) (node (node (node (node (node (lf 5639) (lf 215375) (lf 16373517940744) (lf 5639)) (node (lf 14645746219) (lf 17070927179860) (lf 16380765699132) (lf 14645746219)) (node (lf 14112033289) (lf 22563803166) (lf 14112033289) (lf 14112033289)) (node (lf 29152811) (lf 14182002491438) (lf 29152811) (lf 29152811))) (node (node (lf 7048438653193348) (lf 219519) (lf 6696319766251534) (lf 7048438653193348)) (node (lf 25950509737) (lf 6767238535206928) (lf 25950509737) (lf 25950509737)) (node (lf 15187877449) (lf 13769684058142) (lf 15187877449) (lf 15187877449)) (node (lf 63299281) (lf 15421642156084) (lf 63299281) (lf 63299281))) (node (node (lf 77335) (lf 26886311966) (lf 8176265381054500) (lf 77335)) (node (lf 8668436843023510) (lf 8950868644239376) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 102039) (lf 17477328726056) (lf 102039) (lf 102039)) (node (lf 65393369) (lf 17483234322490) (lf 65393369) (lf 65393369))) (node (node (lf 15828072088710) (lf 34142485556) (lf 6697698719199280) (lf 15828072088710)) (node (lf 8471211551) (lf 13214557431832) (lf 8471211551) (lf 8471211551)) (node (lf 117349) (lf 16515789252652) (lf 117349) (lf 117349)) (node (lf 217375) (lf 8953900354302028) (lf 217375) (lf 217375)))) (node (node (node (lf 70277) (lf 218459) (lf 13075775757324) (lf 70277)) (node (lf 31855040165) (lf 5921439209238544) (lf 8177093504442430) (lf 31855040165)) (node (lf 31327621769) (lf 14041878648862) (lf 31327621769) (lf 31327621769)) (node (lf 32408705709) (lf 16522768597038) (lf 32408705709) (lf 32408705709))) (node (node (lf 10611335695) (lf 14044983498768) (lf 7331837491841038) (lf 10611335695)) (node (lf 7933291059) (lf 17061789064208) (lf 7933291059) (lf 7933291059)) (node (lf 28105874121) (lf 15420568410142) (lf 28105874121) (lf 28105874121)) (node (lf 64349875) (lf 7190830493237302) (lf 64349875) (lf 64349875))) (node (node (lf 56980121) (lf 13423427475496) (lf 6697697377021990) (lf 56980121)) (node (lf 16255314457) (lf 20413168664) (lf 16255314457) (lf 16255314457)) (node (lf 65385173) (lf 7190828614189096) (lf 65385173) (lf 65385173)) (node (lf 34290130110) (lf 8458293873776704) (lf 34290130110) (lf 34290130110))) (node (node (lf 7661177353) (lf 32263430202) (lf 8316592164207664) (lf 7661177353)) (node (lf 98881) (lf 8949357889481752) (lf 98881) (lf 98881)) (node (lf 64342725) (lf 7050091661656108) (lf 64342725) (lf 64342725)) (node (lf 208171) (lf 9776422983688) (lf 208171) (lf 208171)))) (node (node (node (lf 43851399) (lf 207209) (lf 12117457523724) (lf 43851399)) (node (lf 8468059687) (lf 11839088901136) (lf 8468059687) (lf 8468059687)) (node (lf 5984022775292528652) (lf 32241638430) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 6597218146260130862) (lf 26862449716) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 4464141) (lf 13423423281176) (lf 8174478674646052) (lf 4464141)) (node (lf 15719494197) (lf 7471613176998928) (lf 15719494197) (lf 15719494197)) (node (lf 30253879953) (lf 17486992433182) (lf 30253879953) (lf 30253879953)) (node (lf 64342741) (lf 7473267544726582) (lf 64342741) (lf 64342741))) (node (node (lf 20003) (lf 15419380383788) (lf 6697148158074922) (lf 20003)) (node (lf 17068248624296) (lf 11565288411160) (lf 17068248624296) (lf 17068248624296)) (node (lf 25475669) (lf 8739765631359016) (lf 25475669) (lf 25475669)) (node (lf 65389249) (lf 8953348987871296) (lf 65389249) (lf 65389249))) (node (node (lf 31319216805) (lf 16518473613347) (lf 13080607619122) (lf 31319216805)) (node (lf 102083) (lf 8738938850148376) (lf 102083) (lf 102083)) (node (lf 119401) (lf 8458291189422124) (lf 119401) (lf 119401)) (node (lf 213303) (lf 11288263542792) (lf 213303) (lf 213303)))) (node (node (node (lf 20573393543) (lf 203659) (lf 13081412923404) (lf 20573393543)) (node (lf 15179472425) (lf 11564213096464) (lf 15179472425) (lf 15179472425)) (node (lf 6020685853485732878) (lf 13768341875742) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 15195742769) (lf 14595394670644) (lf 15195742769) (lf 15195742769))) (node (node (lf 10884489737) (lf 17476664491032) (lf 8175440747327524) (lf 10884489737)) (node (lf 33200369331) (lf 7472300371771408) (lf 33200369331) (lf 33200369331)) (node (lf 56994501) (lf 14041341778984) (lf 56994501) (lf 56994501)) (node (lf 127609) (lf 17068231524410) (lf 127609) (lf 127609))) (node (node (lf 11842341913732) (lf 26220194868) (lf 16378081343530) (lf 11842341913732)) (node (lf 8740170285) (lf 7893139524179992) (lf 8740170285) (lf 8740170285)) (node (lf 6381115388755739682) (lf 23100677164) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 198925) (lf 8459669337063496) (lf 198925) (lf 198925))) (node (node (lf 5372024291182269986) (lf 14595952257100) (lf 8316593237949496) (lf 5372024291182269986)) (node (lf 20746823) (lf 8739900922829848) (lf 20746823) (lf 20746823)) (node (lf 31333388969) (lf 15231022) (lf 31333388969) (lf 31333388969)) (node (lf 220481) (lf 8174474916549640) (lf 220481) (lf 220481))))) (node (node (node (node (lf 83589) (lf 201041) (lf 8316586795498504) (lf 83589)) (node (lf 14642600485) (lf 17483252431956) (lf 16244131530812) (lf 14642600485)) (node (lf 5912387943877872648) (lf 14178781253662) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 121453) (lf 17068231524398) (lf 121453) (lf 121453))) (node (node (lf 3938827) (lf 21915253776) (lf 8174475721856014) (lf 3938827)) (node (lf 32397157037) (lf 7470925982226448) (lf 32397157037) (lf 32397157037)) (node (lf 15187877393) (lf 15418957791262) (lf 15187877393) (lf 15187877393)) (node (lf 32408720049) (lf 16522768597044) (lf 32408720049) (lf 32408720049))) (node (node (lf 40185479) (lf 27700010014) (lf 8319476771639332) (lf 40185479)) (node (lf 7664855577) (lf 7895887229528080) (lf 7664855577) (lf 7664855577)) (node (lf 25473621) (lf 7893828866436136) (lf 25473621) (lf 25473621)) (node (lf 33355371) (lf 17074673999930) (lf 33355371) (lf 33355371))) (node (node (lf 6587436581) (lf 15417633194038) (lf 8316179847344176) (lf 6587436581)) (node (lf 17062196767) (lf 14588952209432) (lf 17062196767) (lf 17062196767)) (node (lf 27576869) (lf 7049404466883628) (lf 27576869) (lf 27576869)) (node (lf 199973) (lf 8741145121177678) (lf 199973) (lf 199973)))) (node (node (node (lf 100997) (lf 215393) (lf 12254091692044) (lf 100997)) (node (lf 31721609898) (lf 6414020422152208) (lf 8390123883911230) (lf 31721609898)) (node (lf 8177644761352328) (lf 16515789248542) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62233261) (lf 17488066179118) (lf 62233261) (lf 62233261))) (node (node (lf 10615537167) (lf 15412515325456) (lf 6485353923890212) (lf 10615537167)) (node (lf 5516420955310679586) (lf 13213483690000) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 32401366729) (lf 15420836846622) (lf 32401366729) (lf 32401366729)) (node (lf 16271074901) (lf 8457467897872438) (lf 16271074901) (lf 16271074901))) (node (node (lf 10069198377856014) (lf 15419379335208) (lf 13491315439654) (lf 10069198377856014)) (node (lf 16255308313) (lf 13214557420568) (lf 16255308313) (lf 16255308313)) (node (lf 59093657) (lf 8457466018824232) (lf 59093657) (lf 59093657)) (node (lf 130753) (lf 7895481355115584) (lf 130753) (lf 130753))) (node (node (lf 14107828777) (lf 13769684058147) (lf 8317829114798128) (lf 14107828777)) (node (lf 8740172337) (lf 14176633779224) (lf 8740172337) (lf 8740172337)) (node (lf 29151847) (lf 7894516598079532) (lf 29151847) (lf 29151847)) (node (lf 219439) (lf 18269345800) (lf 219439) (lf 219439)))) (node (node (node (lf 6977933276680327) (lf 207213) (lf 13079533868044) (lf 6977933276680327)) (node (lf 14914706987) (lf 19342572560) (lf 14914706987) (lf 14914706987)) (node (lf 31864494789) (lf 15231006) (lf 31864494789) (lf 31864494789)) (node (lf 34288291535) (lf 30089966644) (lf 34288291535) (lf 34288291535))) (node (node (lf 6581132809) (lf 26212332568) (lf 12116655366180) (lf 6581132809)) (node (lf 10844765592773668) (lf 8949356815739920) (lf 10844765592773668) (lf 10844765592773668)) (node (lf 7895689420968080) (lf 11842313803816) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 31780407) (lf 8951423500331062) (lf 31780407) (lf 31780407))) (node (node (lf 85667) (lf 42756142) (lf 12254899627050) (lf 85667)) (node (lf 17068248617112) (lf 8455814603886616) (lf 17068248617112) (lf 17068248617112)) (node (lf 48719) (lf 7895890450753576) (lf 48719) (lf 48719)) (node (lf 201607) (lf 7895344989902920) (lf 201607) (lf 201607))) (node (node (lf 24876765833) (lf 17068242825280) (lf 7331430006815794) (lf 24876765833)) (node (lf 5840189336398889988) (lf 7472851201331224) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 16267921993) (lf 8951009841290284) (lf 16267921993) (lf 16267921993)) (node (lf 210235) (lf 8174062599686152) (lf 210235) (lf 210235)))) (node (node (node (lf 27017941639) (lf 215971) (lf 27938289676) (lf 27017941639)) (node (lf 8737020457) (lf 7048438636105744) (lf 8737020457) (lf 8737020457)) (node (lf 32132402831) (lf 16517131430942) (lf 32132402831) (lf 32132402831)) (node (lf 15194169905) (lf 17481623703604) (lf 15194169905) (lf 15194169905))) (node (node (lf 28097979023) (lf 23128201246) (lf 13078728570916) (lf 28097979023)) (node (lf 24878337687) (lf 8950044010512400) (lf 24878337687) (lf 24878337687)) (node (lf 48729) (lf 16515252378664) (lf 48729) (lf 48729)) (node (lf 13237654830231608) (lf 15420031537210) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 15691169481860) (lf 26886311988) (lf 8598066337709098) (lf 15691169481860)) (node (lf 97855) (lf 20414749720) (lf 97855) (lf 97855)) (node (lf 117443) (lf 14179318127660) (lf 117443) (lf 117443)) (node (lf 197903) (lf 8953350061613128) (lf 197903) (lf 197903))) (node (node (lf 31452124834) (lf 16520106008652) (lf 8176268065409080) (lf 31452124834)) (node (lf 52792967) (lf 8740313239693336) (lf 52792967) (lf 52792967)) (node (lf 33483510473) (lf 30089963566) (lf 33483510473) (lf 33483510473)) (node (lf 202053) (lf 7330462296989704) (lf 202053) (lf 202053))))) (node (node (node (node (lf 26080775300) (lf 218453) (lf 8177086256685064) (lf 26080775300)) (node (lf 8199096845) (lf 17072546181216) (lf 16383181627452) (lf 8199096845)) (node (lf 27030030985) (lf 17065010286622) (lf 27030030985) (lf 27030030985)) (node (lf 12814822679287852) (lf 16519547359278) (lf 12814822679287852) (lf 12814822679287852))) (node (node (lf 9432437527680004) (lf 21915265040) (lf 6697281838933006) (lf 9432437527680004)) (node (lf 32392958609) (lf 8948669620967440) (lf 32392958609) (lf 32392958609)) (node (lf 15192072781) (lf 14045636759582) (lf 15192072781) (lf 15192072781)) (node (lf 63296209) (lf 17486992433204) (lf 63296209) (lf 63296209))) (node (node (lf 6565385) (lf 30115938334) (lf 6696735304340518) (lf 6565385)) (node (lf 16257413687) (lf 8459661820870672) (lf 16257413687) (lf 16257413687)) (node (lf 25473609) (lf 13766462829608) (lf 25473609) (lf 25473609)) (node (lf 130687) (lf 7472856570040384) (lf 130687) (lf 130687))) (node (node (lf 7663276583) (lf 17068650459190) (lf 13492657616944) (lf 7663276583)) (node (lf 17062190623) (lf 17475181242392) (lf 17062190623) (lf 17062190623)) (node (lf 30722597) (lf 8738254339730476) (lf 30722597) (lf 30722597)) (node (lf 197927) (lf 8741145926484052) (lf 197927) (lf 197927)))) (node (node (node (lf 10228231) (lf 221537) (lf 13491046991884) (lf 10228231)) (node (lf 8468586027) (lf 7188076613873680) (lf 8319482677219408) (lf 8468586027)) (node (lf 28088907) (lf 24441805854) (lf 28088907) (lf 28088907)) (node (lf 17075330663) (lf 14043220831284) (lf 17075330663) (lf 17075330663))) (node (node (lf 27821153927) (lf 16518884679696) (lf 8174203796737060) (lf 27821153927)) (node (lf 32528492194) (lf 14587878467600) (lf 32528492194) (lf 32528492194)) (node (lf 32401366673) (lf 15421642156062) (lf 32401366673) (lf 32401366673)) (node (lf 16271059509) (lf 7472855227863094) (lf 16271059509) (lf 16271059509))) (node (node (lf 17055249) (lf 26217572396) (lf 16377544472614) (lf 17055249)) (node (lf 24878338713) (lf 14588952198168) (lf 24878338713) (lf 24878338713)) (node (lf 48733) (lf 7261747114709032) (lf 48733) (lf 48733)) (node (lf 127729) (lf 7895893671979072) (lf 127729) (lf 127729))) (node (node (lf 24874667685) (lf 14044585826368) (lf 8390122004863024) (lf 24874667685)) (node (lf 11263474171670576) (lf 17062862812184) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 64869095) (lf 7191378906877996) (lf 64869095) (lf 64869095)) (node (lf 203057) (lf 6202225919532040) (lf 203057) (lf 203057)))) (node (node (node (lf 9808650761) (lf 213361) (lf 16378081334284) (lf 9808650761)) (node (lf 14910508559) (lf 14175560023056) (lf 14910508559) (lf 14910508559)) (node (lf 61972685) (lf 27669325854) (lf 61972685) (lf 61972685)) (node (lf 17487022118094) (lf 14182002491444) (lf 17487022118094) (lf 17487022118094))) (node (node (lf 4463113) (lf 14044985595928) (lf 6486178557617188) (lf 4463113)) (node (lf 8470160935) (lf 14587878470672) (lf 8470160935) (lf 8470160935)) (node (lf 8459670569193616) (lf 7259822969346088) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 65400551) (lf 8742241411588150) (lf 65400551) (lf 65400551))) (node (node (lf 7125357093) (lf 26222821422) (lf 7331016616210474) (lf 7125357093)) (node (lf 8471209515) (lf 11840164747288) (lf 8471209515) (lf 8471209515)) (node (lf 12391577405141072) (lf 8459665042096168) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 218023) (lf 7473269960645704) (lf 218023) (lf 218023))) (node (node (lf 8174891678910600) (lf 14045667956808) (lf 14318368225336) (lf 8174891678910600)) (node (lf 30791799493) (lf 8950594840072216) (lf 30791799493) (lf 30791799493)) (node (lf 16267907625) (lf 8951422158153772) (lf 16267907625) (lf 16267907625)) (node (lf 203069) (lf 11425702497288) (lf 203069) (lf 203069)))) (node (node (node (lf 27015844485) (lf 199555) (lf 32779565068) (lf 27015844485)) (node (lf 15183667753) (lf 7892863572529168) (lf 15183667753) (lf 15183667753)) (node (lf 16383207115918) (lf 26862449694) (lf 16383207115918) (lf 16383207115918)) (node (lf 12955629020815408) (lf 16520084232244) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 14317311564936) (lf 42756126) (lf 16239836559396) (lf 14317311564936)) (node (lf 33201942195) (lf 7895062595801104) (lf 33201942195) (lf 33201942195)) (node (lf 60999) (lf 13216704915496) (lf 60999) (lf 60999)) (node (lf 65400565) (lf 14183613110330) (lf 65400565) (lf 65400565))) (node (node (lf 5299825134215644166) (lf 28505319476) (lf 8389846321647658) (lf 5299825134215644166)) (node (lf 17062723131) (lf 14176633773080) (lf 17062723131) (lf 17062723131)) (node (lf 118467) (lf 17065547160620) (lf 118467) (lf 118467)) (node (lf 210195) (lf 8458845240207436) (lf 210195) (lf 210195))) (node (node (lf 6588487205) (lf 14596229081166) (lf 8599305167347768) (lf 6588487205)) (node (lf 8106588688450694) (lf 8952244107526168) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 8742248285587624) (lf 24442858542) (lf 8742248285587624) (lf 8742248285587624)) (node (lf 213321) (lf 6908799584595976) (lf 213321) (lf 213321))))) (node (node (node (node (lf 18092549) (lf 217431) (lf 8319473013542920) (lf 18092549)) (node (lf 5408123594653062180) (lf 17074693664880) (lf 16799258171452) (lf 5408123594653062180)) (node (lf 31327621829) (lf 12530044393502) (lf 31327621829) (lf 31327621829)) (node (lf 62248621) (lf 17069842143278) (lf 62248621) (lf 62248621))) (node (node (lf 9434640309031940) (lf 26210235408) (lf 16236883769358) (lf 9434640309031940)) (node (lf 16516476129424) (lf 13213483686928) (lf 16516476129424) (lf 16516476129424)) (node (lf 13040390673) (lf 16519547359262) (lf 13040390673) (lf 13040390673)) (node (lf 8495820645179568) (lf 14592978744374) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 48575127) (lf 33337176094) (lf 8174891259944998) (lf 48575127)) (node (lf 8739121689) (lf 8953342545420304) (lf 8739121689) (lf 8739121689)) (node (lf 23368217) (lf 16515252384808) (lf 23368217) (lf 23368217)) (node (lf 13449173378055230) (lf 8950600208781376) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 14107824679) (lf 28505319482) (lf 16791205083184) (lf 14107824679)) (node (lf 34141732534) (lf 7471614250740760) (lf 34141732534) (lf 34141732534)) (node (lf 61196997) (lf 14591636567084) (lf 61196997) (lf 61196997)) (node (lf 208167) (lf 8742247048732768) (lf 208167) (lf 208167)))) (node (node (node (lf 39654023) (lf 209251) (lf 16377276024844) (lf 39654023)) (node (lf 6589009423) (lf 8454714018508816) (lf 8390129521055848) (lf 6589009423)) (node (lf 10891856397) (lf 27400363038) (lf 10891856397) (lf 10891856397)) (node (lf 15195741743) (lf 16517131430964) (lf 15195741743) (lf 15195741743))) (node (node (lf 54075535) (lf 17480957361168) (lf 6485628801799204) (lf 54075535)) (node (lf 8201201189) (lf 17474107500560) (lf 8201201189) (lf 8201201189)) (node (lf 32405562061) (lf 16522768597022) (lf 32405562061) (lf 32405562061)) (node (lf 65399539) (lf 7473130105772086) (lf 65399539) (lf 65399539))) (node (node (lf 25440785) (lf 13426112888876) (lf 8177090283216934) (lf 25440785)) (node (lf 33470902953) (lf 17475181231128) (lf 33470902953) (lf 33470902953)) (node (lf 42571) (lf 8950596987555880) (lf 42571) (lf 42571)) (node (lf 123585) (lf 8459668263321664) (lf 123585) (lf 123585))) (node (node (lf 23800925833) (lf 14594341644352) (lf 6697698987634738) (lf 23800925833)) (node (lf 50688689) (lf 7261195211407384) (lf 50688689) (lf 50688689)) (node (lf 62770855) (lf 8739491290320940) (lf 62770855) (lf 62770855)) (node (lf 212277) (lf 8383657005292552) (lf 212277) (lf 212277)))) (node (node (node (lf 4758337232222555140) (lf 219505) (lf 14317294477324) (lf 4758337232222555140)) (node (lf 90673) (lf 17061789056016) (lf 90673) (lf 90673)) (node (lf 10892381711) (lf 33317480478) (lf 10892381711) (lf 10892381711)) (node (lf 15195757137) (lf 17068231524404) (lf 15195757137) (lf 15195757137))) (node (node (lf 21242381) (lf 16514591809560) (lf 8597240898675748) (lf 21242381)) (node (lf 5588619561984085014) (lf 17474107503632) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 6128983214411523140) (lf 8737566608087080) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66973415) (lf 14182002491450) (lf 66973415) (lf 66973415))) (node (node (lf 5263725831013024772) (lf 30115938350) (lf 13491852310570) (lf 5263725831013024772)) (node (lf 11056284949046314) (lf 7048714587756568) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 54885) (lf 8953345766645800) (lf 54885) (lf 54885)) (node (lf 200969) (lf 8951013599386696) (lf 200969) (lf 200969))) (node (node (lf 87595) (lf 15420057501768) (lf 16792278825016) (lf 87595)) (node (lf 8036082504795268) (lf 8739763483875352) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 6489413298765205544) (lf 8742240069410860) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 211265) (lf 8385306272746504) (lf 211265) (lf 211265)))) (node (node (node (lf 27022140041) (lf 211867) (lf 16248963387404) (lf 27022140041)) (node (lf 5480322201191733288) (lf 11839089432592) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 13040393805) (lf 30089966622) (lf 13040393805) (lf 13040393805)) (node (lf 32409246417) (lf 15420836846644) (lf 32409246417) (lf 32409246417))) (node (node (lf 78469) (lf 42759198) (lf 8175853064191012) (lf 78469)) (node (lf 8668436978558118) (lf 7473125005498384) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 111303) (lf 14591099693096) (lf 111303) (lf 111303)) (node (lf 33485083321) (lf 17482160576570) (lf 33485083321) (lf 33485083321))) (node (node (lf 31052354215) (lf 32263430196) (lf 6697286402335792) (lf 31052354215)) (node (lf 8740691487) (lf 17062862806040) (lf 8740691487) (lf 8740691487)) (node (lf 120483) (lf 13766999697452) (lf 120483) (lf 120483)) (node (lf 220441) (lf 8741144852742220) (lf 220441) (lf 220441))) (node (node (lf 8199099941) (lf 15421659725908) (lf 13494536666172) (lf 8199099941)) (node (lf 10890808841) (lf 11842310131742) (lf 10890808841) (lf 10890808841)) (node (lf 8742248285049000) (lf 30089966638) (lf 8742248285049000) (lf 8742248285049000)) (node (lf 212301) (lf 13487288907784) (lf 212301) (lf 212301)))))) (node (node (node (node (node (lf 34311) (lf 216399) (lf 6909211901459464) (lf 34311)) (node (lf 14641550861) (lf 17070935568468) (lf 16793084132412) (lf 14641550861)) (node (lf 14114132489) (lf 13216704909342) (lf 14114132489) (lf 14114132489)) (node (lf 62773995) (lf 14594320924718) (lf 62773995) (lf 62773995))) (node (node (lf 7048439726935172) (lf 221567) (lf 8385169639098382) (lf 7048439726935172)) (node (lf 23801975441) (lf 7048713514014736) (lf 23801975441) (lf 23801975441)) (node (lf 10892382737) (lf 14044563013662) (lf 10892382737) (lf 10892382737)) (node (lf 63299249) (lf 16521157978164) (lf 63299249) (lf 63299249))) (node (node (lf 8139287) (lf 26894700574) (lf 8177090014781476) (lf 8139287)) (node (lf 94777) (lf 7473262444452880) (lf 94777) (lf 94777)) (node (lf 126615) (lf 12529508576296) (lf 126615) (lf 126615)) (node (lf 65393337) (lf 16522768597050) (lf 65393337) (lf 65393337))) (node (node (lf 8104935117636742) (lf 13218609922102) (lf 6908804953305136) (lf 8104935117636742)) (node (lf 17062196791) (lf 13764315342872) (lf 17062196791) (lf 17062196791)) (node (lf 28627557) (lf 17477865596972) (lf 28627557) (lf 28627557)) (node (lf 218399) (lf 7895895551027278) (lf 218399) (lf 218399)))) (node (node (node (lf 43324037) (lf 207763) (lf 14312731057164) (lf 43324037)) (node (lf 31856089765) (lf 6062176698642448) (lf 8388199738548286) (lf 31856089765)) (node (lf 8177645701663940) (lf 14179318126622) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62245581) (lf 17072526508078) (lf 62245581) (lf 62245581))) (node (node (lf 10615529999) (lf 14182422453264) (lf 8177087061991438) (lf 10615529999)) (node (lf 15449483827) (lf 17474107497488) (lf 15449483827) (lf 15449483827)) (node (lf 30253883085) (lf 16520084232222) (lf 30253883085) (lf 30253883085)) (node (lf 64874163) (lf 7261199237939254) (lf 64874163) (lf 64874163))) (node (node (lf 14868143221896) (lf 26216523816) (lf 7331016079339558) (lf 14868143221896)) (node (lf 8739115545) (lf 20414741528) (lf 8739115545) (lf 8739115545)) (node (lf 56994457) (lf 7261197358891048) (lf 56994457) (lf 56994457)) (node (lf 130809) (lf 8739768852584512) (lf 130809) (lf 130809))) (node (node (lf 14107824677) (lf 33328787514) (lf 8386960908909616) (lf 14107824677)) (node (lf 17071677) (lf 13214557434904) (lf 17071677) (lf 17071677)) (node (lf 64342693) (lf 7190829151060012) (lf 64342693) (lf 64342693)) (node (lf 212269) (lf 11288257239048) (lf 212269) (lf 212269)))) (node (node (node (lf 52240007) (lf 209257) (lf 12254897001484) (lf 52240007)) (node (lf 6319525391) (lf 19339426832) (lf 6319525391) (lf 6319525391)) (node (lf 5984585725245949964) (lf 33317477406) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 32409245391) (lf 27400369204) (lf 32409245391) (lf 32409245391))) (node (node (lf 6581132813) (lf 21917362200) (lf 8315216164049956) (lf 6581132813)) (node (lf 15718443557) (lf 7893825645210640) (lf 15718443557) (lf 15718443557)) (node (lf 32401363601) (lf 17488066179102) (lf 32401363601) (lf 32401363601)) (node (lf 17075377129684) (lf 7895480012938294) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 22051) (lf 16518892019756) (lf 8174891796815914) (lf 22051)) (node (lf 17068248624280) (lf 6766964731039768) (lf 17068248624280) (lf 17068248624280)) (node (lf 25475661) (lf 8950871865464872) (lf 25475661) (lf 25475661)) (node (lf 17488096116928) (lf 8953898743689280) (lf 17488096116928) (lf 17488096116928))) (node (node (lf 24874666633) (lf 16518487007296) (lf 16241715607602) (lf 24874666633)) (node (lf 100933) (lf 8950045084254232) (lf 100933) (lf 100933)) (node (lf 16270021223) (lf 8739766168229932) (lf 16270021223) (lf 16270021223)) (node (lf 214327) (lf 6696318960945160) (lf 214327) (lf 214327)))) (node (node (node (lf 22720877191) (lf 211321) (lf 15967641956364) (lf 22720877191)) (node (lf 8737021457) (lf 6415119933788176) (lf 8737021457) (lf 8737021457)) (node (lf 6020685853485730830) (lf 14043220831262) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 15195230801) (lf 15420031537204) (lf 15195230801) (lf 15195230801))) (node (node (lf 21258769) (lf 17480959458328) (lf 8316178236731428) (lf 21258769)) (node (lf 25684176551) (lf 7894512839983120) (lf 25684176551) (lf 25684176551)) (node (lf 64336597) (lf 14178781256744) (lf 64336597) (lf 64336597)) (node (lf 16271069753) (lf 17480549957690) (lf 16271069753) (lf 16271069753))) (node (node (lf 15691170269858) (lf 51147828) (lf 16790399776810) (lf 15691170269858)) (node (lf 11122667829094444) (lf 8456089481795608) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 118501) (lf 13217241783340) (lf 118501) (lf 118501)) (node (lf 199949) (lf 8741144315871304) (lf 199949) (lf 199949))) (node (node (lf 5372023466279846922) (lf 14595960645708) (lf 8386961982651448) (lf 5372023466279846922)) (node (lf 5876288089845695494) (lf 8951007156935704) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 32407669449) (lf 25786607662) (lf 32407669449) (lf 32407669449)) (node (lf 222127) (lf 6486037360566280) (lf 222127) (lf 222127))))) (node (node (node (node (lf 99973) (lf 211285) (lf 8386955540200456) (lf 99973)) (node (lf 8200149517) (lf 16522781974624) (lf 16381571008572) (lf 8200149517)) (node (lf 5912387943877871624) (lf 14591099686942) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 15195216429) (lf 17480549957678) (lf 15195216429) (lf 15195216429))) (node (node (lf 11278859) (lf 26210221072) (lf 12113702576142) (lf 11278859)) (node (lf 32392960657) (lf 7893138450438160) (lf 32392960657) (lf 32392960657)) (node (lf 13040392777) (lf 16518473613342) (lf 13040392777) (lf 13040392777)) (node (lf 63298257) (lf 17072526508084) (lf 63298257) (lf 63298257))) (node (node (lf 48050839) (lf 28496930846) (lf 8389845516341284) (lf 48050839)) (node (lf 16255315509) (lf 8458837187143696) (lf 16255315509) (lf 16255315509)) (node (lf 23374409) (lf 8738253802859560) (lf 23374409) (lf 23374409)) (node (lf 33355323) (lf 17486992433210) (lf 33355323) (lf 33355323))) (node (node (lf 7661178405) (lf 15419383005238) (lf 8386548592046128) (lf 7661178405)) (node (lf 8470158879) (lf 15413589075992) (lf 8470158879) (lf 8470158879)) (node (lf 28625477) (lf 7260510700989484) (lf 28625477) (lf 28625477)) (node (lf 202021) (lf 8952251355283534) (lf 202021) (lf 202021)))) (node (node (node (lf 51726981) (lf 217441) (lf 12666410125324) (lf 51726981)) (node (lf 31720821924) (lf 10464703033360) (lf 8601230118017086) (lf 31720821924)) (node (lf 8177645701663880) (lf 17065547159582) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 8460567284127916) (lf 24442858548) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 4865508142411944966) (lf 15415078076432) (lf 11429460593700) (lf 4865508142411944966)) (node (lf 47802018) (lf 13763241601040) (lf 47802018) (lf 47802018)) (node (lf 28105872017) (lf 16520352668702) (lf 28105872017) (lf 28105872017)) (node (lf 16271074869) (lf 8738942876680246) (lf 16271074869) (lf 16271074869))) (node (node (lf 8139281) (lf 17065021599784) (lf 14315952306214) (lf 8139281)) (node (lf 25952612009) (lf 13764315331608) (lf 25952612009) (lf 25952612009)) (node (lf 65385161) (lf 8738940997632040) (lf 65385161) (lf 65385161)) (node (lf 66974449) (lf 8458431312731200) (lf 66974449) (lf 66974449))) (node (node (lf 14105727497) (lf 13769707917376) (lf 8388197859500080) (lf 14105727497)) (node (lf 17070649) (lf 14588952212504) (lf 17070649) (lf 17070649)) (node (lf 27577895) (lf 8457466555695148) (lf 27577895) (lf 27577895)) (node (lf 220463) (lf 13074970449928) (lf 220463) (lf 220463)))) (node (node (node (lf 70153) (lf 209261) (lf 14316489167884) (lf 70153)) (node (lf 14910510607) (lf 13213483678736) (lf 14910510607) (lf 14910510607)) (node (lf 31730014916) (lf 25786607646) (lf 31730014916) (lf 31730014916)) (node (lf 8953355324476622) (lf 32241644596) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 10876100105) (lf 13216056901656) (lf 6697147352768548) (lf 10876100105)) (node (lf 10844766130432548) (lf 13213483693072) (lf 10844766130432548) (lf 10844766130432548)) (node (lf 8458639374389392) (lf 6767241756432424) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 33353271) (lf 8459666921144374) (lf 33353271) (lf 33353271))) (node (node (lf 87715) (lf 51144750) (lf 8386135469876266) (lf 87715)) (node (lf 8471737907) (lf 8737289582694424) (lf 8471737907) (lf 8471737907)) (node (lf 65119) (lf 8458840408369192) (lf 65119) (lf 65119)) (node (lf 203659) (lf 8458294947518536) (lf 203659) (lf 203659))) (node (node (lf 31321318057) (lf 17068653080640) (lf 8598067411450930) (lf 31321318057)) (node (lf 28642218693) (lf 7895063669542936) (lf 28642218693) (lf 28642218693)) (node (lf 16270021193) (lf 7895890987624492) (lf 16270021193) (lf 16270021193)) (node (lf 212283) (lf 8385168833792008) (lf 212283) (lf 212283)))) (node (node (node (lf 27022135943) (lf 217465) (lf 31165806604) (lf 27022135943)) (node (lf 15179471401) (lf 7189176125509648) (lf 15179471401) (lf 15179471401)) (node (lf 31998451398) (lf 17066889341982) (lf 31998451398) (lf 31998451398)) (node (lf 12955629021876304) (lf 14183613110324) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 28097979017) (lf 26217568286) (lf 13491047004196) (lf 28097979017)) (node (lf 33200369319) (lf 7191375148781584) (lf 33200369319) (lf 33200369319)) (node (lf 45639) (lf 17065010289704) (lf 45639) (lf 45639)) (node (lf 6777679273082794040) (lf 16519547359290) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 7394316839) (lf 26894700596) (lf 8176266186360874) (lf 7394316839)) (node (lf 8740697655) (lf 12527360039960) (lf 8740697655) (lf 8740697655)) (node (lf 117411) (lf 14591636560940) (lf 117411) (lf 117411)) (node (lf 200975) (lf 7895482965728332) (lf 200975) (lf 200975))) (node (node (lf 31452124834) (lf 17069853438028) (lf 8177092699136056) (lf 31452124834)) (node (lf 60661447) (lf 8951419473799192) (lf 60661447) (lf 60661447)) (node (lf 32407655081) (lf 32241641518) (lf 32407655081) (lf 32407655081)) (node (lf 209221) (lf 8174887233413128) (lf 209221) (lf 209221))))) (node (node (node (node (lf 68101) (lf 221525) (lf 8317823746088968) (lf 68101)) (node (lf 14645746213) (lf 17484854656096) (lf 16248963387452) (lf 14645746213)) (node (lf 28104298121) (lf 17477328719902) (lf 28104298121) (lf 28104298121)) (node (lf 12814616116631596) (lf 17069305270318) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 9434636550935556) (lf 26210232336) (lf 8175437794537486) (lf 9434636550935556)) (node (lf 32397157009) (lf 19341007888) (lf 32397157009) (lf 32397157009)) (node (lf 13040392721) (lf 14183076237342) (lf 13040392721) (lf 13040392721)) (node (lf 63296177) (lf 17488066179124) (lf 63296177) (lf 63296177))) (node (node (lf 14955017) (lf 32255041566) (lf 8174478943081510) (lf 14955017)) (node (lf 16255315497) (lf 8741136799678480) (lf 16255315497) (lf 16255315497)) (node (lf 31769177) (lf 14041341785128) (lf 31769177) (lf 31769177)) (node (lf 13449173917031518) (lf 7895069038252096) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 6587436553) (lf 17479217511478) (lf 14317294483504) (lf 6587436553)) (node (lf 5733016363415923758) (lf 6767926803721240) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 26511909) (lf 8949360573836332) (lf 26511909) (lf 26511909)) (node (lf 200999) (lf 8952252160589908) (lf 200999) (lf 200999)))) (node (node (node (lf 10231303) (lf 197987) (lf 14315683858444) (lf 10231303)) (node (lf 6589011471) (lf 7258445358575632) (lf 8389851421921360) (lf 6589011471)) (node (lf 105037) (lf 15227934) (lf 105037) (lf 105037)) (node (lf 15195754063) (lf 14180660309044) (lf 15195754063) (lf 15195754063))) (node (node (lf 37822086) (lf 17064345530384) (lf 8385310030842916) (lf 37822086)) (node (lf 8202250803) (lf 15412515334160) (lf 8202250803) (lf 8202250803)) (node (lf 30253882057) (lf 16521157978142) (lf 30253882057) (lf 30253882057)) (node (lf 15729994293) (lf 7895067696074806) (lf 15729994293) (lf 15729994293))) (node (node (lf 25443857) (lf 12530072972332) (lf 6909215927991334) (lf 25443857)) (node (lf 33468804777) (lf 15413589064728) (lf 33468804777) (lf 33468804777)) (node (lf 47699) (lf 7472853348814888) (lf 47699) (lf 47699)) (node (lf 127713) (lf 8458843629594688) (lf 127713) (lf 127713))) (node (node (lf 22726658697) (lf 14044996081728) (lf 8601228238968880) (lf 22726658697)) (node (lf 25954185905) (lf 17475181245464) (lf 25954185905) (lf 25954185905)) (node (lf 61198023) (lf 7472853885685804) (lf 61198023) (lf 61198023)) (node (lf 207153) (lf 9776435043336) (lf 207153) (lf 207153)))) (node (node (node (lf 9808654857) (lf 215409) (lf 12668020744204) (lf 9808654857)) (node (lf 14914706959) (lf 14587878456336) (lf 14914706959) (lf 14914706959)) (node (lf 61971140) (lf 28476205086) (lf 61971140) (lf 61971140)) (node (lf 17487022116046) (lf 14594320924724) (lf 17487022116046) (lf 17487022116046))) (node (node (lf 6581131785) (lf 14182424550424) (lf 12254094320676) (lf 6581131785)) (node (lf 5586648824694721558) (lf 15412515337232) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 43603) (lf 7470929203451944) (lf 43603) (lf 43603)) (node (lf 65400503) (lf 8953347645694006) (lf 65400503) (lf 65400503))) (node (node (lf 13569907237) (lf 26894700590) (lf 8175441552633898) (lf 13569907237)) (node (lf 11052161512006698) (lf 6415395885439000) (lf 11052161512006698) (lf 11052161512006698)) (node (lf 59093713) (lf 8741140020903976) (lf 59093713) (lf 59093713)) (node (lf 220075) (lf 7895482428857416) (lf 220075) (lf 220075))) (node (node (lf 8175441434724488) (lf 14183106911304) (lf 15967641958456) (lf 8175441434724488)) (node (lf 28642216581) (lf 7473126079240216) (lf 28642216581) (lf 28642216581)) (node (lf 6489413298765219880) (lf 8459665578967084) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 208189) (lf 6696456399899656) (lf 208189) (lf 208189)))) (node (node (node (lf 27017941637) (lf 201607) (lf 16380765699084) (lf 27017941637)) (node (lf 15179469329) (lf 8455813530144784) (lf 15179469329) (lf 15179469329)) (node (lf 31998184590) (lf 27400369182) (lf 31998184590) (lf 31998184590)) (node (lf 12955628752379952) (lf 17069842143284) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 14317311564936) (lf 51144734) (lf 16377276037156) (lf 14317311564936)) (node (lf 25683644055) (lf 8458012553416720) (lf 25683644055) (lf 25683644055)) (node (lf 36375) (lf 13766462826536) (lf 36375) (lf 36375)) (node (lf 33485089465) (lf 14595931543610) (lf 33485089465) (lf 33485089465))) (node (node (lf 5299825683971458054) (lf 30107549748) (lf 8601364872617002) (lf 5299825683971458054)) (node (lf 8740695599) (lf 14588952206360) (lf 8740695599) (lf 8740695599)) (node (lf 118435) (lf 17477865593900) (lf 118435) (lf 118435)) (node (lf 211225) (lf 8740320219015244) (lf 211225) (lf 211225))) (node (node (lf 8200149547) (lf 15420862808142) (lf 8389848200695864) (lf 8200149547)) (node (lf 102985) (lf 8742237385056280) (lf 102985) (lf 102985)) (node (lf 8460291869348008) (lf 13218583964718) (lf 8460291869348008) (lf 8460291869348008)) (node (lf 214345) (lf 7331012052807688) (lf 214345) (lf 214345))))) (node (node (node (node (lf 9705989) (lf 218455) (lf 8389841758244872) (lf 9705989)) (node (lf 5408123594653059084) (lf 17488075881592) (lf 7331843934292030) (lf 5408123594653059084)) (node (lf 28104297097) (lf 23100676126) (lf 28104297097) (lf 28104297097)) (node (lf 32408718029) (lf 15420836846638) (lf 32408718029) (lf 32408718029))) (node (node (lf 9434640309819908) (lf 13216054804496) (lf 16374323247118) (lf 9434640309819908)) (node (lf 16518490708112) (lf 14038120553488) (lf 16518490708112) (lf 16518490708112)) (node (lf 15187874321) (lf 17069305270302) (lf 15187874321) (lf 15187874321)) (node (lf 124531) (lf 15417615610934) (lf 124531) (lf 124531))) (node (node (lf 24870465161) (lf 34134096926) (lf 6486178826052646) (lf 24870465161)) (node (lf 16257413685) (lf 8953892301238288) (lf 16257413685) (lf 16257413685)) (node (lf 31765017) (lf 17065010295848) (lf 31765017) (lf 31765017)) (node (lf 6885977045520137278) (lf 7262025213843520) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 14103629321) (lf 30107549754) (lf 6909217270168624) (lf 14103629321)) (node (lf 66683071) (lf 7893826718952472) (lf 66683071) (lf 66683071)) (node (lf 61196965) (lf 15416273433644) (lf 61196965) (lf 61196965)) (node (lf 197931) (lf 8953353282838624) (lf 197931) (lf 197931)))) (node (node (node (lf 43848327) (lf 199017) (lf 12666678561804) (lf 43848327)) (node (lf 14911036967) (lf 8736188997316624) (lf 14911036967) (lf 14911036967)) (node (lf 14651005453) (lf 27669322782) (lf 14651005453) (lf 14651005453)) (node (lf 17074804303) (lf 17066889342004) (lf 17074804303) (lf 17074804303))) (node (node (lf 54075014) (lf 21917350936) (lf 11704338502692) (lf 54075014)) (node (lf 15719492147) (lf 12526287350800) (lf 15719492147) (lf 15719492147)) (node (lf 30253882001) (lf 17072526508062) (lf 30253882001) (lf 30253882001)) (node (lf 64349909) (lf 7895342573983798) (lf 64349909) (lf 64349909))) (node (node (lf 25461273) (lf 14041901471788) (lf 8319477040074790) (lf 25461273)) (node (lf 33470902937) (lf 6063277284020248) (lf 33470902937) (lf 33470902937)) (node (lf 63059) (lf 7262021992618024) (lf 63059) (lf 63059)) (node (lf 115393) (lf 8741143242129472) (lf 115393) (lf 115393))) (node (node (lf 31319216807) (lf 14594751899712) (lf 7331017689952306) (lf 31319216807)) (node (lf 25953923248) (lf 7472301445513240) (lf 25953923248) (lf 25953923248)) (node (lf 64868007) (lf 8950597524426796) (lf 64868007) (lf 64868007)) (node (lf 219445) (lf 5851894024521736) (lf 219445) (lf 219445)))) (node (node (node (lf 4758337233296296964) (lf 200053) (lf 16241447165964) (lf 4758337233296296964)) (node (lf 8737021485) (lf 17474107489296) (lf 8737021485) (lf 8737021485)) (node (lf 14919441935) (lf 34124359710) (lf 14919441935) (lf 14919441935)) (node (lf 15195757105) (lf 17480549957684) (lf 15195757105) (lf 15195757105))) (node (node (lf 10884489741) (lf 16518886776856) (lf 12666411184164) (lf 10884489741)) (node (lf 25684176563) (lf 7050087903559696) (lf 25684176563) (lf 25684176563)) (node (lf 11969020535546948) (lf 8948672842192936) (lf 11969020535546948) (lf 11969020535546948)) (node (lf 66973367) (lf 14594320924730) (lf 66973367) (lf 66973367))) (node (node (lf 5263726380768838660) (lf 32263430190) (lf 14316489177130) (lf 5263726380768838660)) (node (lf 8740173365) (lf 7189452077160472) (lf 8740173365) (lf 8740173365)) (node (lf 54887) (lf 8953895522463784) (lf 54887) (lf 54887)) (node (lf 201993) (lf 7895894745720904) (lf 201993) (lf 201993))) (node (node (lf 7931189803) (lf 16519569137736) (lf 6909218343910456) (lf 7931189803)) (node (lf 8036632260609156) (lf 8950869717981208) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 6489413298764681256) (lf 8953346303516716) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 213313) (lf 11700580406280) (lf 213313) (lf 213313)))) (node (node (node (lf 27022144137) (lf 213375) (lf 5851894829828110) (lf 27022144137)) (node (lf 5480321169996402704) (lf 11839091005456) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 15187877453) (lf 32241644574) (lf 15187877453) (lf 15187877453)) (node (lf 32409246385) (lf 16520352668724) (lf 32409246385) (lf 32409246385))) (node (node (lf 109209) (lf 51147806) (lf 8316590553594916) (lf 109209)) (node (lf 8668436978558102) (lf 7895337473710096) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 126681) (lf 15415736559656) (lf 126681) (lf 126681)) (node (lf 65399529) (lf 14596199980090) (lf 65399529) (lf 65399529))) (node (node (lf 31048683143) (lf 33328787508) (lf 8175030041076784) (lf 31048683143)) (node (lf 17062723119) (lf 17475181239320) (lf 17062723119) (lf 17062723119)) (node (lf 124611) (lf 14041878652972) (lf 124611) (lf 124611)) (node (lf 210207) (lf 8952251086848076) (lf 210207) (lf 210207))) (node (node (lf 6051088909) (lf 15421668114516) (lf 14319173532732) (lf 6051088909)) (node (lf 14112034313) (lf 22560657438) (lf 14112034313) (lf 14112034313)) (node (lf 120427) (lf 34124362798) (lf 120427) (lf 120427)) (node (lf 216397) (lf 14311925774344) (lf 216397) (lf 216397)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa4800e0a58b0e7f1909e7f8927e7fb9ffe672c6a280485be157527f4279fe20a5927d427c2922c3800e7f18f331a99ffd2c3c2c20f983160a4800e04e9fda112a02e7ff9f663cc9fe2962a59e15f854a7fba0360da83929689fb280a8b5e0b98b0e3348f3a30c8ea64274f330a4800e1af831604e9fda0a5a53e157a036168858a7fb836a0e485be7eca02a8048b5e33484763cc84f941ed0ea3ca42930a5828a0a49fb27f8907a0da9fee49fdffe162a53e80d5093015a58541ec28e7f182962b18b4611282cd003c00e0a5907a2d18b0941ec00e2b1506f0a5805e2d482d50b2c29601582c92b1cc2280da02e04e9fda0a59ffe7d9858a15f9fee7f880560b58ad62cf8b52158a02a80888b217085be2209fb22b1a011308c2962d38b0b01582d52b1c33211d99c9153cb6637f8be9003e53a7f8a58e964a53a7f8831604e9fda0da83927eca02a2d7a56e2c282c241e844a7ffa02e15f8b0e334a036153906e00387822b182ea8088f2a9378e9621b9092309454f2b0854e0b98f2a3a59092308506f04e9fda0e4a02a80b8cd27ff836a7ec8b5e0c5906e0b98f2a3a5927d41bc13a7f6839280aa02e3348b0e7ff836a7ec8b5e0c585a216aa01249f8e9641b8aca300a59a80c527f3d8a57d41ee56e0e4a02a0da9fb22d7a59294e9fe20c59fc69588fb21538f423a68f2e0ba800e49fa02e2c3907949fe53a7f89ffe15fa5652c2c05695b839280a836a7ec8b5e964a53a7f882960b68b0a2d18b522d3a02e808a0361e08d4241e927e7f14f333da82e63a7ce9e3cc527f0a582da2d4a0222d1a02e7d988b2220927d41ee5823018f4a2b28ea641e65370a5805694d65a70a58576965a035964e53a7f8813a967a59293f65a321b8882937a021967c13a7f682969629fee0da9fb211f8cae80c659b1dc8e461d065970158b4e0b648db1e2808e2368b761fa65930daa58f7fba58b15b9ffd94ec296015a53a961c2da2b58565960cc060f2657f1d884f9957ccb23918ca13ecc13a9579fd91cbcf663ec84fa1cb8cb23348cc638aa02e80c8c0e328657b7f1a57e7f6653b95e829694f855e80d85a2958a53a7fb657f93f846a178a011958e5627f1657b0a5844a94f8e2595dcf2a43a8f6195cc222181656f7d9813a7f6841e7ff656b3d884fd959ce2280d65630c5813a7f6836a0e49fb293fa02a2d782e63cb8e9a3d0a55f7d9811e0fc83c5956cf2e955d0ee3d065330d98296954a5320b46553005830a2b883d96bfc2960b650c330b8ec942fc7860178b521ee50973918e8d420c7860178b521ef4d770a58b3e0b34c2f43a8f3d04ec13a0a5805630ba02e2d182d930bdf6630b84367ff4c2f015813a9549fee0a582da2d48b4e808a0362209ffe306858a22c9afd04ec2960f9844e110a02e7ff9fc6301805604ea0221e18b520b583160d983820e29fb27fba02a2d78c2e1ef8fda4264c2f2c3878626d89d280d858a3738d7642f90c23a68e9e42090962ed8c2e1fb886e1ee509b1e180293f6c7da0818a622174ed74268d3f4138ed52c7ced24328fd904edf66113a02e2208b1e7ff84427f180560478c060a383e60a5813a0b58ad630b90923a58f3e0f486a6955413b7d98042113a02e22084427f1811e0f982960d9838a7eca02a2d78d3e3a5813934fe02e7d98b1e1e0811e301828e7ff8f3e41b83d22b286a634fa5571599fe1954c0560e0a54f0a582c9952c2960178b520b46547425a5434328f1d94fcd4a159653b1629ffd49fd27e94dc2da94ccad20f6413b3b2813994bc47e80c8c160f6652b2908ab1949c28e01b848e0ba4eff43e8efd948cb662f9651f0a88565946c9222e7a469945c06a2d782e9944d9ba2e99b79943c2a200a650b0ec83a62cf8be593bcc120f84ff343590da3f04eaf93b981264f8ba264e4eab43790e23aa8eae3fc8ef620689ee08c6507437a50342d8ff193fdfb27f684667f164fb294898a2ac64f759796722e7967593cd8a262e8b9e62d64ef93b982a2e7982593bcba62ea99852fecd2a2fdcbfa2b38bf593acd3615064e72908a11938c94e23848633058ca515ac56a2bc83e1215c86227e8855937c7862748b4a1f064db0a58b520b664d73908e8d934c146592814e59964cf298824d932d0562efd0f24084bbb2ef8ab62ee50133ab9011931c7d225288e1930c7d223a5fa37e89fce0ce9fdd32bcc160f84cab32b8ae232a64bf19ca4bb299824d92dcf0e4199109406cfd643b901992ccb5a3028c8992bcb362f964ab30d8c4e2c164a730e8c522c164a318486de927c54a16d649b03f8859925c54a1af85954c0d3024bf8b05924ca3e18c8dd9923ccc232ea42d922e48a923997e09a962d923c2720a094b9922d92279f826e5754a6b29a992279f82665e24a6b922997e09897e5276c9ae2768a6a2705c7f9239c7e757861a72e648f5e29746184972571fc63a1899c7d922c27e09c9675921e03280b8cbe7f6648301582d991fc2860ae606b81a803e00d9f6181ae06a00c9f91) (ReplayFast.packedGroup 6 0x66dca9e36599b57e8c29e0f759bb1c8999166dcc7633a8e3a93790a516ec9e627885b902acbaa28d80aa1f2890e20659b333a90b342d90b166bcba237859a71ea89d5668cf86414599f88e83627e84f5f3f38f5d664c2de16e57fb256a4c159fd1063d5d0b63d554c34088dd917ecb9e20645f717d8a0e17e524b2358179491c0f69334f8f5fe8f8e59f826666c82624924f8f3e399b2491924b39f999d491cf8e66c8a5a2ac97fa7f899ba09a94c293e899225f99a266d99a628d8b9e7f899ba07f999266b863e35a89ae2a48de627090232ef90d13e3cf8e29399ae2a28a6266897fa09c999e2a88e7a66da59e41590f24088a8a7f899ba96ba5613e3d7fa09c999e3e3866209b94c20879246492a59609365b718fa5b335a8dd994dc5b666fc6b23e28f9f43c8f9d66ac9ae1e489b93e1d0fa3e1599b152a3793e3d9aa3968f8d665cdda94d8f853e3d9967f899ba66f97fa08587266668e1e92091024368f8e927999140ce4de4334dbb43e903227d4db336c8dba2c165af35a99913f2cfce3f259ab6659fe266e999e18a8d9a5fe8aa2085826209a827259f94c266c8a5a2aca4fa264896666899b666a8a362e787ca37890ce43e903227d89ae07f99ad96ad106403d0b640365a7310a5a326088a9927cd9a187a49d964ca362e78de17f8e5927f8653f2a7872a94f659339ca591967ca2a24d8aa9966cb722fb6593964999d965c04a0328029964c2725fe658f25a88e9229c9ae2868aaa26f88f21e388a53c4cfce3c4658b25f8ab1961c5b6960d0da3e34ef34368ef195fcdaa3688b0592de4b692042bb0ae90f595ec79e275656f25488a1418d0664184f433038cf23d041171f68a11044c1120058115959cc6233a656307f99ae26b8a1a270655f152a38994fcc7638d653b18685b53e5cfce3e5527f49f902193fd052937d0fa43d64872a78d9e1bd8e31920ca9e367872638c603307e80297f8ce6e66c5fdb1f4885d7f1c54a1655fb32078feb40890f23fa5f6715286b149fd0f243f4f0f4198f0d431d06241990e10aed0fa3ee404701182b93ecc0ba3cacf2a43a8eb53eacb822df8a111cbcc1632843c30a683c21778a122e0872d0f0c29a0c1868a36a83c1159caf22be85653bdd0663bd4f732cc8be93d0cb323174f1f3ea8f1d3cfca5e2844f330a8a53d3becc0e1174e9b302849e04883cd3a5cb720df8555301c0862844ac32d98ca11d6c12212383cd1cbc0960c246cf41e8f15158cad6317455f1f5885d156c3267ec44fb0a8855d13dc7da00a43d30a885610f2ca4628443c32e08a1104ec05a937400f0a5813a7f68efa0c5a56e49f9fc60a3a4820da83727fba02a0039ffe1d683c280486a23ec8f3e3d08e963a68f6213e84f6331a0322de9f660639f760228312168872d0f0c13a7f68efa920836a7fb9ffe1d6800e0f0837280a927e95b831611683ca3cf8e963d884fa331a0322de8c0e95743cb003a4820a5a4867f885e2157400f49f9fc604ea4fe95e9fe23cc83ca04e927e93fa57a7f89fc6168828e95b800e0f48ac21568f723a586ce7ff43d30f2927e7f1828e95b800e7ff9f660478c060f443cb04e9fda3bea4820da87667fb43c349f9fc695b800e0f29ac20f09af13a9cea643143cb0f29ffd421d0ca42164ff920927e7f1813a7f6829693f43cb49f9fc695b800e0f29fe21a99af10f2c13a7f68efa920836a7fb875a49f9fc60a3a56e003a53a804846a1a88c060f2653b920927e7f1a56e003813a7f682966b085e293fc47211ba0327dd8b7a0228311920df6649f813a93f800e9209fd93b3d0ee3b3653743e90cd921d27e7f1828e3cc8fb180bcaf23284e933a48011808ce9a3b38129672c18e13d527f808a56e3be800e04e82966729fb20dc83da3048c16921927d808c13a7f69f66112a02e3be800e0a5a0227ec837280a8cd294d9f7607a818e55c8cae34e653704ea0227ec808a07c816d808e0227fb9ffe112829632b813a7f6875a003a032921847e6f78e7a6f3652f3ca90ea3d884f50f7cc120f7648307c81b654b60233be836a7ec8296672844a32b813a7f68efa0e4a02a80b8cd20da9fb2003a03234e847e6f74fab4328fa9672e56e003813a7f6829694b9ac149fcd3a6c2509f95d8501424c2969204efb01590913acceb23be42d70a58b3e0b550930a5906e0b58b3e2d1a02a21590927ff800e04e9fda39a8e7a1d899ea72e8baa728509380b813a7f68cd20039cd26808baa7498e727ff800e04e9fda1d89cb541ccb463e9c2960b54c073cf8e961b3cfa61b347c31e187c12c3c0962844b0b2d98bed2b1cb662fa455702283090b9cece43b8f650b6c3062b883e10b3c2962c242930a582cd003c00e0a58b0a0038b462b1400f0a58b0e0039fee96990927f8400f2c382969658b0e0a4800e0a5a0360b69fe27ff99ca94d9fc50b6c39280a8b120da9fb22d78b0e0c58292003813a0a5855615280560b68b462d4a02e808878294d9fc693f8c060b98aca3cb90ee41c4b0f)) (q (ReplayFast.packedGroup 6 0x414900224da56e6d487ca88588ce0569acd885cc723939b6580dc8ce0668ce949ec142066a56623b52772f7898e14a88560ed90670168b521f04ea33a89b5a08a927649ea6be6d5a2164194a0f283824d419d27608aa0362f79b564199b4e2988e6a2179b621f49b5223ea62d419c97241966c7403905d80dc22a6d58a8a2868f8e9b181fa6bda54e80da21723c8e6a9ac60376d58a8a2868e6a6d8864635a89c22ef90d280d8b8a37960376d3822a298885e21587d204e9b5223ea036885835291c66c73e39b5649d89726bd90662e28bda6d88d6a19189c22ef90d237950672158fda41966c31e388593a8cea26d566bf03b80da00a4ea36d68ea29aed84209b95099adc21a00a5b331f489a13a8db5e3a89b329acdb6298bca1a98b5b3308a80f692f9b166d78ea22a28a1a2aa90529378e4e6cc9b659abcc0e3175b339719b313a8c22a49d927a2448ea26d4a6ab05aa0319a9c78e35589d57ecd00e4418e395adc7922a49fb226f422b5ad822a542825e61066a353089c199ee67a441669f230a5aa38b669b43f8bbe2704bd32f88bd21ee66974038f09045c086045669328ca6259a3cc7638d668b27c8dd99a1c8c29a0ca8238b667f2c18c8e237667b40388c999de48240ca49199cceb24434feb3fa89b999bcc1a339666b387a6673658e3196fc63296f665f1f488e197ec7ca231422b08aa5fa9979b4e93e9b4a39d89226d766630888029997e5fa08a96b639da58a2959b6223c89fa9789b4a6d7890a6d4a4e2237814231898426b3820e3959b66365872a38ea65b442a6573c38259980e57a1e7a601994c52a07c80e703380e600a664f03e81f1932e4ca26e422b5ad822a97e897e26289922599b4e6d29b5e6d48a3a1f288669939b622e78e566d98d9631c88c240290429738de208b8819993ce6e97e664b96a88c13ffc79226f88863ff9025989ca8a98965f397c88c198ae62a26f65e72a4a5e52a1ce1e2a190e1979c79297989bd991ca86442501340490b908ad6b608aa5fa98d9b621929af5990c142079422b5ada5fa94a9b56289a6366d8822a93e9b4a39d8e566d79b662e78d963aa8de198fd02226e422b97e96b694a9b56289a6366d889ae08aa4fa2ac9b4a27e8e763959b5e6d98b9e2a78d9637890ce434a4de36e8bbe1fd87ca26f9b5229d8e2e31888dd98ecc7a23366372958ab198bca8a98b66332c6a47d98bdaf6989cd6a989662b2ef90562aa66272aaa4ca27065f340090522aa657314a81f1954c14223165170048ac91f3c7ce2b264db3c08f062ef8fe226f87c697c64972ce87b966ec2f695c50f343c8dd143ec05e93650f327a881143bcb9e37950eb21988c1436d00223050d701687b9432cc761c88e3942dcc7223050a32ce87b1426c7d2213508f08890770208a11229ca96229506701690993aaca3a3aa4fdb0058fd9413cd9e66e456b0a88569412c61292540472cb80450f7c29a0f742db0a782d91d6c28a1d650470cfa5153f3c29e95442e30a282e10bac28a0ba42f30a282f10f3c28e0f343c70a383c51e5c7821e5479b1e08799271c9ae27142b70a182b5231ca9a23149bb26b89b92aaca962aa4e332a78e31096caa20964e372a78e3538bca9e38b4e3f2a78e3d233ca9a23348c32a688c1232ca9a23242bf0a182bd0acc2860ac4fa33f38fa13e0cfce3e04a874198a853bad0663ba4ff74198ff53afd0ca3af4fd743b8fd53c6d0ee3c64fff42d8ffd3d4d0b63d44fe34368fe1410d0da435503743c90353fed0f23fe4f7b43c8f793d3d0f23d3503b43e903907dd0fa07d4f9b43e8f993edcfb6428503f3ed908d3f7cfb63f747cf41387cd3b9d04e3b94ec34138ec13a4d0ea3a44edb43a8ed92b2d0762b24a874128a8540ed0422a150374118a8527dd03a27d4fe340d89f53bad03e27d47cf3f887cd07dceea07d66232d782ef0a282ed967ca96967657b291a57938eca9e38e6493366a4913a6c28e3a645570a6855593bc29e93b661f2de886132bc29e32b47b31e187b11efc7861ef42d30a582d10c3c29a0c343130a683110f5c29e0f5430b0a683090c1c29a0c143030a683011edc7861ed47bb1e187b91fac78a1fa43e30a783e10f6c29e0f65f970039f9592fc21e92f65e3294a5e13a5c29a3a56533110a531986c7a6228661701488a1984c7d6284660f1f4895e217660b0128205981d032376660338888b1669cd8a66965ff35a9af597edb5a5ad826661065f71f48a1197cc78e21465ef2558ab197ac4ee33a5fe333a8fef7f88fed979cfea20465e325b8ab1977ca0a21765db253889d3fccff21da65d724d8ce9974c2ba1da65cf4368fed972cde243390f743e8a9e43d8e31971ce1e2a7870e3678e31970c62e96fcd9a37849bf26b89bd96ec9d695e87aa31765af2e88baa6dd65631f288197f8d0da42b5fbb1e488113a8c92a24d89126d39b4a9319b51004c0124138ea1270c9ae27059b33788c72437d9b2437502b41990297e7e03e7e783267ee500343e9001) (ReplayFast.packedGroup 6 0x9b945d2bccaf2363675703ea7559fdcd969d467f3085a7ef9718f969c0665726381f18bdc3ea8bd4f931c28216927a6563e467eb5cf854a5d867e72ec80ba9f6cec242267d723589a19f4c86623250b724888661f290b566fc54a1c299be92767cf2888a365e666d39b48de19f1c4629e6e4ee114649f085a49d9e5caf2317649f1c2a49d9d8cd6a1fc6707270a706165675f9508ed19d5cbde26388559d2e74a9d7a7568a1842a822675f0fa8416104a0959d5c3fa0ffa0b19d2e74a866a056101a1719d2e74a814841e85f674f0fe84028cd674b0fc83ee818672b00582059bfc05699dcb4e6bf459b39f859999ce6721ca8716630667361a871a6fa5fc75ce870e1c9986d5d1cb9e66d573b1c787061c89905166c77a166571b5fa99820979631166c67619e865e1838e5a166971a9e197465ce976a09999015cee7961c39fc55c6dd1e7689e127d0854a9d3a6fd166c67639e8e5a19e865e183859a197867a19d860e28b971a5cea67299da7569ca8a2e36582669f666777508d969f5667328b8d9a9d4a67699c571b9efa7629d7971a5c18266626571b3658a8a28b8e1e971870e43d90fe440971a23c8bbe41089be378878e2e288029d2a4f29cc94919d2c2669d9970e9ccc0fa215573b28b860e35aa72e99ca6765cea7d999de6769f3975d99de5c61c391029f4a58259a82169c066739cc9975166c59a99c9f2e35a9d2199ce7e699da71a9f18e1e9e69102442a5823c3870e9d298b299c8216027825a9da8142078674b35aa7499f9dd9235a9c75166e6769c6a7c637690ce937859a387a799166dda6748859a9f8c70a660679b38ca5c61c6a7d999de71a9f19d3e5d89e0272698fa7858d6a9e6a675377ca2e9f147f326b87f2407902e2ef8dba3ac90d208c87fe37767df31184619f6d896635a78263467d77179d3e9e09d393bbc05a1f049db38e87f740c8de11fcc9ae27689c61fd82323bb8eb236e90e61fc47f71fd880a36e90ce377573b09997399f4c212099a49e65da582440a5c59f3c26663d64ff38ea4fe2aa5fc79d3854a9e58d9e3879fc616d674f085821259d5fc7960910238c459b9f199827cb9e16085854a9278f8a3de8bbe7f1859a9f09bb60a9a74e9f2cc5a11867c72888a3e5f467c32a489c12dacb6e2da8a119efd72a09998bd99cdd1e62c9d227429c765c7a71a0858a2238ca67208c67bb2a289c17f1c6c67f167b724896b59eccc1e94667af5f68a327ca67ab2d38d8d9dbd7e29db99799e9ca929e8d022270674f9d39efe77c994a5eca79f387a6759e6ca769a8674f768a74e74f679766382665fd67935fc8266662574763782665d1678f617a78b09996d19e1d72609998b99d9c26e09994553c7e76655b46d70fe82b70ad8f1e1b5678335aa7515c6c27a5c697222a2894243d677f2a2a77b24a90f743d8aa99ddd73e635825e563677363e976209795ad9dbc25e58a676b55b98b29d9c25e5c767635c6826662b675f5c08266625675b3658d9a56667579c78dda433a4de9d497de97197399d4ca8a9a8674f9c68dda4338f86937a74a9a88a762a48e327bf674b5f49d929c5c21292767139c5a7119d1ca229d0cd6a2a4a6a19cfca229ceca9235a8d9a9a867371e489bd9ccc2665f7672f3658d9a766672b09998e19c9cdda9c8d0c62aa671f3658d9a5d2671b3658d9a76967179c5967609b97e59c5c27a097997d9c4d47e52e826658b670f35383d13e5cf96443670b3e090e59c1d02a3df67031c3a49d9bfe5c6367870e961e58644066fb1f4895a21766f703f866a087a4cd43dd0f641466f3310889d2f6ca5e2f6884d338cdce3384fff2878ffd9bbc61e9a866eb31d8e399b9c4d631d8ce99b8cb8a12e8ced9a3cc160f65b67387871638c47f31fc8ddd6d8c78e2284c9332488dd6d7c9fa2375b571c5a68d6d4cba23e34bd72f28bd62c15b4f2c787956d2c65a2e88de56c5cc9a3258b0530fcb421ee422b08a81fe30f5af72e78a363658a9e21987ca31c88c2402900e9ac910629f8e2d1fac7ea2844c3f6d58c3e6d48e766d78c3e39b9b6208a8a5a3959b663658a226d38a926bd8d6a2708bbe4348dd237698422e7860e1878f8e6d29b1603f9b599b7cc7a33965fb052a5f99b6c9ba9b5d0223745b536d589ae08a8c3e296a5e22ac9b4a23c897a2538a1e6d79b522a687ca39b8e566d89b662e78d9631ca6b29a1d00a440a6859acd0429738fe2378881a082860e9ac66d33ba90e19b3c78e22b66cb3c490e530fc22a07f8c3d9afc61e37666bb281885d9acc09e09365ff1f488dd6d6c21e09358432e8864637948932a08891542cb4a1ef4ea31f290e930fd8423a89b4a6d69b562a28a1a08a8e6a6d8a62e6d3a5fe2708bbe4158aaa23c893a241950a30f9b5197fe5fe6d5662f2a28a1a247879298a656705a802930fc1fa95b88aa30f87bd885e56e6b3c7be2d088a9610cea26d29b5a6d59b5e24da6b26d68ea26d29b5e9ae98426d58a1a2a2a59e4158bbe26f87926d3878e))) (q (q (ReplayFast.packedGroup 6 0x5b269432dc8305495d25a495a595a4fcb3e0e5a93b01382d1a4dc0baa4ccec23c8692f2b88c5da4acd163dc50c34308e99a49c26646868bfa2f8e25a48d4be1b995b9a35e8d6649691f1c69d31a46cb7a0c169170228301a44c72a773690f1c087266fb64b322fa4b1a42c04a042690701f8309a40c07e0c068ff01fa8fb2dc8309a3dc18601980b1a3cd07a67868ef1fb8995a3ac6ce67868e728a9e29a38c7021bd86ea630675f9d78129a37c7261c398e5a36c06aa3168d71c29dcda34cb7a0c242ef01a82eda33ccc62d68bb1678c06e12aa8c5670d9c2678871a5ff68cb08b80b1a31cb620ba68c31cf85fda2fcc463a368bb3428ca9a2dd03e3ce64635129822590827a521544b918826609b9449918d69609794e98fcc6a69dc63732de85558a5c03e0ac449b022817d11ac46a8d4a296126a3718bbe1d68fc83468c862db8b6834e0d2a0158b6e1fa0d89f8d16ce1fa163a45511ac46a91884728b6446b11a84828bb45af16c89f216b68b32978a660434b1f01087962c7812d951c03691f4c2730484460f64b232c8a8ae9518c25a2bc03e91f68ab20f90bda29c06ea2942e713f82e604c68a72d7a8a311e84fe95d82e93f7c0ba3f78ec5a27ca5a962689b3208e35a25c26609c977da24d3ce4f28029a23cd9638b5ee328b8a2a7b55eb37ac9e9e2419ee1a21c92aa21688b23f890a7a6688724489367a45eb323e891e7ac423701e823682368832928d86275687f28a89062aa5b573879b5597cc91231ca87a38b89e227aa5f1a1ed106442900e41888c22778aa9a1dcc7242d8d9e7ec687328a893643d619b82ca19a10ca335a1bc0522ce88461ee686b3048b461128c5da19cba22e79a719e4e7927cf6863a1897e61869da1a18c61e192973da17cd96a09685ba16a1ca85a83367e6685ba16831e0d29fb5a16dff20c8a251a15d0b241765af6808b9e67b628f8a3a2c287983ea8cc628f8a383ee104a1898a3e1a20fea28d944c7060b7a27185dcf8e96ba5126ee608f012810d816e05a85da29a10aa08d85dc3fa0ffa0c1816e17686b84068166853a14a1e20ffa0d9a14c4060fea06d861e2be827842a86167ffa14a7fe825840281867ff103a7fda14e0e287a83fe8b1684fa13840610aa18da13e0a60fea075a12e1b21a8a175a11c40e909622f898a16a0fea22d9c9ca2e24aa725a0eccf23dc683750a8b9e4ee619f8a2a19e0fea32587fe836a0ea1fe108a1d9a0ec412106a405a0de19e8d2842e8c968179fea8164ef892a4ea681724d891e4f667fb50893ba24293ed1a7e7fa1aa869e8b067fb90086a68b467739dca7fa09e826652667ff10ca17d9c8c67a1a449f71c289f5994d02e3e0859d96fe72237864f36f683be72664b788e85aa8d151930e1a54d272e49e1c289c93c4c26e6404e672d18291272cf8a3e786ad221c88624b89425ed488751e892a51a47ff016802919ec67619e9192593467b464865e6258e661e18e7e3c48a32464859a19e821262e91ea09e9492272905a410a5be1ff879e93c898299447ff464867a62e8e7e3c48a323998212166827a52489ca416904296f8b8a4158ffa4149002148878e6298a8e1ff98a2a0e80fa98398aa9ff886622181f2078898e050a81662d47ff39f8f1246498a619e98ba28c8e66084860e197827a52489ca416904296f8ef24149002148a8362a587ee247a4f208c809e1ff8dba29e81f2078896a05088c662a49f71c19865272c522197867a464a83647a878639f8f121668202272a4b61e798a200a80ce27d64b76298a8e2aa891e24aa7fe628a4b662d66fb2f7a6f99d5cb3a1ee883a07c4e6739f8f1209e91923999491924ca8e2aa4e67197859a4649896084852239989d6355820239f8f1228c867a18398ba366a49243890623bd823202791ee47a802a27d98a2a06a75662998b6a10ca8e24a8aa9399d19219e98ba1979192625949236682121668a4639f8f1228c919219e8522a0e91ee47a820200a80ce62689f6414905a9379042971a5be62f8e6693c683f2a3891e2aa49f72a581e207c814205a88f262a8aaa1f28a6e29c89f5a0eca46628683762e8d9a62568332ba8af6329682f2b48ca592dcbde03ea6f9464e8321de8e7e3c4a82e28b859a19d865e099a76646391925c08216080802a0338e5a5ca87260788142a0d8a7692d8259a0dc14205a97162448aaa4148efe096683339f8f1219d826639e9721a0bce7e3c4867a19d82665c9682b2a088c1a09cdda40c8e2da08cae22f94f13166820219d971ea088f1255b664b32087ca219a64a38f682309798b13c4c52219d971e1979c76084867a7478a3e4bc92ee00a80ce62c81e207c9c9a050816a23c870a0969cfa6f68f063c28f12410900e443a5be9719d223999d1a31e8b9e2329cce219a81a73949f7231900e27d681f03981e1a06c97607c681732d88c93c9cbb240f8f25a04ce1e43d680f097956da02ca022828859a01c0fa25d8855a00c7e205a88e19ffd8a623e98a99fed656) (ReplayFast.packedGroup 6 0x2bfa51e0078af62ba8ada44c9afe49a92663968e7a39c9296328928e31d8afe2ba8dc686d51332bd83e207f801e2b6a03e14584523e9867603c877e07c88f23478e5a39f8e721b691320c392224ca923980fcaf67e7c5160f884597b8ca4a275541b1e1a5d9503ca42275525b2bd878a2ba896649653eb1e1878a2ba8ada294898a4f9c84e21480fa2fa533b80f9f9e0cf835285b51af25da9cd0c3c78639c8e7e3968e7a0c3a2824ce8c1a4f991c647391be46692c6365871a387a56e2288e3246b88f225d910631ca21e42c8cdd4f9ce7e0c3a28239e933a3068e5a39c8af62b6820e099942a50c934228f8d961c68e1e38c9102441910a3bc90b23c3825a05093e63178516078809e08c864a4bc53e7508878695b88a24fb88f225d8c72a0d8cdd4cece7e0c3a2824a78e7a3968e724b1826650a942250c934228f8d961c68e1e38c90fe4408bbe410929e4f58e26355a7c237493fe273a9a54b1d1ce4668e1ea7a529f1e188ad0c3ce720c3929d4b0c0fea75529f07f8afe2b68d8e3894cbf91aa35632fa46d3fbca2e3fb930a4ba92e6365871a9df4fef28b801e0098fee4f9a892365871a2a2a626a1c88f2a7393a93fbca2e2a3892a2aaa626414941a9378d961c68e310c3c1fe39e8e5a39f8e722bf8aea3fb830e9478dc61df86da44c929e4b1943a4d494425038a8aa6690529379b564b052c71b687860078af62ba8ada0098a2e4ca94064ba941a4ce8d9638790f62a3a89295b8c5a32793ea6bf92c686d532b28b8a8a989930a4b392cb365a8114a7c7862bd878a2ba88f2a7388a24eb925b32888dd44cc78650a94324ff92f24d08d962888d6a3878e3243f91022ef90429f08dd24f5a83644bc976228430f3fb81fe39e8e5a39f8e72a74830e1df86da44b942a50c93fe4bc93423658a2235a8e1e38c9102410a5823749842927a836496a6f64c7512f1e1826e455917244b8a2298988f224a88a2452430f39f8e7aa748fee38881fe3968e722ba8ada19d86621dc8bea0c3826e455917245e912e449913235a8ba21c9a4550c3c0262ba830e2bf83d2459942a4ff92f2496931e35a8ba213ba4b68c04fef38881fe39e8e5a39f8e721de87763fb924e2bfa51e4a7942a50c93fe4bc934235a871a903a39e15ba3d14a7c26e455917245e912e44e8a2235a8d961c6a40e8e7856e9d4524f2b6801ea6d878607f8af62bf8aea00985221458bea3178ca20c2a51ea75a56e22885f623ca23e493940650e9ee298992f9493caea009830a17d924e49893c24ca93524b08ba6944524f2ba80260c285f628b924e989a1b64fa8c7a4ad524f2ba80260c292ce4a7924e4b28ba29444fef39e87862bd8ada3fb8516077a8a13fbc09e1dd877a12e8c1a07f8e7a3968e7e39c8af61e28aea009a9d23fb826e4559172288a132a7c816ea6acca223b61332a291721e1878a2ba8ada29880fe2fa91262138ba223c8ceea15a9993fbc4ba1e1878a2ba8ada50a94324ff8d96288a1323fb80fe2fa925a2138ba223c8cee42b904237886464bc4fef02784ba2bd878a2ba80264eea8363fb816e328a9a984cc01e2bd8aea00989fe2808a62042837a181816e328a131a7cd172451914e2e78feda7bc3860b44dc70928dc5a7ad1c646d91be46691aa4738a2e2a3892a365871a43d69e73bf8ef60968232050809e07862838a0916609791b5a78cc72052a1518a0c26609b9115887d1c62e791a54b1cc7a31c92c580fe03e8a0832288769af50a931e4bc94329fb93419c9ca8e9c9613350892ba50a931e4bc9432a6b861e31da131a77c4c266d6837a0d9421a76c98ea7369d71e1878a2988859a14e80a9336187a14a18588fcafe9478aea4bca23e4c769d345a826e508534b39e93499bcc9829bc69c30a9a7fe10ba84d371c78a198823a3718a118e0d3424bc925a00780264a2a9521b182aa8e0a17d8bde2f686b53c736fa9c14ebd3c623e891e4eb53c74f189064ea66f31e1a6f1a73c7861e280f62988851324c96a32469cb1e18c4222b4c931e28c912f6c7861e28bd9a71ca661e28daea70c21e28469bf09991c5a6ec26e45063b709992058e4c44631761d3098922986de1b68e4a1d215ea3b58e4c57215ba1ed88fd3420078026152a23ea54928a1b1a29a8e0c3be4ae623f1688026142925a0c392ba18582de88f61b786da382161a391a6ddafe1428fa5a6cc4c28a469af1e28142056a9ab23b93eda69cdca1e1878a2e28ba2a0d885a03e9259a68d22a0979165a67d36e1e4937d3fbc90a9588fee33b699b2868aa9a65c95a4266993868a316161a331a63c9d21ef698b55e9cbe09a98bda61d6ca097951da60c7261c69b11a5fd5ce791a97b2499e2da5dc26e5186927a499205a5cc2665de696f09b8266520696b56e870a566696709e9679541c26e5416963005817da57de8e3209e61a56d80e69582665a368a32288c5d411c06ea28428b0a29045a55c07e04069530a783da2bd8029a53c7021b9976da52c27e59169470988272)) (q (ReplayFast.packedGroup 6 0x9fc9639aa5c61e9d155ef24795edaa4cd6a27051bbaa491ba59c922e48c997a28f8a8e09e94b6396998a36598b6192a74e65b8202291802a1f680d262298fe3879b661c5910243d904223c8de22e2885d993ce5a66251bb2a8aa9239691ba28f820e0c3aa96099a7925079e0e365871a3878e3243f910244290423c3825a050a64e4369f260808a4600a9d1a034864a3789c4a2e2815a9839f15993c8669979f1546ece5aaa497e25fc97662a38a2eaa58d961c68e1e38c90f644088f223e90425f187d25c891ba191969a148a64daa8c6c60ef86b546ed1be46e8de296c8b8a5f58202291802aaa7c0d221765bb3898a4696e6a93aa4967228f997a2a3993a2478aaa414a4de396998a36598fe6d99889aa4ea92aa782660839d1a7839d9e9fb8e5a7cf6a9f5f897a25c897665d08a8e28b891e92799a22aa6a93396aaa20c3a792aa58d96aa78a3e0999eca5079d1a78392ce1c68e1e7c98e32080910200a90423788b8a2eaaa926aa6aa39e4aa9e099864a7466a9f36597e25e897662a38a2e247aa9b1c6a811aa5e76e099826e51e6a93197852203382f60ec59ab35a99a9aa3c4d21b88c7a1da8ceaaa2d0b23f16a8718f86565c356935d496921b0850e5ae6a832e7a6b1a9fcd6aa3768e32e78ba25365d431bc86e67506513a38a5126416a7b31ea7d1a9dc01605b6a7313a84e23e3489342990aa9378ffa38c8a762246a6f0808029a9ad2ce9b6861e2e79d599b6ca362a4879235aa6d99f3c8661f2a7cda99d5be5dc825e64266e30e9a6e20eb59a786999a68a46a633668d967586a5f571977a0979911a96c78a2846a575e1991e09795d1a94cc1e3396a4f5d398e6097959da92d9265e3825e576663f288a63da91cf722cca92da90d96e09c9f25a8fdf2e09c9975a8ec7e22656a377cb92ea7806a3323d891e7c36a2f4ff82724886653994a7c1a8ac21a0266a272b78aee3bb8beaa026a2369c99fe6ac8d964b36a1f0a8829a1806a1ba86875e1d487668c96a1ba86a30a1d8a3a1a86c7561d3a305a85c7da0266a131c086ea6264bf303d8bf2a7565131b9a511a83c85e214aa0b2ce87c1a81c1fe4fe93fe80c6a034bc92ee80c69ffa7f826a0a09969a7fd4ae09c961996cca2296c69fba7c826aa7dc28262c69f355b8272524561324c892a23f9611a7ad2ea38786be152a9d343f8f9e1ac50db26b8a9240d49df31c8fea33a89de43690a566ce7d24048ce93facd9666c40c73fa8811030c0c200080c5375cdd62788de5a69c9222e796b5a66cd96a63cc7238ea5aa9f468df2a48a22a37690f35a8a2213a8ba2437d0de61068df2e7879298fe63e379599736699969275d777b69dae7cd8d9a4b350ef35a8a9228889c29d08bbe36690d243b9d75a29c21e03ca8a319a824da24d1f247d8029a22d976a1cc26a58952cf28d8a921e48d6a4b3683b587826a65b4af32b48af19fdcd6a5c7665f257a65d9f3cd963878c729a767b72a4879228fa592434a7af2ef89bd9dfc6c2138876997bca5297b674f28fa741979e5e656e86f655f6673513826a59166271b0876997cca929cd65e71b786ea56665db2e88b9e5a465131b786ea63864b792d826a09c947592dd66e0a0944591acc4638963a703ea6552c8c4322c863930cca8a58e0ca2e9fd49cb15289c988fca1e9ed5b4b28f9b49888ca2e98956b728796b5887ca1e979616f28a90ed84ccc128e4603f1bda8dd7f1c72aa435eb3a219eb12cdc912a22454f2cd854d432cd9e43259a70faa74d530cdde9eb53e799c8e2a7f141f726c81f54d2ca8aa66532b2d2a98d4c2cb66a0e519301391910a1ca3e9f340470a180450f7c4460f7530329199a54bace1e1baa6654b9cc72a0a8e354b7e59e24d905e42c8ced4b3d4c226e52bf24187ca23052973698a114a3ce1e97c526b1458459493e3b283188828e9518b39f8e5a1e1801e2bfa51e39e8ada462929e95b8c5a6bf830e2ba8af632791ee48c92424868c7286d518b1e1801e3718206a208e7a2bd8ada4628c5e145877e1b6830e493518b1e1801e3718206a208e7a2bd8e262739f9e0078af62b683da6bf926a148a74a46292964a2526b2b6801e6bf8af60f68aea2faa38249a928e9d2918a4a5c266477528f1e18af61e28aea07781da328885a23b899549ac01e2bd878a2ba802649a810e0798ca2237817d49ac7861e28aea2b68a464f9524f485923248e924248a91fe4608a8e24a8a3e4b24dc707f8afe2b68dc639c8d8d3fbcfee493858a164a1cd499c516118524f8eca43a163a1e944cd2ea4b992f298b92dd3fbe3f6888858690e4bf32ba8ada2fca9da2fa4dc72bd91320f983da2bf8aea3968e7249992ce3718aea2bf8af639c8ada4c08e7a4be8e7e4bc801e0f99afe1e181fe3fb929e228a74a07787764934fef4c28e1e3fb91ed499cada00791320f99afe2bfa51e0c38e5a07f8aea39e8e723718af62ba8ca286d926a499924149acaf60f983da4d2940650e92be0ef86c635aa2cd499cc764795133) (ReplayFast.packedGroup 6 0xadb956d8aceb66a18971eadb976187fca3e0838231179c5e6389877e1d2aafa13785e687f86da080886e04e89ce3cc84620a5aaee8ac845a0f88cae2bd802a99882f61808d928c097eaac896f231da31d8c0ca3e097a7725c69542387ab798ace80e46d94765faab225bc802a24c99b62e28b9eacdab4187fe986307a1fe8fda4568db61ff9bf85eb0f5a749179c74aabe84de87f8c520808e228c8844a1df85e617aa80e5c7ab228c0856e8ce45eb8eeab3e8ac45e732c886e372a51e17a85e62b98afe943a45eaceab422f989aa2e7892291c645f1f683c9915e80eac86323137a79a87fc202ac19f9f0f5a74aa615b532b5a795137df9e1de9f9e183874aabe8dca137ab6613ea71a1a4a7226d4a1fe499838e0788142aca97623e4973d87fc772ad9a79e9bf8392917a352334a4556d4cdca9c886929c6ab6618387723889b528e7838e9faab620785b531dc8e228e7a40e15ea205137df9e080874aabe886e1979b52ae1a54e137ab1aad6877287f5b53197820241ca79a1978cb2372aa4608090721dc8e226d4a2ee6ed871a6cf62ef08090727e8a7496d4e2068d4a40e91584126d45f9f080874aabe886e8bb9f9ea18ab6613eab8214885161dda54e8f2a1c28e8a37a307a321ae0df9e873c7461df5f9faba886e1d2aafa8bb82027e7aae6ae1a1ce1dda3ca307ab826cf6b87499aaee38961cfab9a54e137ab82307a3b28c684128736b836ed96ca6b88d963878a3eadecc76a095f9faba886e1d2aafa8bb918a0808522ade926a7e7829e159802a99880ce0bd860207c81e20ec8d9223c814205a8b8aadf8a3e083a6ca3746b7f5faa99a5f06b7b38982029bfab7600a829e9d29285addc0ce0bd83a58bbc20232c8e228bba862ad987468f467570a5829e114632315e9b058bbeaea3728e22925aae641ca3ba8f4a1d61dda322104a79aa91a2ee3e3649746285221588c3a0f884520a5802a03382f607c81e20ec816a9258996225ca462754563158aace2758b421ee9afe03ea7560ed45631598562947488f2238a72225544b512ab739dc871a5c66b6f9c6aade387a66644090429608dda9278a3e5cf6b6b937a665137dc9a6cf9a3630782aa137a1a5ac6c71a6ed9d226ac8c1e1b1ab199e7eb6687f9b3e5b29bb69e79b25ad9eb661c6870a7696b67785872674f544b9dc971a5128e1e2e8a66640c8dd59dde7769dca7f25c663f38e8a37a8fca2a5ad8c142aca6b5f27f8a021806b5b5b29b063e39bb63878a3e610ab5740ca665ad4c4d666d6b4f2e89a6dad2d0329646b4732c8ba296b649720ea495aceccb221b89aaace5b330de837e6cc6b435e7864a7336b3f9dc86a68e16b3bac7a3e9ab3ca0227f8602a87aacdacdc7da0378859a5ac14a231557fa5a871a1c9957daccc0760405a233668d966886b2f0ec82f61d16b1755b84ee67f6ae7ab9971e1919695a18cdcaa18ab165c76b1f248ab1dacaca3e0838dda9b2e6ca0966b2717a85e62846b2351d84d65bc6b1f24c95e98f8c86e26aa3e2a03c64aa0363e38f8825e24895e9ac6c4de8cd6b1718c9c75ac4ca2228d9ebdac3c86623e8c82a1e8e39ac2c8fa9246b072d19afdac0c16a07b6aff39697e9abece7a46e6af7440809e3bc8231abccace3e96aef2d38fa5abaeaea1c6872a6fe6aeb78587127146ae7192865a67f6ae31f888edab7ce5a5c66adb1f483c9ab5c64a9d36ad32ea8a921e4a63dab3c2f600a6acb28b8a8e35a9c29ab1cd969d36ac309e9491aafcdb62c09401aadc71643d6ab31c6a669aa9c14299766bf23e9e5d46ed1ba9afaab246e9e7a9afaab6aa98a2e2a39e3270aaab1aade6be07faab5aaec26e5746ab746e9e7a647a6be79b8a6221b826e5749cb603d81fa88888f223eaa0e1f49e5d6ccc85a6cc8855aacc1fe79b6aaf78c8d9aa9a9cb5aa9cd6a72d673b1879cb59afd1ba79e991e0999785932cb423bb5daf366a6bd75cc37a743c07e0425c2b24787929328aa9500e66297d51bb46e9402198821e07f9c2a65e996e62da222247892e64e924652d5c2b07f8e5a70a9f3e7c98d962889d1a7838d6a1c68e1e38c90fe2efa7c170ac66207f8e5a0878a8e28b826e76b92467439c2a7cd9e0675c9ec170aca2e2a38d6a98b89c27779eda70a901e9a6cd969379b65743dd0e98b9cd176bd57256c963a587871a3658e1e35aa69a38c5d731c68d96387891e43d540321b940265e98da28b98fe75ca49223c891e24b88fa64e94b66578a6203d87d207f81faa835d73414a4de971a64d500d4027679d1a366861e783a49e3e190ce96c81fe7c954030c3826e3969401665c61e665540328baaa6500860e07f81fa092824275caaae76b9f369ce9d29aabca2e2a3886e365aaae9d09d969fc9e05aabd2f67279c7a00a870a38787da43d88f2a835d7775d9d29500c86e07f81fa75c8a6249180f6282821aa83802a23c940288892f575cdd727b6a62e7cd5d7375ca62eaaadd96781a7f27435d7375c9dde9fc9cd1aa9d57256495b2)))) (q (q (q (ReplayFast.packedGroup 6 0x3c3881220787c627b927a0964f1f57995aa3c1cb9e3384f039378e393bccba23fa4eb32e88ce1373c05a1ed4d6308ba9a5356c64aa9f47b31ed87b242f80522ce83b5137de067b08baa33843df387871a999a7ae43f40730f7874aabe8dde01c860e16684de5a58ba25d8aafe338cd96387871a97244df01c877a13783de01c8dde1d2aafa3568ce29dc4d5bab784df0f780721838dde1d2aafa1378d963389e029d39c99338cd96166860e387871a99991024108de22e89a9a9d399fd21acd6a158e7a661044df1378e5a78544df13783de01c859a1d2aafa1dc8cb23728e5a6ac9c522e884ca8d1856221a83e22e5cad22b88be921ad26a1148c520b345637148cb221b9bb6a9183d615844df396aae901cc0725d884de01c8e5a5fa83de5f4874aabe8dde2a88e1e1c6a66643f91062ef90da42c8ce1137c07239697ea0f797d21d2aafa3778d965bc8c761ca8e3a44090429fd8dd901cc072358886a13783de1d2aafa1968e2a377aaea3568b961429a3501ccd6221a83de1d2aafa38a8ddeaba8071358eade21ac4de1488d62ab984de148851638a84de0f7874aabe8ddeaba8776372886a3739bfa6cf9a3631d8c1e2e8a3ce8f2930a8f14dcf3658e1e99991024108de22e88f8e0ef99d5358c4de1488d621968e5a6ac4d631378e5a1459bb67149e16aba83be1dd886b0f5a2a5137c4de0f7874aabe8e5a5fa8d961df86da5f48aa25d88e1e99990fe44091062ef90da41090b221a8e5a5fa97d23778ce333896f121ae5b25c746932128bf5137c3de1d2aafa1378e5a1a4877e1b68dde21aa772356caa2387a66609790fe441961a5508bbe43690b2338ca9231da7c226f8dce21d88723374b97377a9869dc8c1e387a66609790fe441961a5508bbe42c8c761308ce29f0486b137aadd1a4c77e1b68dde5c680739dc8d960838aa2387a66609790fe440910a586915a4588bbe43690423c389ae219886a9f0825a3f88d6235680721a44b8f03e83b11a4e7b63788b8e1f344df0f784de08180569e69265137c3de1d2aafa396869213746d79fb9d911a4c69235a9d226f69b067268c760ef84c21b58c1e8daa68e8a446d722485e91a4dd0a6e79e02711864a1b184c28c144df1b58e260f7874aabe8e5a1df86da37784de9f0901e2efa4de4349b4a2248692748a66a7264893015ab051b5c3de1d2aafa3968dde137a6fe9f0901e2efa4de4349b4a1a49d226f69c9a387a53d1a4e7c22ef90d240b8eb2192a74e87f8de6365809e2e283b66ac45630ef8c1ea6c44df7cb9d0a7809c463658e1e31d864aa0943df39f84de3558e2615884de396874aabe886e1a48f1e1de856221b84de396874aabe8692224a33a0808cb237283de142aaea0c3802a223a6629178776a198bf68f143df1588776137874aabe8cb221b9b529478562396869222485f60f7aaea8fc46930808e5a32c85166d4ab06abaa51e0f5877a148aae63728cb2145aa461d287768f1a37a8a9a3a28708ba22e5857e1b545631a485623968dca584a7769c8488f3708db692946931378d563898dca15896121a48316396a3229c6ab660808182183874aabe8cb221b8c1a0c3802a01880ce7e78392ac1844a0f981e207c8772050816a02388f2adf899632a8a3e08387ee291885a096878e3c08f063fe90423bc888e378a1fe00c80ba3ae8ece04a811e8a28cc68b55f9f396a79a17aa301584c5621378d561d2aafa21b961238947f736587f69995613197820241ca79a396865eaba87723728cb2a91a2ee3e39ae22e884ca8d14bd72b78afa31745631378d563898e5a1df87468f8886e1378d561d2aafa158820241c9f9e30e8c52396a33a32c8dca8dbaa6e0bd8bd60ec96120378dcea03ab4226aab22248a3552f5e6628f98bd636da45d8f9d0be2f989d62b9a51eab3561332c886e0ec80de01d808226a88e25848caa8c4a3de331a3e58f8c4de355a3e23894f1f9dd8f1d8f8c2029e69f9d8dbe9a246d633b46c825e4575f9f1d2aafa158a986307886e32c9f9e6bfab064c08b3e8f889aa946979d7e7df9e158c86e1378d56080877e396874aabe8cb21588e263148c3a0f884523e9a4961d14563080918a1df8e5a15882969539afe00a80ce2cfab2d158c77e39685621d163036c196ca6cf9b268c09bb58c8d1b250b92ee4cf931a8c0c20e9fb456321b84de355918a1d2aafa158a30238947f72e887f58c0ccb2372aa468bb9b063e39ae22e884caa6445630808cb221b8562add802a4bb92863078fed8acc1e20508f91137ce7e1375b331f88a11512cb9ead444e70c083060248fa9049cc1e139812682f45e705a8995137ce5a1d2aafa137a2b2179865e1839449179c4de8ac874aabe85e62249b321ddab728f45b3321b813a2738f326cc489312eaae6142a986abaa80e30794765fa96f224c81263658c76224aa516ccccb221b8e221dd85f68c0aae6142837e6cca98626aa7b2ad063038c08c1ea61850a5126303abaa3c98ace862ad9a2b2097a772) (ReplayFast.packedGroup 6 0x54e401393e8e7600489b229b9ca278aaac678e4a6f28f8b9e3389cbe3569e7526ce4fa39d8012083a52a25989b278e9e261c6a65670049b394a896623c8a4293e8e760048a3e2e78ce279987ca222900a42a9c1d222d0429738de69a98811004c20e28f8aa272d938a4e49e327a283de3658e1e1c68ce279ba6662e68b92290a52a43f9102441910a23c89663fe9042973900e3c39e5e376825a21987ca3558d5e05481562308eea2758c7e29b89b21e38aca222881600c80118fcccc623043df1e48a9228f83dd8f8c966a00639b9988dbe917633b259a5298bbdc861c49bcd8b5cd9a18a8dd96c5cb322f9530321990d942bc28a01a8fb13d3c6e68fc4c9732584d21389ae1325dc4a12f9bad272c9ca71284ea67549cb13184d26aa446f147845908cc0728e68232a18807232597825c7a33a5cf86be9278f922728f863ee876a11b96f1325c232a188dca01c868e325826272c4c9701c8262755870a152873213ea37908cc0728e6807208ca2d510ece1e99192e908cc2321af80728a3826291c96f209a947610e97e2134876a3ee8fbe3f090022ef904242a97c23258dde5f48a9235aaa7e26e9842375979e1e396962e2895e9cc4c9701ca28e08c82625bca47210e97e21af84d21da8fba40090aa5f0a4de6d597ea3f190b209a947646c91b63d3820232550ab23f815aa9e4f4f3188cae3d3aa5233a8ce65b28c1a1168ba214396953d3d1b246d89225e782024c08a46aaf9b1510ec0728a382625bc843a39497e9326e3e296c443b1af8e1e4ba90fe4438f9e3f286b61da83ba0ef84baa518c46116423301c97828a3a472704a496943a2ee01c820e704a49646ea65679693864e0843a0808232325c02a05aaae121ac02a99882f6033816a1f8809908cc072704a49646e820e9959e5a10e8dbe3268c9608c443b0838a3e01c9e6a35aaa7e21aa7c278b9a5640780fa2578efe990825908ccc6201c820e704a49646ea6567968a3e4e19382080a51a32b843a6958ba21328cea42e8ef608c80ae00aa2da78b443b01c820e9959e5a28fa50a10e822a143845a3068cde429a9e642e443b30786c60ef84c233b90a642a90ae3e68f4e41086ae10e8582375665723f815a096a696a9e65871438451942cb8a2e7a50a78b651b4e193822489e2e0809302291aabe2c1650f3728e8d942c95e29187d203e885d925c0729428a3e3658e1e6d990fe4408f9e4108dda355a46a925650b3949e81925eaa208a647301ca301915d00e40963f78fd9dc21c09e158fdc6e61c69e818fcc6f274f63e779a86e678063e327c82598e6ddc28dbc2625d8633b5e086e65d8632307c88d607863038c086fa1b99bf98c0ddc21c49c118bbc25e57362db998a45d8b5dcb2098971d8a3c63e192978101cce7e01c5c977459cca7258a3633861f707eaa269ada9d62b68aea2fa56ef2b68aea2f9508f2da8be51b5c21ea87aa5a423a03116ccaea1e28af6a6a4073396807216c86629c68676183874a39e91ba8bb8ba207f96ee87d8ce22798a221b59d0987ddc9a9d19e017e7cade2bb8be916cce5a01c81fe16ca1f69c6a28e1dd874a39e91ba13ea2eead99f9e0c3a30207e886e372a2d693356ef5bb9d218b5c21aa8980297e7c74a46e8ba207e8dca2fd9f9e8f185168b5a54e8b661f716ca28e1dd807207f874a39e91ba3968522ad984fa7e780fe8cea4cd7e7c86e37389aaac7a43e8ffa3c28e6856e742879273345b38a3877601c81fa07f874a39e91ba396821e584829a87d85b2933807e7e745b3087961216c85fe27f8b7ea41824d16ccdca2fda86621b81fa3cca51e2b58fa63899b52145aaea8c885b28f161f721b85220dea6f60d9837eaba8dce26aab1e90fa44a8f0a01287da3fe202858673362ef68d9a1a085a3f18b5cdc6032a2ed8a3e3e28b580721df86da1d28e7a46e8e5a8a3a303036a3018c8dd2267fab1655b9bda2e8893266d63038c0aa06a808a222a489c24078bbe93790d26109ab299a9a358a3c0728f8809e8b581fa07f874a39e91ba3968dcaac4a8662fda3228db8dc696582960a784528a3636f21b89aaac7a36e908a3deabba3e58f8c77e396a3e21d163f367f9ab29fb9a198f9c58688363e38b5807207e886e07f874a39e91ba3968dca087a4ce093ab12a198bf627faa1e8a3a3e28dbaaee38884618f8cdc607c81e217980298dbc86e26aab1e8d5a42291ca3de162ab158a3e54e0f5a28e6cf9bb63e39b061918ce18cee71a372820a086a9ae8bb62d7396877e8b587458c8dd0aa699ccd8bbc1fa00aa302a81aa024c68a222a4a6ed8b5c07207e81fe1d28e7a46e8e5a372a6f6ac4a2ee02780d68c0a2d58bbe6f6087877e093a2ee0c3aacd8c0ea0635aaa018bbe51e1788ae694262d7a818a92270a9a64079ed2776a69a7095f9f0c38029781ca229a85b4b085a5855bbe71a7cbaa96769561318185f636da51d49ec0f6995407339f8071458d6ee66d97dd456c7922488b9e2888e1e9999102441910a97390b2)) (q (ReplayFast.packedGroup 6 0x7f81fa5e88f822888a9235aa74227089ea366901e40b8bbe76390023f290d237588663d38e5274f9d9e1af88fe8fc87693e0c0f629897a29bd9d927c39e023e4815a71145973e6823207fab121659cce74287922a489be2ef90d23e099fe1948baa37889ea8d0a21d3e0c23207f85967428a92ac49cce1e489be2ef90d2407900221b913207e8f9a3e09c76366862a964a30d3e0dcce4bb9bda21a9cfa21987ca23da509165c5963e6863e08c81feac48f822a48d6a2708bbe4348dd6a198e526aaaad27b24f831658f9a18f886e08c81fe07e87b601c8dca7af9a9a2ea8e528f99e022fd9f261afa416837892213a888233baa8a1da45973e6863e08c81feac480f21658f829d08d9a39490a13e0debe7648f826e7850e8ac9e013e0c6f2366863e1b28f829648e527c94f834398fca1da84be711459708c80f23e6863e21b81fe07e87b6ac48dca0878dbea29866aa87a51a2a48d6a270902e2ef8f824348dd67fa93ba940aace6dc85461b285957fac86e1e49fea394880ea0da4728f5651b21b93fe7af9c4694086fa6e786ca12f876a3ee900221a9f0ea8c88661f2a50b05688c58d0c9228c3ce5274650a375baa7e7674f9b08c80723e681fe72c90a279a8a922888d6a2708bbe434a7463758d9a755a6f66958ba27ee56933e196913e6c0724e1938208c886e78b8a368c3860e07f81fa72c9e6a18786462a49d56695a73603ca8a64078f9a940822a7049386770a3028d065031438e52925c1f291cc86a26563431b183be1ab8546ab3630f78b81fe72c9e6aa9f9fbb3949e79700d2460879c7549dc6e698947b314792790a1d2760a187b255b57c719486c2136a5d11ecc23221b81fe1ec8a6203d81fa7489d0a26b8a925e89cfa219843a72657a31f4895ea8357174ba82ba9df47b308c81feac49d227429cce2a4a736407a4de4ba9c990a1c23249d828658c8d9618f81fe0ede746586428708c807207f82860ed8d961eca50d5bdcc7e21647b303d8a6218f886ea76898e07ea746a8393fa13d43b701c8dca3a3886e08c81fe50b94320a180f6298898e07e84f6a83428708c81fe18f828636583b69d19ebd0edc23201c81fe0a18d96ac4863e4b383b676482169fb9e010edc21e1c09e02a8d86be38783de43f8baa3e79a9a1ac866aa29854627fa8c10a1eb1218f886e7cb9ed22a48d6a1e492cea37828626ea63e9c69f3e03c902e2e2866a14a8f820ed87b20a9a30e1d8859d49dc0725739e8272c807208c81fe79a8d9649d91ba5bd9e2e9d190a3183861e42892455bdcb9e9b6527779a8d9621b96f678b80f69d1860e191927669556f735a8a922888d961e489ba407a4de7049b6677050a30879d550a1c7ee2a48792a888baa98f423301c823242882854e4c1464e456eb59f84b15b9d04296c5693433a5b1428c26a428539305296e9428c012428a471458ca922888f524018bbe9cd50a300490a25de89020528d9639d9786a63872a5b8515b1c69159428c012428a5ee5dc50a3004970a39d978628d8b9e21cd74e0f7cd961c68e1e338a66643f91023e79042374858a15d86b10a1c07208c939239580120a183de51b948239d947a23f8702365a98e056945110ecaa210e43df395801221ca4fa0f797aa5e5870223fa99a05696e50f7c01221c89220f7863e5c597069f397290f7c8722488b9e28d90a23658ce296483de5d650a32e7976e5f3972a1afaa8e5bf487339d97c65fc8e7693e97a25d9870236588f6387a64a5bd4287004828639d947a5178872395948121ccd964ba91024108871373c9227ee487397b9466964863e51542870049c02395a33a93e82865d4975e5db8b9e365a6da5c142870049c0293e86e60a1876621caa862598e5693ea33a2e7886e1cf91629128792428a43d21cc922aa142871b980127008966395a4fa8ce828621c8dce5ea92ea338910e9768fca9df96ba5b9873e14384d28d04dcf395a4fa8ce82862e78ce25f7aa7e5ca48731b982862a8886e248979a5ea89ae2a492ea338843a4438ba233688723f2876a5a48dce1cfa33d700ce765d98e7693e97a28ce97d61e48a9239597f20a192ea43f8bbe26e8d6a5c8539301c8232004946270093925de5c0339d9786700a473395978d700e4fa5dc89229f3974d4e4c01293e977239d97862e7a33a5df8e565e38d969b697094e2c93243cc14aa63502726e90262efa50243490f13fecba23754f53249886697e4de712e81e1376cf523f145c71718a11356cace3294c7f1e284f518cc64a18c9c612e6ca922e7a7368878bbe27a90d29644b931caa9dd004c2620044acb433a591004c0122b2864a7214acb0049c862b28e567734acb0048d969d39dbe290aa4e365a4fa39d9db22ac9dc6259a59276e83df433900242d4013004864a39583dd26cc25e55643df72f8e1e1c6825e999955a441a4fa39d900e7289cb642d83de72aa33a72b4013395801226c4a6f0e7869926cc20e28f825ea92871a3388e76a958b9ea99a5eea97a656) (ReplayFast.packedGroup 6 0x259915a5535163187aa6a7514eb301c956e10e85627fa859608c8286a988a5a2ac88f23ac4a87a989cbea9a9e39165c0720a1956e7fa843a158aa6293ea5ee16593fa7ee91622a1861e753a91e4e2516372f861e75845970a1a5ee93e807210e85621659162553d55a56082169fb959d458c07255b9fea10e8562a98a7462a1dcb67189caa1c99389165c07255b843a158aa629d19cbd158c43a08c82862968ab201c821e2a1860e093809e158898aa298992458456308c82860878a5a2a1860e093809e10e8a9228880727fa85961589162035954ea699ca235a89c2407a4deaac9db1553c23201c843a4e3939680c51633d4a9a6553456310e956e01c9cbe15895d9165dfea08c82862968a8610e956e2ac88f201ca5ee9bd9162553955e165955a19194d5557da4e1919ca9553dcb61919a59458dcbe1919a613d4dca21919a452a1c43a08c82862968ab223c80723d48d962a1898a2648eb12a1cf52365823210e82862968ab223c807239d8a863ac50e72e88b9e6914eb3288a74272d8b9a7284a8701c828608c8a5a2ac843a3d48e7628888f297ba6f62a190e616594d63ac959d165cc723658a224e2871a7219a2635a8595439ddba3ac9a4d2a1cd962a489ae2a89cb67979dc696c88662a14f5310e956e08c82862968ab201c9cbe35a8562576898aa29899278eaa7e763456335a956e01c843a28882320a18a5a2ac88f23d49e8a3e09e3a9bd85626984f53261896278e9e661e48f5291590e543bc8663bcc4ea2e889dd204c26a564443b55b82320a18a5a2ac88f210e865218a863e2048ef243b9c6645889662649c6e6bd9c79458c43a18a863e55b865220490ee71982320a18a5a2ac8ef221b8e76554899e71e915a71750ef08c82862968ab255b843a194862a18f88123bc88f243b8966a29899267d9a026bd99ed43bc2320a1843a1838a5a087824e027956e194862a18f881239d90eea69826a55750ef18f954d3bcc60e2969a0a7209cdaa29821e55e824e027a9a674a89624589d05204c28608ca4fa39da5ee2048d961c08ef29bd955271e938a71b4ef367d94ca4e29a01204da0a9bd9c8110eca2208c82862968ab223c8ef2259899220490ee35a95662e682320a18a5a2ac8ef2262896620490ee35a8a9226b9cc6219843a72255672a489ae73f886610e9c9d43bc8123658a92781481308c828655b8a5a2ac8ef2264898a20489b675d90eea9f961543bd0ee7364ef328882320a18a5a2ac88f23bc8d6a5598e76553826a8ac55673bc8d6a55b8a9226b828601ca5eea62826a559886610e9555553c26a55c4ef355b88122a48a2209aa75a9a8481355b8a2208c82862968ab223c8ef22628966a2989925538d6a204ab465858d961c08ce237890ce9378e3a31c9c91585ca5a2ac898a28888f22e69cd9204ca227349d2a73f9a021e48d961f28baa204a506378554f08c828655b8a5a2ac8ef2264898aa2989662a48a2223c954e5858f827369eba69ea90e31e9c31553ca9228896167b6aad26ae4ef355b8a2208c82862968ab223ca1f609a954e35a957a3bca2b32e6955d3bcca5a2ac88f29bda5ee532956613a8ef1553c26a87d82320a1956e2a48a222968ab223c8f82553961657c554f09aa1f608c828655b8a922888a5a2ac88f29bda5ee5539617365a6a1553d57a58594f6a438c7a55361f755b9fea2a48a2209a963a55c8d9635aa6a17face760a15fbb556861e5605ddfaab9d59763de32ab49a5966ac7ca9b4556f39582853e0ca921e48b9e3e053fb9ce9d590edda2a2e89ddd0a1c28609a83b5439ca222a489b9437c66a67f4f9b03fa6f9379cdc298445972e884ee43743b701c82320ed807208c9cb23e69dc228885966659d55165c07272c8de608c85969bd82322a48a2201c9cb23e69a5639491ba409e7a26104de701c82323e69dc27a0a3f63794f9b35a83b5379ce1e99990fe2ef823201c81fe79a8a229f0459701c9cb2165828678b89263799e6a2a4879235a8f822e79fb9165c0727a09e2e28d8232770a3f6387a66643f8bbe07f9e6a2a499a90edc1fe79a4287165956e16582865638072573862a3668de60ed4287165956e08c85960a1a6f656b859653a8de65868d6a01c95ce18f8a9228886e61af89c2994902e2ef8fca434876a0d18dd5379c1fe08c42870a1859601c823207f95ce379863e55b4f8328d9025379d56e57a961aa9f8e5258a45970a1823201c8dca1658de63e08bf207e92ee3e6868a428e6b64914f9b37982321658a6207e92ee0878dbe4284f83379823216580f62988f9a21ba6f671d86f208581fe07e97a273e8e52746a6566f64de708c859603d8a6201c886e3728f8207f81fa379868a4918a0aa83898e87d4de708c85963e08f9a18f80f64398a222a48d6a9d089c227c8bbe4348e5244c8a92270902e3f2901e3bf86e61af825a1da8142379513368d984278350e736f8232087859607f8a6207e93fa428cc7e2844f833e6863e08c859603d8a6221ba6f6))) (q (ReplayFast.packedGroup 4 0x54c6463fe40a310e82320a18a5a2ac88f27fa80a207d8e5609481fe9cb8156259856216581522779d167329af673d49df085a49e9fb8f862b29ec5054de0a0549dd5165dd9a75a9af67624563aaa9f35055c2320a1843a02881f609481fe3959fea055425308c81fe09444df09a9129094c2320a1a5ee93e8a5a2ac843a0288e567fa88f29cba83a09482163ac826aa22a7ee56a42537669d8a562870243c41f718a863e07f9c71028c43a08c828629681fe15882320a18e56296859607f9fea10e80a2a2981573c7a839028c2320a18e56296859607f9fea10e8ab223c84de2a18f1e2599c9627781566a984ea028415728d8ce2054daf677f40a328d9aa67c494125059e0a21987ca1b986be1da8fba3f09002410a5ce23190ea375a56205582520548c6631b8d6635780a2945855207d49df2a19eaa69b9ec621984ea2774f1f09a96265798a363c744df3959f366a79ec228d84dd158c63e158a8a63acc26a55a4a872e7ab4d165c2327fa843a0a18a5a2ac88f293ea5ee9bd81fe158859609a94e658390ee58745970a18e5610ea871158c65218f99f910ec43a55b82320a18a5a2ac8072158aa627fa85967778a863ac91627189ca21c9a8767219caa) (ReplayFast.packedGroup 2 0x222cd6a375459733a90122334563279a68910ec7c69b042872e78a36410888a27aa59108cc9223e0415718a863e195970101cc23207f80a210e828601c9cae76f8e5639d9e7679b8d961c6815678a825328d81f72e783dd055e4fa97b95ca4e29e55))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,14315832778760),(4,4060005525695512089),(17,20075359784997),(28,16265550367),(40,8327961805343),(42,11548799724179985),(48,9293627408785417),(49,548755403131451269745732),(57,13354303824521),(68,13766483845257),(69,16934035070599),(73,8315621627681297),(78,64329925),(84,13237654560991785),(85,12527377613369),(125,1173551972791377226271),(138,25814925356),(140,4265295670975049),(141,26887663241),(148,2292093694841219615),(150,19662099983374),(161,3886938240195407942200),(162,20217631100425),(164,30646816933),(172,10277415978813956),(173,1803695849640841253),(174,196417),(175,10280715587439108),(178,45174949),(179,59855013),(180,15691170269828),(181,31316855428),(182,24472539303),(184,10347922430381574),(185,271158736221818028792484868),(186,10351220965264902),(187,10351222039006729),(188,10351222040579590),(192,24471752326),(193,30917873831),(194,30914203270),(195,51216927),(196,30917873286),(237,4330504077833441338),(240,7613043385126550),(241,10488934797694474),(242,16933632445590),(243,10492233332577802),(244,63532211),(245,88235),(246,61429931),(247,2292093078379194911),(248,119979),(270,8177644745035333),(282,4403900197238269999),(283,16593114715281),(294,54087311),(311,11220619126815),(313,29038825639),(317,13839375090820),(318,93363),(339,16868546826920),(341,30914203279),(342,1921456566119264700936),(343,8178677569393288),(344,25854794035223),(345,120499),(346,47802027),(357,1044226288683509637134),(358,28504847017),(363,10911423485731878),(364,17487013709454),(366,10913279717174822),(369,8670225564528307),(377,2217651881690691608199),(378,23667492909),(381,13081444705446),(382,3027449752200130366472),(396,6767922642973209),(414,25952604724),(420,8742248280051849),(423,8175853869495859),(435,151333),(437,8670223684940425),(459,17487022116011),(470,10492233063878159),(485,11406618723912196),(486,11406619797654020),(492,16588417086097),(493,14595962014340),(494,15695473642116),(495,15696547383940),(496,15696548432516),(499,276136600307456582733022214),(506,4439649310021332102),(508,293118359199330689171337750),(509,1173570270384864391209),(511,26491831430),(516,4329869108649946143),(533,15970888681608),(536,16524812852395),(538,3735818858037584516),(540,464946487989069919978536472),(545,4330643718895084056),(546,13237652943040565),(547,8706852508228258),(548,62216357),(549,32805065412),(553,6353047207184480341),(560,11759150178276422),(561,11757088458443790),(562,11759150178276366),(563,11759150178274318),(566,32130567823),(620,6765303649287705),(622,11970670340647492),(623,23376993233476),(624,23380215509077),(625,23380214458948),(626,8459665037886001),(630,1173552150229234515000),(637,8471211572),(643,17002750096008),(666,17072545411192),(667,8741761734501016),(673,3826100919570059860),(682,24202299093072),(688,17487022118121),(689,8742249091680424),(700,33350342356),(706,8460704588861608),(707,16934026161287),(711,1804118820294498826),(712,2021455024095250957),(717,7895344994361935),(730,31333396630),(739,4186425181040102545),(740,1173551973891825228319),(741,17074704208552),(742,1118066745567656317496),(750,12674635349135400),(751,213845),(756,8776947720344196),(757,16524537583779),(758,17143550808771),(764,8739563109429905),(765,17074703667368),(766,17073757851816),(769,16934034284167),(776,64311461),(777,62218923),(779,199467),(783,16313948932740),(799,27030013060),(804,17555867403921),(805,8459665574756913),(806,1778249864698686478761486),(810,34154340046),(811,122539),(815,2199422119911302156368),(824,2292093078379196447),(847,207629),(854,16524813912782),(856,2183723905202811417),(861,31317905573),(876,8989020060222626),(878,7444104811786046486),(881,26223129233),(883,3027305320353377849926),(885,25854794059832),(886,164653),(887,15421656855129),(889,15903242940054),(907,26267917806702),(908,26267917806654),(909,26267917802558),(910,26267916753982),(911,13449173917031486),(921,31854776485),(932,7009925527627107332),(933,31319215759),(934,20493313791503),(935,203559),(936,11759150178277961),(937,208757),(938,6795092920142672392),(939,8742243840086558),(943,203529),(944,207625),(947,201485),(949,187149),(950,199439),(953,207631),(954,7732335187937758230),(955,30657321157),(956,600858609788124496425001),(957,219929),(958,16455541544100),(959,211743),(960,28398220532798),(961,1173551972791377227807),(963,219935),(964,17058561815569),(966,201509),(969,5282166642213687336),(970,151305),(972,125619),(975,17144220060822),(976,16455825725612),(979,7893819194637855),(980,3609646662468796473),(981,217903),(983,221999),(988,8742248823245992),(990,213813),(993,211767),(995,23129511976),(996,4261370867760654),(997,196407),(998,8494304916230809),(999,213819),(1000,222011),(1001,30645766788),(1002,31061003926),(1004,5316783586016496644),(1005,208751),(1010,222017),(1011,11842745355909),(1013,201541),(1014,8177370823725191),(1015,5857215541300956164),(1016,7588219999861902358),(1018,600858610633168710823984),(1019,8601229325293621),(1020,13268983380734000),(1021,219977),(1023,1948797853169390665),(1024,211791),(1027,217935),(1030,172869),(1032,193365),(1033,1118121668854599150121),(1034,219989),(1036,196473),(1037,14680279577830474),(1038,14539542089475146),(1039,208745),(1040,215929),(1041,1034856863838970322959),(1042,10844766802308661),(1043,5588935808879710742),(1048,220001),(1049,28507736741),(1051,51728549),(1052,31853726340),(1053,16934021698183),(1054,199463),(1056,28506688165),(1057,203625),(1059,4476031121949298838),(1060,59857061),(1061,8742249089302719),(1062,8177645703238340),(1063,5318192614606393360),(1064,3627732534758285956),(1066,11759356201950751),(1067,969752721797568008708),(1068,217969),(1069,11760322838567497),(1071,27432946341),(1072,18500448966159),(1073,193377),(1074,26267915415087),(1077,30655221957),(1078,14680279575992906),(1079,4041746971185145896),(1081,3609646662479565376),(1082,11759150178277958),(1085,1173570163732780195902),(1086,51730597),(1099,27567425681),(1100,910247653372110352683136053),(1122,26223145105),(1124,23801711241),(1131,14114521690769),(1134,8459658733853248),(1169,13837351070865),(1170,32132898959),(1171,8317005546682424),(1173,4041146774212362280),(1174,8953353438332561),(1177,16243745966225),(1178,16243745969297),(1181,5766898569197935135),(1182,16588417872529),(1183,196437),(1187,2291811122908271675),(1189,17556943506582),(1191,61971139),(1199,11759152459977801),(1200,15969947570841),(1201,1201772814265016477826584),(1202,1173551410118320487483),(1203,2183899827063255093),(1207,2039434103625912880),(1209,3529349403372005657662),(1210,26267917517371),(1216,14680279575993933),(1218,17074570515112),(1226,32935873156),(1230,4295601049061874729),(1234,47270111824),(1252,7258430177813007),(1259,7262026318266961),(1265,17552509595289),(1273,47775295),(1274,8742247204226705),(1280,2272847928148046464132),(1283,32808217284),(1286,16248049867459),(1298,1173551972241622195729),(1328,8741145934869076),(1345,6061620638275615),(1346,16864778488452),(1375,8949356799213072),(1403,2217217242806245169680),(1412,13081444699286),(1439,196399),(1444,10950670636314677),(1453,3665026610401800),(1465,14820951566086197),(1466,6903389177123722254),(1467,17074703667395),(1469,4186954117535043716),(1477,1173551971209352867885),(1478,8952244112260192),(1486,34107846191),(1489,1173551972241622196271),(1512,1996074709655453241476),(1521,6903776413257325097),(1534,16593392079502),(1552,6777679135236975145),(1636,2861373215735853896214),(1637,2183829662056868383),(1638,1755761603414925012533),(1639,1097289300864635915751974),(1640,181047),(1641,4257602202076471341),(1642,293118248518866041565376534),(1643,6777679272675930153),(1644,1044226288683511472142),(1645,1173551973891829162031),(1646,8668436978553479),(1647,2202018058281445919),(1648,17477312207912),(1650,2805059747909703048717),(1656,20218434833935),(1672,8949360035687976),(1715,7473408101157508),(1725,1021444628315177932855881),(1727,30646815364),(1733,8742248823246024),(1740,16934036647047),(1746,6903670653176275999),(1747,9471478259026436),(1748,16731107334316),(1749,26267915417135),(1750,14868151087752),(1751,32000811215),(1752,54630981),(1753,26267916727855),(1792,2069662714813906709556),(1802,2093089445217868361),(1823,8738942885097529),(1859,7048441742037636),(1872,8949354383834655),(1884,7049060217328260),(1899,13237654554439221),(1921,4265433514420792),(1964,8458432946422353),(1976,33484286660),(2009,5660817894048296501),(2021,14311925762056),(2023,17074703650979),(2024,62216363),(2028,23038101347390),(2033,13218600484383),(2038,8177645703238280),(2040,11583438509350960),(2056,13830484038784004),(2059,17487425036006),(2060,26080785030),(2061,891347717867934217594741257),(2063,25803128375),(2070,12254926890029),(2074,13491064834053),(2083,13766483841670),(2124,8460566472516267),(2139,6777679135239344696),(2141,4476028846677742124),(2145,14316511207469),(2150,8315628468330541),(2151,3428939870628241453),(2157,8386548874665013),(2163,17480699440304),(2164,15419360444953),(2175,9859946765890056),(2181,3826385085903479428),(2183,3665026610401862),(2184,8328098127925),(2187,4185333226927053350),(2191,3982992300347912),(2208,15419375165471),(2211,4041991127191024181),(2213,10277415978813965),(2229,13237654554444343),(2230,2272793673363767234180),(2235,13202746009631),(2237,3212766662235806251),(2240,15418957790751),(2243,17553560748084),(2248,16451784221320),(2254,30254931601),(2267,7891757610333215),(2268,32122162831),(2272,4476745906694712),(2276,2021310365301481487),(2278,2355804021695460216452),(2281,16588417880721),(2285,13426093228057),(2296,30253326983),(2301,8952249468354079),(2327,16933632420999),(2328,15415751286824),(2330,64086701),(2335,10280714513697284),(2336,26267917774367),(2337,26267917779511),(2338,17072545407096),(2339,8319469927309884),(2340,24202298040397),(2341,152395864784187789717976033595524),(2342,4186954117812408985),(2343,10915478337514015),(2344,5588619768545176086),(2345,8530935482505890),(2346,8530935485400226),(2347,8742592823282888),(2348,3377775690813640562191),(2349,15413601665560),(2350,17135885954184),(2351,33468265096),(2352,16383207117454),(2353,27836912270),(2354,31865280709),(2355,13837351070856),(2356,7258432325296655),(2357,8742730259857599),(2358,182175760044829691606391856604182),(2359,211839),(2360,15489719176334),(2361,16935246204054),(2362,14388186927248),(2363,121515),(2364,15406061345323),(2365,4476028843976834072),(2366,59085457),(2367,1173497824663765557310),(2371,17487018164345),(2372,17479191789086),(2375,124083),(2376,8742249091680456),(2377,10351220562611727),(2378,59091664),(2379,5316502733550800912),(2380,23801450149),(2381,577218187818277472592918),(2382,2861373215666866762262),(2383,13449173915688479),(2384,203557),(2385,10280714513697289),(2386,26486067365),(2387,23129574020),(2388,11761417921008710),(2389,201515),(2390,153383),(2391,3429002803709505077),(2392,5912387943879447048),(2393,7296518382231172),(2394,6993530644792889360),(2395,27836909713),(2396,16589355557512),(2397,156455),(2398,32805067465),(2399,8777913827689634),(2400,215863),(2401,11911330875537),(2402,30255717009),(2403,8495816743920270),(2404,13237654829437496),(2405,13353361941129),(2406,8460291593556135),(2407,24204447889481),(2408,32408443537),(2409,63281809),(2410,196431),(2411,4330504077833431080),(2412,13237654822088757),(2413,6777679269319705141),(2414,8601510926979756),(2415,1118157381336404369464),(2416,13237652943826473),(2417,51304494647),(2418,1173570270730616077368),(2419,215881),(2420,13480089613266992),(2421,6633282058661958192),(2422,3608801138037805592),(2423,8177645701639816),(2424,59087561),(2425,8949356799753744),(2426,6633282058657485329),(2427,59088585),(2428,23376455572041),(2429,16934036673174),(2431,31998451401),(2432,28643007177),(2433,13483945434853432),(2434,55652489),(2435,8177645567419016),(2437,27971097221),(2438,27971129989),(2439,16524806543015),(2440,10351428197436934),(2442,3419218117959748),(2443,13041441353),(2444,10281058111080964),(2445,65389264),(2446,6020790444392734222),(2447,2183830766005553208),(2448,27955367951),(2451,16518611525662),(2453,2038411896700026390),(2454,26327889226766),(2455,27835835022),(2456,13356182875780),(2457,26267917808190),(2458,26267917515835),(2459,12964150640156720),(2460,6062176704157720),(2461,32928516740),(2462,13483184410629134),(2463,1145039672863351646028962),(2464,26267916753995),(2465,7570523912920931910),(2467,62740651),(2468,4263986241497625),(2471,1173570164624520418374),(2474,7296518384329359),(2475,8460705125734572),(2476,267108216900325312369371933348422),(2477,13353361944196),(2478,8706511870202504),(2479,2217327018047162325568),(2481,181071),(2482,25915572366350),(2483,61971013),(2485,12006201807130712),(2487,6633281917997047855),(2488,1739531016436052864063568),(2489,6633774846025162257),(2490,13449173378825263),(2492,32400311953),(2493,27025822361),(2495,64313509),(2496,5588940276184672790),(2497,1071571583011993446962),(2498,193333),(2499,64842931),(2500,17072534921336),(2501,5588725115503012377),(2502,8952248132759136),(2503,8949357888204312),(2504,8739012015108148),(2505,2183901962205174328),(2506,55652487),(2511,4263160527744565),(2513,4265429349724213),(2514,23666968621),(2516,2183901960055335480),(2517,46226083),(2518,8949356814462480),(2519,10312046829900804),(2520,293118156176953107276902934),(2521,10464713271327),(2522,15413601681460),(2523,8459662903009376),(2524,30104690746),(2526,600867924394477550082622),(2527,5768587832183255085),(2528,2183900653176516661),(2529,17062862832180),(2530,4473633003842852895),(2531,8737564460630572),(2532,8953353289661552),(2534,31855827620),(2536,25922836148309),(2538,17075377121445),(2541,1118157697169102237721),(2542,23380216819797),(2543,17475181265460),(2544,23380214458957),(2545,46226084),(2546,27560860324),(2547,1173551972242431447611),(2548,11759150178277902),(2549,4331880128472752271),(2550,185097),(2551,32392698532),(2552,4583547192311838263),(2553,271296174662301883736263684),(2555,4476738245257750),(2556,4476738245257759),(2558,4331351124730495057),(2559,16240656545837),(2560,27971625607),(2561,8176888846570129),(2562,15969947823752),(2564,1173497366922792041531),(2565,4331351125268727377),(2566,14114516705928),(2567,6837885538476686),(2568,8742248554809544),(2570,11760047558270534),(2571,16524812864206),(2572,32275012803),(2573,4476030499710358112),(2575,24202298038857),(2576,24204447887437),(2577,4258721903255246349),(2578,1755653242558547256356),(2579,8315216164059693),(2580,8176613294420616),(2581,189281),(2582,4185825808144715817),(2583,2292129434753871928),(2585,4042273701683843680),(2586,16524537583269),(2587,31326309001),(2589,2291809883942845495),(2590,6903391588219657802),(2591,24202299088457),(2592,65383108),(2593,7262026296771153),(2595,26267917808238),(2596,12524964572190),(2597,7472301448931359),(2598,13449173906783279),(2599,30252806801),(2600,7612422758411400),(2601,14868013200017),(2602,14389802781321),(2603,10280714513697293),(2604,8775843361131652),(2605,185127),(2606,34154062542),(2607,8953905748738221),(2608,4584325795825935510),(2609,10351839440555526),(2610,4757809466641222660),(2611,6489096157701104168),(2612,32122162822),(2613,8950041578339895),(2614,10351839440555529),(2616,3608800588281991696),(2617,3826102565609973824),(2618,20149715357199),(2619,8459670569719881),(2620,26746785123855),(2621,4757210232670917124),(2622,31316856454),(2623,31316856457),(2624,24471752329),(2625,30914203273),(2626,13766481744518),(2628,4582417027366936095),(2629,24471752335),(2630,32125833383),(2632,8946743043718672),(2633,13426107662912),(2634,17074301029544),(2635,8460566881474732),(2636,150281),(2637,5280754788997532676),(2638,15691170269833),(2639,31317904009),(2640,31320527015),(2641,7893139516053535),(2642,6062170395924510),(2643,8947284611710488),(2644,23130344580),(2645,5922471102452356),(2646,7894516075888680),(2647,2347211329382389678127),(2648,54075013),(2649,8947292807904273),(2650,6019629290723229201),(2651,8947295231459871),(2652,3717731950794407967),(2653,3464122447018606104),(2654,2069644977964768854033),(2655,2069717323639313965632),(2656,6415392532355103),(2658,17480554708020),(2659,1173497929046902995982),(2661,8495405637407428),(2663,3826243522003241536),(2665,4265085752349192),(2669,15693991201412),(2670,6874166049669151),(2671,8739145008595487),(2672,31719971365),(2673,33471426201),(2674,63281859),(2675,14320680120977),(2676,13484006623442482),(2677,15969947562632),(2678,16588422853265),(2680,1126065607756308750810641),(2682,2292090394829942325),(2683,8034223312409220),(2684,15412507207696),(2685,15401900588049),(2686,30102553140),(2687,15421654739009),(2689,15413733277780),(2690,16040145816196),(2691,1996074744839839223940),(2692,17062723124),(2693,7083486392946823),(2694,25549692993),(2695,16929735394966),(2698,6977933679333511),(2699,15421668108353),(2701,3527911671184075302977),(2702,4331351331427159687),(2703,8952252160583745),(2704,8459670947670081),(2705,4476031397495134376),(2715,28639315078),(2716,11842328232497),(2717,37822085),(2718,6020790444394569230),(2720,267108216900325474498958518686278),(2721,7047336037483065),(2723,534588087192023793954863),(2724,11971013938031157),(2726,1173497366922792039967),(2727,4186954599251911303),(2729,27835834895),(2732,26267917514271),(2733,600867923831183460300335),(2734,4330220952379228191),(2736,9908637416473),(2738,4263986240721461),(2739,3915962913735135876),(2741,4265429349722649),(2742,16933634019990),(2744,31998155911),(2746,17484837060127),(2747,32927468164),(2748,31048419972),(2749,13485040904188438),(2752,7332597986562183),(2753,31854774916),(2754,24202298039885),(2755,1173497366921583295535),(2756,7895894752280665),(2761,14870032248499),(2764,5921439236297348),(2769,7048435559879220),(2770,13483945434059320),(2773,25924320424510),(2775,14936870577318),(2778,28398221587006)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35829,get4 s35829 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35829 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5d58f065ed5d2b395971d745d76613896b1709ce565f85a2f39597614fec6f24fe527716f8e7649d863e68b82726a380a1700eb5696c527709c9a2e16f8e7639481fe01c9a8e028927677c5a8f260902968bce7609c807296990110b8c4fe95d82e15a2cfb63ce40a30289ce5437cb9e97545bf16f968a0829c0209c90de18f99fea279c25437c27228d87ee01c9a2e1b99d16437a89e3ac8ce26a35d171fb8e566aa9a822e79c7207f8f8ea9c9a9a67f86c2730cd6a3e050df28d9aaa2e790dd709c07267c5a2f68da89e68b5c0316f968a0828a3639d827268d81fe6a68e5267f9ab25a8c63e74550df68d8ce26ac4f4f01c9a8116fcf4e16f968a09c86520828baa28d80724378d961c08ce237890ce9378e3a5a8a89e2969df62ac8c722599de9437c27201c8652700a89e5a69dfa73c9f0607f86be4379ef1700c27201c86520829f3e8fd96a274881fe1af90dea8f569b1b9870201c9df93d3d68a39d85be194820a2ea8a3609ca3f601c81fe3d3969a3389f2e7488d6a1af8f815a6ce767269e0277c8d6a26091323e086ca6cf4f4f39d865212e84da3d39bb63389b3d3d3e46a311846207eaaed272cd9697245bf39485bd236cc5a4e245bf08287ee3728bf609c8e561948baa16f868a3d387328f145bf5a2827201c820a1fb8dca2fd8e561948baa0878dbe5a696a227284ea2369c0271c85368c59c2616f86be8bf9cf616082ca8685c7331681fa389932a22b5c2714d9b061b0a331700c27273986be07f9c25236ce568f18e4a092a40232b8a120f086be8b488da89c9bda123a141272ce561949d1a1af81fe7c98d6a2728f815a8c6522ea8a367269df278381fe13a9e0235a90ee3e090d21b28bbe6cf8c5a9b389c55a6c2728c0569341088895a2c20a28d87ee5a49c0239d826271c969a5a8a5da5a28ff23385c73098820a70096921948baa39d8aa628da94e01c9c723658ce237897665d590ce962897e93789fa38e8c6231c88de5d65c731948baa39d97f25db97be13aa58a25f8a4244c97de5b586c23e08d6a5ca5c035a4820a28d826209c97ea5a58baa1948ce25d85693395820a3949691699c95288556931fb8dca2fd8ff21a6969209882725c797621afa3ad5a4cb9e2ea82625a64ff318f86521959681082dc720828a5a3fca4fa395a89e2a9a8a675a80727749ea6759a9ea7304ff30829c7293e8e76395a89e2a9807207f9dd27a59a663ac9ea628886523384b6f4338a76ada45633669692927420b71c856203d822609c807270081fe082a3f62db9c9a77c9e167808976a06913236584ba6cfa5b21b28ff12dbc2728fd80722db86be49d8976a0681e612e81421da8fba3f08efe9379042096aa3627ca5b149ddefe7b98d96326d2ea40ca5b12dbc27201c90f273992ea25da81a44c910e12e9b063f29275082c27201c81fe70080f62db86e608286be74a9d4225da81a07984ba050876a3e48fba3f09d923bf90423265d437b99d7e665ca2235a999574adc0203da6f607f8e527099d0b25da81a736d13214d5c276a09ef67b990df35a9cf5082c2722db86e6700807203d9ce607f8976a069d0a07984ba288814244c9b0649d8fba3f08efe410825a08289f208592463789c764378ba28c3513331688a92dbc07203d9c9a77c81fe25d9e020798a2235a81422db9d3e3d382169b2a2d52dbcdca72681fe7808d6a288897603d8a629bd8e5244c90d22ef89c61e388b221588522db8f71700c60e18a863e7004d671c09d41158dc7209c9dda07fab127af9cce18f8d6a1589cda7b4456374a81fe7af9cce35a86be18f86e67098e527b29cf63599a723ee8fc203c8efe4108562096814205681e62549ead75de85633a5d6b1b987027795d2b01c9e9971cdc7293e82625d4826271ca4fa5c3aa862a99d2a74dc0725e45d2b93ea58a2858a42395979a5ea9d1735a9cdb365a6064ba5c7309c9c7209897625bca30201c97b25c7a28e1af9cda745876a3ee8fc23bf9042158825a050815a93197c1745c4ba131a81a03e9695741c32ea365cf713a8ba23e05cdb3558d6a95e97d1732c0fa263a571731c2f6a855c972e884ea33a5c7309c979f098979d71bcc4a1478461719c9662ac5c3329689922ac5993085871e6645beb2429b631f285970568c7a1655acf050a4e16a1c0727925a4f1c49c1d682cb9e2ea9a59680c2665dd59f74409042374502b03ca57126ed06240a8aaa26e88f26d850ef19190ed66ae61600a570341b88ad585c7ca98e47af00a87ae2284c070238c0555bcc7eaa74b9b2488b99559cf9e2ef86b629d89c1557c98207c554f00d82bd505dace228541325fa5294fec6fa6fa538b25488a9458c0a274d515b022816d3a8c8f63a850f373ca98a748a89e5ca50ef2ea8dd5404c27209897b13fec79e2918c7e03488513e0cff23754f1f1e7a8053acceb27a78baa6a14eb32e88b9e6994d671be84d21da4d5f13484ce55c4c6f2538ab1319ca5a2ac4acb080a2daa9b49df26b8d9a08599a9) (ReplayFast.packedGroup 6 0x32ca50d1fcc0a22a8820e28f8c9693e897e962a52a27e8f0a2e78f1e19291623389e7635a8dd61fc90ce43490e227a90022ef8ef627089c687f8a721e38806027a56e079a5527994f1f2a89cbe7219cae365871a38789ae99991024428fe23c387ca0969ace72a4f0b78e9db27289e2a365871a387864a7004c970288c96099a3f67709e8279a8e1e365a666440904272c864a96c4c9728f80a20999cb27709e820f78b8a2e78f1e78b47af0288c965e3977636580722a3892a28b87ad325c0a2325a4fa0049e227948b9e76d80a228f83de729459708285be02885963c2a5a65e14f0b0288aa20838a3e3c28e7693e897e9629e8a7719e3294a89fa365871a3879e6e99989ae440910a3f88f0e1f2825a6b39e5d3c2ca3e08380a20999cb279ea3f67709e82192852a2608e1e07caaf6999459708285be028859621c89de14a8c965e397763c2a3a65dc4f0b2a38d960288a2e24787afaa6974d165c0a2404420b16f820a39580a2500859608a8f0a468919e5e0970a5d38a2e5c1977225d80faa0681e65b884ba05087120ef8f925cb8dbe1eb977e35a89ba5de891231e934a12c8f5e41a49bb2a287d223789ba3188f5a12c47af25d8a4604587ad5c1c0a224d97d62e780a2165822a5c189525de9a265b8570746791a21eb80ce07981f25b8816a12e9b625de4f0b0289402165822a083970625d80faa0681e612e81420999dc28c09c1209683be3c28f5612c8c6231ea5fe796570728f80a2500859608a9706192826678b8b9e6109e6a35a8dd643490e22ef8ef6271a1fe1e3880695b9a2d610c59608a984223c895268bde5a7049a271309b61610d3824e187ae03381e607c9c1205a84ba6fa9e595c1c26672c540339580a22778a2e325970a5dd892a92490523e190025c1977250097d7888977d500d70a5d3a49e5cb8dbe0808a465dd919e46896e242a94025de570702889de325977624a8a2e92490524008f865c2919e468aaca5df974e927972e5c1977a08088695c1d0aa5b84c970288c955b9c93624a9e215a6cf9e1ad55679bc939549dc90679750f32d087c13f0c2665dc487346e9e4916fcfc20288cb216f8aa693e807239590f225fa58a94a8a1621c99ea6989a2607d9a4521cccb23728bf62e888723c18dca1a68aa208391623389e3a02ba60a7fc51637219dce76c9dbe365a76143cde223ac9ca67948a360f79db521cd78e21c970916fc0a23c18dca1a68cb243c859608a85be72c97826959dc20aa8a3e2e886c64589e6a35a859e9c2984116fc22a3c18dca1a68cb228b82665a3970a16f8ba2458977e35a8a8a610a63e438878e418a56e4d289125de51638eb8bf625da60143cc0a23c18dca1a68cb22778a2e09991a2467968e5c297762e88a8e24a8aaa4169042054a5c23788d5635a972e364977e0808aca3898bf641ca3ae164a1c9404caa639d9a853f0c0a23c1820a3f08fbe39da4fa5e19a5a7a29e3228f8baa3389dc53f0c0a23c182665a3978e5e1970a96997765d38a8e36580a246791a228b83de1c68e1e2e28baa99990f65dc910223e90425dea5b25df8202291802a034a60d3efc0a279ea5a62774f073c1968e19197093c1c64a19699e9326e4fa404420b39580a20824c9709989df01c9e4516fd70a1b1974d165dd8a25d9131082ce525e1826679e40a316f8c9a49d820a1fb827201c80a218a863e1d997d607f81faa279a667469cfa2e787ca24285966f640a309c8c9a49d85be0828dca0288c963c18b9e277a89e3a349df01c8a363ef8a5aa298ab207f896627783de76185627bc49df28d8aa24589dee2779de93efdefe3389df13c1c27201c8f06a279e0e7cf92ea36581fe44096e6a904f075a69ef67c19df6296a9eaa299d81325c0a209c8c9a49d820a28d87ee3958f0671c8fbe2e7a3023f086be2e787ee07f81fa3259a663e08d6a7119f0e242aa8d3f0db3e07f86ca1389cc27804fbf09c9e0e6eb86e61af81fea909c4a3258d6a0ef876a5598fbd3c1c0727bd9df22e786e61af81fe70d9ee61349cc1028c27201c85be32680f208992760828a3602890f23f0a89e7468f067264fc328d9cea2e79705028c7ee3959d1a0289c9a71c86e66c1a77e3ee8fc23bf904296489f209681426f681e6056895273e57d77399c6a5caca5aa2957077238ce273c4c9b49d85be0828c9a18f875e1d48272098807274a97125c7972a25f91325c196aa4ba8e1e43f8f9e1ad83be5b6501325f9415326c272098901201c8c9a2e78a36a539d425f5897e94a913268b8ce25ca97de5b586be35a84e23e05a2f5d7970674596b235a86ca3e057d75d897ea0f7971d326d7f25c897b65f88d9625fa52a5d98c9a5f5501309882727099a2e1fb90127628e5609c82625c79d6aa515d8b3168e2622b932b016932975ac6be46c91b61b98b9e28d84e29df8f823ee8fc235a8efe3e190425f4a49e378973e27c825a0508202039886a07997c223caa8e5bc5d670bd8099404c27201c8e564045d4328d97be)) (q (ReplayFast.packedGroup 6 0x6b49ac65a99aca6b6896694a85be6b75acb248a7ce6b25ac793e9ad22969af62ac89666b65ac36b082665a95ac374c9d166b182163969aee6b0a7ee6b25d3309c822974ace5a1d15d173969aee087866260c81fe6b78e7e6b88a8a6b2aab2442826e41894fa39e92466b9a59e6b45d0b0878dae19caa1d736c8fea9e4d67359a511730ca1a9ee5c73287a5f1153cd021535c6b28da6b16bdc8fe6bd5c27246a035229ca8a229525703c9255700ca229d45b630df85416b3cd2a34588b16a3c66e3845a8711690721145a5b109a06168bc01e0815a272cf9091610e6fe2248e255f5e04e06ba1254b9ce3a27a92e549dcdfa284502b40a927678c502b24d9029358c0261e2816e2384bcf28b8d6118cc6325c2861e5cb4bc32f38bc1500c71274c4bc32f08b054e3cc5a11752d74b595be2509e31337cb9e33752d724e893657451633168e253f7cd6a76b4fbf298a499358ca8aaa44c972f7884d12cc4d6051872a31d84b12f9e4c62f949df3f7879510ec94a10e88aa318a66d254cc561188b5222b443b252a5fd082c20a25480a210e856203880f2277a89e72c824269586462ea87ee3729c723ef822a9538cb20aa8bf687249df358820a254856210e80a296980f245887ee03280e269992764b5a031254c0a2082843aa27895235885622779e7a2e7a89e1fb9c7207e822a6999c124e39e59277c0a2082843aa27895272c85623589e6a35a89de43b9a8e69549df082843aa2780a2433a4de3948c95254cd6225489de15887ee10e820a0289c7207e940208a9a665f5540323c893607981425004953254820a27785621fba8a6293843a0289c7207e822a69992765f5d7d62e79cb68889e6d5f5d2765f5a22279b9e564e39c0d5f5dcb672a938e6f3527724d9275254c20a07f80a25f588f2254984166dcd6a4d290c643b5843694a22267a495310e97d625488f202885622779a0a66da22279b9c0e6109e5566ddcb66f39caa610c4ca6d852d74dfa2224b557d7277843a73681f15a6e02a883832289e538f2429a25494cb9e4b750e35a690fd26ee6d62704563082843aa2780a2358925226e9cb27559e6a187856277049bb28b925210e90e225d820a29880f62778d62028a81a44c84ba079822a050938e2a294025f5a22235a89122708bbe4349dae74c9bee75387120ef89b95f5c9ae2a89c628bb8216366a4da09654037569cb63e49dc54e3dcae7548f9276f525308290e210e89de03da6f674251634de92d249488724e350e302889de78c8d6278a820a10ea89e78b9ca207ea222699902b2449e25277e5a610ec20a0288aa22778d6210e8a3640a9e467908a5a3958e762ac89ae7949e4a23c89663659e3e1f28c72aa0a68508ccd6a08c443b27780a210ea4fa01c9e2140ac9de01c4f5b13299b53d4c7de28449df0288a2e3588f522778f5a7529e42366861e9e04f5b2778f523588aa610e8a2e028891e2a3aaca2aa9d524148f8645849df3588aa610e80a22774f533588aa610e820a02889de3d4936e4da9e423d69e524099a4a07ea222241886a78f502735a86468e04f5b88889363949e493d4ca2e2a38aa610e891e0288d62277aaca3d49e7636590253d4ca2e2a38aa610e891e2aa90524008d62028820a277aaca4de937e3949e6e3d49a5207e9c0e42a886a7954f53ab29e6e2e78a2e2a3891e2aa905a41090ee3558e2630692de1329c0d277dca698b9cad10ec0a210e89dd3c2cc727ec90e910ec43a3c28dca0828d623d48e8e03d898e40a8a621a2824e282aa0e01688513d4cd620828a2e028821e491860e3d49e527299e42365a7813d4cd622a3820a03d8a6208792461838a2e02881fa5e88f523d68d969d19e5623e9027aa69dbd3d6de7679988fa8884f532a38a2e0289cbe72a8d9623eaa9a7214f1f2a3ab0d3c2c0a27289e3a3c29d46085a7ee76c4f0b0289e222a3820a3589e2a3c78f5a3c24f1f0289ca20828f1e3d4a222404c8f240a4f1f35aa38110ec0a227780a2082843a03d9e222a380f239481fe3c2443b28b820a028843a7298e523c78f5a7528d9a18781fe9e09e413c7c0a23949e4a0829ca6692887207f9e4121cca2e2a28d6a409443b08280a23948f1e3d68d62404820a2988a8e28b80a22a8887224a8aaa41490564168f862ef904243882163669402888843a4b492d62e281fa378860e5c1e6b6093540372b91639279dbd10ec9ae26f843a36e50e3718a22275450137289d4678c9e2a366861e35aa7253d6e6f6a299ca278c8a4e5b9a22278a4f1f3948a8e0288d623c280a221c8a2e2a3892a2aa9052400820a29880a23c7a22207e97a272a90aa6f34f1f0828a6202881fa5e89e5642a9c0d3c2ca2e7289a4678c9e2a5b98d6a2aa90c60544ef724aa6bd358c1fe0824c977a0a3f699a9dc1285ce1e2724a0f27f8a0d1fccba297047af1e389bd16fcd629ed459724890b631c88661f2900a9a78a7e3f8420b16f80a208285961eb87f25e3974e325a4fa962977228581f65c24c97) (ReplayFast.packedGroup 6 0x9b97fd6b5cb166b5630306a81291d6d07a30ba5262af87598bfc39e2fb61678bfa1660cf96998bfc2a60d496992ebc2eaa2d8bad8bbcd9638e5f777dd880a85249db1bf8c8236589d981ac03a81a62db18f8d9635a9e058b5cd6a1929e058accba297a628f48180724db621701fa90987fd8b663f854a63661f701c9e8587cc26a62661d7527807257061af09a923986ade362e99e854fed3fa86a98c21b8986986ac6de1bb986d869e3468d38cb68d26197065818a7d46173481920200a5ea308690753acceb22329f022e99ea14fec6e64fe6143103a171553cb2a55361277da81aa8105bef6fd98721c29bed76bcd3614f5ae331d8c826e45ac76b896a76b196a639f9dad6b1dac639b9ae976cce7e08a5ac776c8e76a279ac576cd4fa39f9db208a4f3f2fb8bea36b8f3d813e04e923a42232da425813e42a90c8cce90d59f736599f6aac59bf09796f1589c34a0cda15d588c59286a561f15f9d9915dd61e15d858e86b561f86f85828dd4d770e28d75323cc8e97f561b09096191b3c0360bb86ce91f561b012839a074ab310f0c4e617683c1583cc82053a67a38b55fb400a4de43a95e727a8e2d572cd9643146671998dae17f55ab0aa9f99562c61666454af0dfa8f91abd4ae56aa04e589871a1ab4f03152a9d297146af1ab95ca39f961a850962228b95aa3c095fa2a38e5a39e96265878e1e365a7791abd51aa7f446743f91024438f9e9608fca1ab846616b556b3208866a1ea899546d4ae2a98e6e5888f0201c95f9119c4661da54e7134974551cc0960c2515386ea0313c0e04e589956a5889152546a19658794e657284e25629472a7f8d969788a5a5798ab228d8b9e23c894e5838c723fa8cea1d48f02429558b813962655a9622365a19658794e6572865609f961a97895e696490ce93792ea56a556b39ba126539d4e639c9621539e196587a04e589a1a639f961a4548a2e56a951a55a86c652b8e1e0f799be2e88b9e56295e69bd94e586ec21a036a4cd2dbca2e3658b9e4318b6e37461a751c94ae0998e7e586619b0aea5c5865cc4238991525468c429bf841234d88a9454cc5a45488ae22a9162455c9724ca51538139626587a1425888c5a455915256a88ae22a916252b8e1e4ca896e355883e20d894a586960e28b826631ca85e51c860e763614339c8e6e849e9fe572604f39695ca395a9fd285c71628560373918ca980acb721555feb2b88bed379c21e2988de57eecc4a22c4d1b3468f717ece8ea0af5f37a5e95cd7b1e7fea138436102a0516b7c03a7b180b96afc1223a681663b98f4560acb1a0af525f07c80ea03480293fec9760808ffaa9b48cb232969e4979a5e09898296adc97e3269aa301688a1497d25e39f9aad6a2d01e71c4c9b5048c99497c8ca5a7826660a48cb60a9a8a2329aae09c9a5e4978e5a6af5a7736782161b199df3879263152a535497dade4979fba39e9ab631d99dd497dade07f9aa2440910a96090624d29f3668782163679a06497860e16d854a68f525f07f9aa22a281fa498925e39e9ab696790a269d5f3708786624918e7a69d89366ad5adf1ca99dd6a5e4de4008c726b782564b948cb2969a8a3958e7639f9abe2ac9ab669788f22599a9660a8c721c088c96a2d4f26a29f366975a8b39f9aae09b9829232dfb26a288ca40391067eece363879a3d232c8662328ea20529a7693e94f17ece5e269d87ca68f8e1e38d910640388ce05294f2a2782625a75f3709a98297c9c8fea635f133468bf57c3e6727c1c27609894897aae9fa627955a09b9cb15bde4b6596a9765e04f0b23f8f0913dc4f603d81fe166a4ce7c1859a086918a80c44f707e8bf27c181fe03d8516a068a625bd9eaa43c84f62165eab7c180f6298926631f9ea95bdd6f62cf8b324995d872a39ebd5bdc0f629881fe145a81a3bb96f61f59d8621656f703d8516a068a6207f8eee7c187b22fa96f57c1c5169d55edb0a5829a19d83a57b1e9320115ebf28ba5bd7aec95eac05eab41b8fa62cf88597a9d072116a54d720cd963669c81431ca2e2e7a59e4318dd1782d0624d25e030938076012802977fc04e0b55deb0b799fd734eb4696b8baa7345de7085870a0965ddf019803206180b9775cb160a287963f58f2d774e7c601590723e9845a696cad20f844131049a5976bddae08a5dcf97b8bf576cc26a60c5daf09898316b0dae26ba9ac260c5d9b766a1ba8e585868e15d9b766a1f215ca3b9766c56e15ea1d5763c24e07ea6b5762c26e5485d872bb8aea80c821a2da5adf400a4de6b75d6b0b784b5753c06e11e82e9750e196872833285644137509d4e10484168385d4f750a0be10aa199750c42e10c841a82c5a5b7509a5a81584368665a5b1089a59750e1a681d841e87a47eb3ea87e9055c74a0559c7d745c6fe9ba5aef1d282096b9e7221a34e4b36f8e496b7c8ce23289ea9a05adb19892456b4c5ce6b45ad720287956b4c36a0c05acb06092d678b893e79e5ac76b98e566bb8d966b5a4fa))) (q (q (ReplayFast.packedGroup 6 0x28d8b9e1f29b2d25ecaa601c936e097897a31991a170ad37e07f9c29325c7861e28a522618c9570ac27a46851af2869c2944bc78644b4f033c08e7248191ae3c08e724688e6e09993854fdca924fd5623a709ec5559dd9a559962215d5567766858a15d51af39c91ae39b8f02450920609b938546bce6e3c0914e37187864e1a8824df8a8a559936646ba9da4db9396219928e7c155674e189061e1a8824df8a8aa1f9052559a62e4db556755992066a59f0739393a53c0ce6e3c053ef07f93fd4ddc26a4594f037c193ee46d9376a718e4e4c786e650c8f024bc53774dd9f0745382727c18e6a48c5f071e1a88248889124d290529379e663939241799c6ea7874bdb2638bd94fbc2624fb5e1f3878c7238d53f71e1a8824ff53ef09f937739b9229486c27e874514f78793764869e664fb826a45380a239b93f5799de1e4dd82724865dff0e59dfd787c30e48653af23ca9ce4eb5c1f7998c7a7074fb71b99e1d3d2cfb63d25db336b8dbe3a35d17163954d715c1c620380c1709e4ce298a5dd6e5c4428e95b8f39b9c556cbdc269585b2b7f49ae30689f6d539ce1e1fd50cf7168e6e7144f1f28690f53c0ce1e1af8f013c2cc7257e4ea31c38d9e954a5c52c3c7223c74963441900e3a846f72e789c91bcc6f639b89621bc983a4339b291bcc6f639d8e6e2c389623c290ce6ee94e65b48e7e3958a5aa27822a6f08ab26e386f2259a8766e554e70989db1433ce7e0824f0b76c8e6e6178e766168b0e3c28e566184f0b366862a96490ce9379d1660c46f72c387ee39b89625398e7e3958a5a08a8e762ac8f0a09a985e60e98629468a3618a86f62728e1e60f4f0b23c8aa6549948a540952a9d6952218aa5923c290ce2539a9654554e77c39db11bcc6f21c09b2d258c9623959db253998621d29ae1539ce565395ae3028826a54a54e739b9bc141fc7ca2428c72a0aa88d2fec31e8c549db1758a11258d07e2a99ac638a89622768e7693e8e6e5b49bba39f972a3198c7608a85362fea17625984d232aa365276c96239f8e6e08a952609a985d258ddb22a99ac639da2ee25896ce5139f062c349631d2853e3658aa66b18c6623c8b0e53987ee28d9b0a548863e13389da22d894e25881fe4b39ba1276cdca38a9ae232a9b928c789da19aa1758bbc6fe1d28dca93e8b0e0828a36591972a3198f8e85d88f225986523d689da6e45f0724f94e541fddb239b907e2c38aa66b186fe1d29f060828e766168c763658656ad2a2ed539c6fe53965533e5a53b084854a94e653735a8d9a1879c016a2dc6a44052e7937900231c891a4b94f0b54480725494b0f39fa55294d8b0e395a4fa08aa5e22a98e6e6a2826a612983e2a9a5e239b9a8a39b985e08a98622968ab223ca5ee36592ea1ba9102441a58242c984e31c8f0a8ac89ee3e3a6f660ea70260d4b0f2c38e7639b9bb92c3e5529788e762a99b8a01c8b0d954ddb2611874a39b9b7a028826a543653794d96ba39f822a957a5369549b6a39fa58a2959b7a0829845957c276543655394d8e6e6de8aa601c984594de53697896be2a98e6e5b4807259165379788e7e08a8aa693e8e6e09d9a8b544952601c948940ec86640e9a89356cc0e356a6ad946d85a6178b9e6114b0f39d98591facb0e1fa40c7287879223d87ca031651736b8a11944c21a09364a33e1a4a13e2e4b63e26303046a301943cae6370a51e17f650b09b94fd1ffe1ba1ff650709996cd2e3c5222e365030979855938e2520d1a231936d6267ea64b72ef9cc191cdb0691c96a9890c2de890649b173a91991cc26660d56af09996ad915c26e54963f7092823a284624315287068904b23256a5fd21fc87e2c85b831b7a55d677cd9e08586f21af99dd258db8a2589b815b5d6d6099986141fc2626174e933038cfe317428f2d68bb241f907a1248289048c28e04880663a463f340f8bb108fc07a08f81018f9c37e96663bb0e682421a663a7013a9ed76ac05230f5ad700c887a6b55d9f21e81b25775d8303c98d9756d9561d2826a082960971ec1fe1ed55935649c71636ca661a0824d2a0ca2e3658a8229c90f516ee58216e5743a1f8c824149002937a6824af559340790023a8556b96a90e937ec6fe3c7481363688127678dfa8e948136368dfa7568e6e76a80a22044dfb37e97426368e7e0999d9d4c9ca5e97d53232a388fa55a4dfb37e95926368e7e09b9d9d37edc7a6369d824c89326965a3ba76a8dfa01c63bb19f8a667635c7b4c893266369c7a8e1c67e2999d979659d8d71ee89e7678dfb099974209c826e56481fa37e8aa676a91ba7604dfb4c8932600a81fe965a89e7659d9e37e941623ca3862999daa8889c798e1d3224c9a596a279d9e6369d8e8e19daa19fa3a709c9d598e1d3224c9a59600a9c7a07f8dfa50588f2a279d9e8889d9537ec21a25d8a6231fa1baa0688aa2178a122da839e37e8f718d2c97698663432358ca9690da421c4871660b5a43602872a69048332848832093630f53199d6) (ReplayFast.packedGroup 6 0x4abc03a775529f1c29a75496c032a3d51d718499dd473c0d27ae4ffb44b8ff946bca8e46b51bf0d29d15469ca8e4fd519b027a06944ec22244e45b316c80a145ed25a0284c9332480a145ad41a02851671558ae20f645972a7859526eca2226e514f1949cf52e6ca222e6514723fa7cd3ffc8fe66c4ff32a48ffd3f7ca223f74d6335880a13c1cff23c1513b0379cc542dd57209b98b5402cceaa1593493f9c07262f4f0301fa8d138be1ca0cfa1592fecbfa38b999e0d683567ed4e2f2fe9fa688c835e8944bfb2fe8e2e0cb83327fc4e2f2fe9fce0cfa3152fec32a0ce83367f743430d08bfa750832a0cea1a10d0ce2e93883420d3a23938be15a855835a85a4bfb0c683262fe488722194765f889325ec4de30a48dc72b483d9206c0724f540aba6e9385028c81a0c3881a02a820a0289336206826a44e4c9f402910241f4c9732086fe38e497b25e9205206c0a247f40ab02a881a028934102ace6e02a4bf323e8a8e27889ea2aaa6c643a4beb4149349269da96429491b2a38866a1e95fa38b90522788aa9233ca5e216481b20680a244e826e47f481b028881a0c391fd206c0a2206919a09f9335206c0a22068dc64cd481b09c91fd158cba695844e309c939d02ad352028cf0202a80a248e414b365814905cc70e43d414b28b8e1eaad40a30c380a102ac0a20c380aa39e80a1040c27a48a40c70e482cd02ac0a239f80a23c0914e0078aea2b6802648a923228b80c62fa91d62e880aa4608102ac2827a485911e44b929e483810e31682ce02b91ee56a91dd040c65a2e88a2e41690423788d96396924102ac91228b801e1e2802607f92224d2905a417904297390b21fca892371911e8ac80aa31c920e2069241031c1020319181040d14e48a92322448a2e0288f0200981fe4888dc64d2911e05c905a410a5ce040920e5bb89a62e7a562065a14d040c1fe488801e009a6f6a248fde47b40c7453922a48c891228b80c64908e1e31ca88e441910a4039062ac28aaa09e921629c911e44b92be48340c739680a33c0891a02884e20318102052922a246856209d8f0202884e20318102052914e2948ab223c8e5648c918249084f21ba8c724b990a68ac8cea23391d5158cf0224680a213880c6040814a1589229052c26a05245634fa911d052c07205293ea9789149052d16644b93d5040c91a04088c5041c27e041410304084e224680a21fb8562052897b09f9181052d12e28b81fe03d93aea758b8a47b863e052905a4108dd63788d6a3669315052e4924d293cd040c91a0288f0209f8272231897a46040c7028891a04080c623141070a09115031e9da0314103028891a04080a22468e76a768105040c14a93e8786007878a0098a523258986040497b298a8a62fc48cf2e292c1206ca624f144e33c0891a25e8f0224680a293ea1ae45c40a302881fe24688ce031814b87491b5031c27e09c9181028c8ce03180a22468c9e05293be50894064f6aaca4be414b23380c6028a816265891a3278f025bb914e0528c7a20687862e7a4664ac87924ad414b3c0a81626596ee0528b9ea0ca46d052e8164ee93b24ea934a414900245392ae42a920d028c91a233aa2e24688ce327881a233891a32780a22a2891a03188ce32780a209c92322e7929e3068c5a4b784e247740a32338f0203196ee246a83648a80a29fe914e009916605c89a6052a14d327cf0225ec97a50a48cf2a980c62468f02233923250e80724f6826246fa89e09a9169233ce562468f024538c9e4f0944248e87ca2429e6631c910640388ce42d826205293e2471a89e45c4c9f2bd80c62ba8e563278f025bb891a4538fe648392422428b9e4ba8c729f39102441a46e485a5ce40390b225f9b2e4474fe72468af60318aea3958c9e3c096ee3f9820a0988b9e453802605c9146473a9e244551472e7890a1f28a9a29681fe09a917a54692ea36589ae6a24fe72a980724ea8262469a89e09a9145266d1c60989239031ce762468f0203193c2206d3ba483826e0289145031c0c6206891a3c0899a25e827e09c91823f9aaca47b4fe707f80a2488499b03188c6246481b031891a206a9ca0a09149231c2720a0911d206e6f2053c27248540c703193d69bc814d205c9827ee414f24681074e99165031cf0250a914e246886e23d9c2a459899a031810620292f21e1802605da149041d14e3c0942a21b899a23d80c64598786007802620581064ae81760539f75205c8f621987ca2318a36402a5ce20587924fb40c745988f62198a361f280c62068fe640088c723192f305392b9031d16602991b607f93fe2a480c635a92f170ad42a02892294e9c26a48a497b09c9239040c102214491b4e991423c0939e481826e4e18e5625e89194e9cf024e7820a481491b45393962468f024e793a63878c72a23910a4189ec64e1934a70a5ec74e5914e3c0939e4e98c72387a88e440a5ce441900e42c9b2e4d9910a3c3891a7b189ee481871a05282597b1d0ea978936d6cbc91a)) (q (ReplayFast.packedGroup 6 0x20c44671c184651ffc912269428f0cf828d1b5c7861ff40130898011091c2461b55deb127a4b1775c09e8595d9f18f86565934f532818db699f496332089623254dc33708f5129fc78a29f5d9b943a90575ec2220bd8601756c0a225a8415182cdae292860a17f5d173208962a264dfb3208bf237e460b182866e0f059e77179bca0b799e5738d8ba18e96753e6ca623e65c6f51c8605710c1422395c2f2eea7da0305bf308680ca0935b8f86e802951cca123ea94716bdcb328f953b31f288f6887504b24293b116ae37689185aa8e849e3152904a9c18f7627989e29285a4377a9c75651cba633a456324285614afcc7a4af587b23fa7d15e8ca6203d97a13d6cba23d6587724a891e7b04b0f3678b0d5c9c6ae09b98f557ec142736544b387871a61d53cf24f94490aec2ba92153cb36798194ecc15a5854817205906e71b4a7f23b80a107dc1f679095fa65141f76518a7e7b997ae5c9987a75e9dee4ec9ef229f9ee64f393ca39e9a767ba9ce27a58a2a965a4be07d9eed61ec21677b93b27bc9ce29fb8e727bb57af09b86ad5c9ca7e7b982665eb53b365195fa3969e4129fd9464ec8e7e7904a7b29f8a795a1c0f661e55fb4ec82727b953b339b9eee1d2820a09a86ad4c0d3024eca1e610da0714ecc42e10ca0dd4c0e0fa886842a90b4bfb0c99fa529eca7a9a747eb17785da1fa4a3b1c69e1d158ca3a02b85610d0c3422fe804e41c509f0c9a2452a6ca9a1094f6f01281e5186c61a18e86125a1461b684861a5a34a9b3c1863a18d969d109cf065c993b272e44230cc847a42795f9107c06a2d7a7e5106cee63db44171e288de02843f7105aaea621871666043f32a693010fbc41a0fd841e0fc83ed107c3f68b1841e82943f710884260fda095666d68267f82666004417aba98f9100c416100581b38783be1c590e26d9574728b8aa933cd0fa33c54036ce871a6144cf39bf89d52b0cc0e33c8ac1100d402100843285044038158402822560f013a54d3fcc8663fc54f712e81ca06697d553bc43a1df54d310e8f8d449c83a4ca4a832508ced17dcfaaa41443b1dd8439146cae680b443b1de8516142912610e94ca30885f639fa30e14694ee2a08706152a38a8de858a8e74a832a094d153bd4ce09b9a19146d80a60187061468e7223245f70158fa62b38c2241b85f65bb830a08885fe283a462503a729532c0569478ad63e95127532980209b8e7e67f443b142843a39699a52a0c26e68d443b145850a53d8e7210e451b187999910ec77a14288ca145851a10e912244994ee52194d239fa46253a8a2e0f79152a38443b14288ca365851614684ba39fa30e690980a60998226d58e1e2508a2e4418a825d190f642c960e6048a8e606843a6055a4309b9a366aa80726d59a824418c5a3d5845e0ee84b1670e3a287699c21638f3290354f73968e7e53d9ab209b982d670e3a287685728e259a769099c161fc1fa6994fa33e8902d61eca62983587723788e231881429968e3d433d72aa278a5a39b8e7639f8e5661ea4fa2ac92b225990ce0829876622987e6bd9891433caa66e390ce6fc9c2ea1d9c41557c52e55756f729da85d500c41666953fb5bd9d164fe827a09799194fed6f609d9d154acd3fa4ac94021c1871e639540350098c5750d0d65035d175bd9d0609f826252c5d0757382665275cf701d88d60758175731c8d62674f2b02c8f2aa365c3b4fd8eb970acb1a0d4a47d6fbcc0a12483cd6f1cacea4b4d7b35e8d5142bc03242b5b5f2928a116cbc27a592587b70e9c066bb9879174c5d22845abf2cf838a2fb54c36d78ab1377d4c23778a1a28997e527dc9f66af98956b6e51e15d5abf1c287126f15a8b7429319677d9de7ea5a770879ad9357cd5e54b84f26f74baf01b8b5e11e8bad677e2620d4a15d1a5c5a21a559b30cc95f9667c8d6342a0355bbc36ea41561f546847e0cba52d0b5c3920b555fb2d79d4d43cc05243c55ab2c683262d78bb1510c39e51055670028129546c47e74154433838bf550ec24298252af20292ad506ccfe329cc0e329540708b9259406c06606680b9251c27260d47971e5901a25153f73b3812d322d68a32253ef22f93eb67893e33cd8ee605953db201887a5378bde57743ef0fba0e1106c41a4f6a08a102a0b14f6c436103a285106e0be8a484068cd4417106841610983f2863441b106a0760faa0a5106c3f6106a0514f1d0be30889d53c9cb5a00d83522038f2691f53c34bc9e51369cda693553bf34d89a94ecc64e68153af2b38ad232853ab24e89427a753a729880fe7f653534d4893224a95e94d4d5de2509e994c5c80676752f37569f0915dd2f215d9d994beca0618052f358795653becca21cb8ef94b9c0360aca93202f52df2d886cd4aecc0a12492b9369cdae36987414aee8da95683cd4aac03206c80b93c0c37a3c051e74798e764aa8e5647952ab479917a16cc02605b85b1479d2ba4b792aa09c91e54b7c30e47952c320287994adc49e6af52b34fe9bed) (ReplayFast.packedGroup 6 0x2e883dd77bd1d656d40831c09ded01ec07a020a4e55bdca3e365a2d635a96f5188c6221da558b562992517eca3617e612759e80725ef5c7f5588072524463318c9c7d82dda5e082980d812ca5a6d65fe3648864a62745632e99fe21584a3b28e9789745ce1e7455f4b7d2a1968495f4b07081a206d9f497f5e30e7a35c1f2b4a821702dc0a7075fcf7f381b60709f5d7dcdfd67d7818a7dc5fd706a81968125fcf82d81aa7f55f577f381b60709f55875e1d657550e338790e1951dfc6a359d6194be4a257664e357586ae35a9559936c71a1c59871928e4a2527603f645871a76f5fc77f1a03d82bd74e1c696597f3dfce06aa0ad3aac93e2e780a63aaa5911fdce1e1c387f51bdca361bd603f80f98c5935c6e21da64b30989901579c702579646f098a46d5c5c2765c45457515949209d964d515c26209a9455175c5d65c59671175c26209a9479174c5d61745717098827652d4f531ba97151eac7aa3d464a31c6959d91bc27652f6423087a8a1904c1a606f9f49810c1b2810630f64980727945f0b7c2965984de95e7065ef37bc94455fecec285254db53697fa5385fbf94b82e92f9cb323a48b662f99419177e1367ef45db17685dd691c27e69162b787ba106127a17d6d7db5e7d652c300e92c1847c36e0784903240892e796608f82381ba8c35f177ac9eca7bd88f67c560238088eb9823e0da06a9ffd7efe4227ff880a9044b37a218b356d7dfbe0ff9f896cac04e3e9423782382369ca80826d75ad3879a0de0ffa2c13d2e1da8ad83fe8344f3f845a1060ffa045379cb3e2dce9422dca8fa0258f3d30cc04e01f813e379810930acf4a6b44abb30a8aba30c5ae36ca9ae2065a11d919e2bea11a0d926ac7ee26a642b6788f36501cec25016417071a4258ddcb667ee507701e9075868c06a8685f6f7dba0460659f598c5c3368ec630f0719f593cfc0923cf62ef2cf8b09897dfbe801840e7d66247897a2be124a4297f9c93e4d45627589a4da89156277f98322589a1bd7f9df8a0c79fe5321cace3214177022817588ecb520178fa61449afd88ce23288ea3ae0c7a1e584de2ee905880e7fe6113844a1358bbc802201a001844e2ee844848a84562ef1288496889613784da256123a2b588ee23a88c6253894a2938799f8a0d8a1bd894e2520d2834e80062873c18a9a1909789894e3ae0d49fe588ec33a0c9a1bd7dbc18a06a9f6d677d9de88e83260cf9f8988ee1e680083228986233898a15e0d3a245878e426878843283661f70f983d943ed0fa22b61d31ef88ad695da5609b980d321e72a0c2413f013a95504dcb62321400704d800604f4833085883186be72aa2c61a300c80b9863c1ae83861773a7a1696b8c1c26b841cf073a42585ac47ea3161672d68b62898615b1fb87b9406c80a4066157060816d322cb62322a8d9066c19a13f614f00da5463c88ec285354d30e794d2150614f01aa14b071a8c9850c06606781650a3c80e0a360bf0e8a8fd829c18e8e4608f090a08d822c0369d7926181dc83a42f501b00e8b16406a7daa3345df1778a11577d5de4eac92e4ea52ab00c8d3e3b092aa04a606b777a7da2ec60570f990f980bcb46113a3a57f7c11a7f75b4f01081be21e9b4e04f5fdf0649d9d7f6c1b221e8b1d57bc3e6ac153e304699b201b93e14aac00a4aa55df577892a57b41130908111767c80221e8b162c755df58089365775ce37679ce174ddd365975fbb23588617edde4679a879278b5f1f41ea5697b7cb16a334b372cd9eae2489edd57fc92257f5ec77c78c767b15f1f7c78c7a7145da7785a7e27695d3774d97a5056d452056946d7e9defe01c9f413d3cf4e2325f7701c95fd7c3e1f67925f0b5dd80725e25ef351f807251a5eef7bb80729c45eef57f825e5ec5dfb529827659855e71ba94993eddeee5798fb67a2503740d9e521b99df97bbd91e66286ea63f55e71c0871a77150371c0871a76d5007098997928ec20a59648c32198c7223f88c10fcce1e0fc90fe28e48c32a7903640190fe57988c17bac3e661084117b9e0c686f83fe8a85ec731c9c3d7b0e1ea15ca38d7aede321e49e4975ae1ee83983fe8b2558b64899126428a7a6474ad72b58bed3e5cd9e4328f96562587b31c9879702dd6a31d8c727025d6b7978c82705504f440a5824135cff73f9bde31c9bd573fcc763209cfd745c7167455c6b1329d693d4c95a3d4aad929ecd9631c9c6a1f28a7971acd962a78b9e32787ca71a47731dc87768c150330dc8d391fccd969ba90321fc5e9f57e99595a2c03602fa9324984c870ba968a3215e972ea9ec9790cc3e1185e1f917aa3a2845def1bf86ea61b507f2428b9e41f5deb39d8e56662516b290878645a956b38889d541fcc7233a90a6400a4de41f4c973258c8255a5c2b29089d675090be2ce83a9246c8fa24646cf0c886cd091c2420914a9b1d28a994b0cb164b05ad33309de9498c03670a4d7b3688d79492c08a6b44c8f2568c8d269c1da49248331c292611c1ca62)))) (q (q (q (ReplayFast.packedGroup 6 0x50b94327e98c5a38988ae4ca805a00aa1ba5c647f339f8e5a39e874a1fc962a58d960228b8c5a3c788aa1ab957223c8a8a8a147f31fc9596396963e552874659f95751fcce5a1fca75a56395325668a2e31da5c238e910a418a84256190cb3168f1e22a982e1ab47f339687f258c95565508c5a3c790ca38988ae1ab90fe355878e2888bbe27147f33968a2e5c99d2a53b87f271a5727099a5be07f972655e560358096354ead3aa5d2586b2968f1280c576f26f878e22b88a230688f2339574b7f99eca2499ef55cfd1ba7bd573b52091764544fe73f99cf159fcf9653b557f2509a0953bc17253b53e7893a3de0cf9fed499c4fa15d4f13035a511246dc7662c871e6f647235bc97e25cf85bb18b82de43287221fc85ba44047071c88c7659f467b1c18bf5197e1ba64d417339c957e19781721668f1e0808e7e19d867a145a75639e874a3968b0e3c48e2224692653c4ce262c382029d5a4ee114891b0e381e224681f12c3ddf29759c824b1491b23c891a0998f122c38ea2633986a88d98dd2c3d1fe61b98c263ba5662c398f13c4ca3266398e26249906655973a9c599a2924491b23c81423c4802a959808602389960f28d925d293e624697ba5fb9f265f2491b4f98a2e5ed975a387a8122468a8e3e496615d6d7567c997595d2d7f659e974a3e4976d55fc17255f8e22308926555fc1721458e2631482ce9e652c77e999813c4d2c64604887221948251a945e88d947d351cd46284417339e81711fdca8e2a281f505cce7239687f63c4859a197867a3c78e7e55f8172663990259d8ea26374173634a77205c998259b9c833a89a0d05ce966387827a5988a8e05c58d352694be5118ea2525557f9c4957e09b9df26349a0d55fd81255fa75a9dc8a2e0999482221a38a51a4f1f31688ae2748e253c4ce7e3c78e5a1fd860e3c498fa660997e65e966e6088ba228f8a166214f131838e5a3c48f1e72087f6918860e1d2a71273a9d3b46e994d73ac9422e8827a598967a2a38d967af5c8352c94be52194ba52d94a63658ba224a9d853c7ce7e1fd8f1e3c4826e97e4f1f39f8e5a1fd8f12604a7729c48f1e9185813555962d580d1ba5804f1f28ba766a5b82660f78ba251e4f13316877a90347f739e877a3968e7e198867619f860e1d2a6023c48f1e1fd955362c9d1e01c9ce51fdd8121fd989609b95511fddc8228b9cea74e98be1fd980174ec70a09b9d3973ad1ba73a5d3b55c956255e9b4b24aa3893c7c74a19f86761988e7e3c484fa1838f1e683854a07f9b4a7ce997e58b9aae13b870a1d1a2f96d2da0e9c698d2652a74665a5a0f6359da201c9d7d634e7f27e955577dd94b13c7c74a19f86761988e7e3c4860e07f8f1e204a5ca28b9556250a22209b98d1555d496566a1965334f1f1529a0e555826e663995266199723878d9e1c3892a2a38f1d683d726366a536769996e60781f62508ba2761572794d86ad555d63e7f694ba367870e6d24f1377c955607f8f1277d9726683887274e660319d8c5a903ce2630884618e2ca8ea0456538e2a1da160a40d05cca2e59e9662594a71e24b817197ec25e9755df378498fa01c9df116bc54a16b62372a3814977dd1ba77d612325d925d604d81255d5557555826e6265da766597ad3c4cf1256d572794d972560bc8f24d248333878d9e20c43b70c583b5604c26e62e42db0c582de0b6872276942db88d82daa46a9168a2a34e127a121572d812572982d97dc8e223987de1cb65f303a81e207c895ea5856f766098b265e98865bd997d97ad97a63587f2621612784997f55bdcc765bd65df2268461975d7e659b80725ec43d30c18ae60f44f4f3d39821972d8de09b9595970d5321ca949596fd67a09b94815edd1ba5ed5cd352580725614bab7349a067498ba673543b72ea83b596bd89a6199b5662f64a3959a35f93197a13e8cfa27305a0b31da4fd59fd67e43250e74399a0a78c5d7796789362e99d758a1caaa888a2864145c6b54d953271a95498a1e4de7f65e4332da35d5cdd55655e95726d5952d5b7c9362e79ebd320d0be790491b5b797365cc8c822465fdb58f95b697195953c2c8fe3c255e7579a4a1702ccb270256f719296f50a3ccc20a34de70dc8de57c5c3168a153e32019fd9373c18e4f846332878dcd055c15618c4b372cd9f157f9c1827f9630300ca301406c35e4065d67021817d199c222759413f0db813d182c66618249e31af89e14f6c1b24f6441f0cf841d0d0c3160d050af0cf90ad969c44e5c05b831af9b812ebc3322eb52df0c892dd71ac62e1fd4a831358a81236c91224a97ce23697bd1fcc7221fc567f59f9c69188c91e56f44db1368621966c262652656b09ca56995ec91678f657709f826664964db1baa4d966bc20a4fe465b19699ad95cc26263e656b09f9655541d50660f6563286a8e5957c26e44f500b2448c7a402655b24e892e788655309795bd951c27652864e709d97a58c3c26a59862d77939dca0fc9e71359cd669516197) (ReplayFast.packedGroup 6 0x2e28d5672399f6629486b396a7bd1d1ce5a10e851605ca1cd1c8caa613d465f47a91ee00a45e72a9843a14581724628e72396877e9d586da13d85e61d1877219787f6497a5f231f895e00a820699883ca0348d9207881421c8826665899867c999511c8c64a1c847f79d59dd203981f29f189960b088691c8c17210e85161df86da9d5925e97c8c7e23c820699883ca1c885f22e28b8e774465f10e851605c874a4628e721df8aa613d85e61dc86da9d587f2197976a5ee96fa3878a8e6d5932244297ca418a8429678dde5e991cea9b465f1d28aa605c843a1458e7213d8e5a1df85e61d187721fc86da3658a2e1fd865e5959b4a598465f1d2817210e851639c84f61dc87f29d5918a21d9dd219780e6080a49521dcd9605c843a145877e1b6a756497a5f2257802a08180d22b29dd207885f20508b8e5d68b8a0f747f726d8d6a88882062db892a97c97911fcd7b65fb465f5e682525d745e72a984f610e851605c877e9d58e5a39c918a1d185e628c8266663998a62487726558a8e24aa8429a4905265d9002080aa6e1fc9dd2197a81d1fcc0d247381e257e99651dce75618b8c5a3c788ae420a7c9179e75659e97f65fc96fe28b88da88897de0808f1e5efa842414900242a97ce21a9dd113dc43a145a75605c8e7246281fe80c84f6965888607885e607c44cb1329945197c14262492426629942959893696799664149002585420f71397e67ce9efa7c6820e995462f44ba12116ec78695b80a105fc1e207c88d205f450b24d8cdd12cd3aa57795ea57f962910ece7212c862e10e8e7e65f443b18b84b239e843a135ce7e65e443b39f84b2142862e16e817239e966e1978e5a66098860fd98fa36584d631d93ce9ba8e1e64d9102410865a53b843a660966e28f98b25bd864a65aa31ea1787722918caa15f87d2ac9a2f1196ca3e196465f16e966e1979d2a53b465f28f8e7a396a5ea66045bb39f85ba39681fe66098860fd88864f3994a64d89329bd8f5a60845bb05c85ba53b8e5a39f99821b6922648a98864f3865e80c45bb39f98d6396998216e98851c8cd9628b9ebe29d89c918bc50a12c8e7a1fc862e62399861c890529379b566404723250827a4d2967607f997118bcaa639e874a365862e74e988a63f8c5a3c79b6622a996e44288f2782462f1c887f653b86da6cb862e09e88763c796691fddb2e2508f5a09e871659547232508d9628b81fe22187f622994ee1b6957e1c848a72508a2e2aa905e42c8d962e89ebe9b9864661948773658a2e59296622a3957d1fcc50a12c8e7a993894239685b2a598e5a48f817207f9976221934a65590562ef9c7245499411c8e81261b462f31d8d9628b89422a2934a55f905e1b690b28ac94ed142c4b2142862e12c8e7a52e94b65238a2e5269b564429062a1090ca529462f39684b252f450b39f94b112cce7239e84b2142826e1c8862e39f9f391c8ce7e713462f39684b2142862e09b872239fa7111c8cc76135872a0518aa239f81fe7849f2a2219b563879efa43f910644289322a490da2ef90b23c38ce6096887627989bd18bc26e39f9f41142c4b23968e7a552963e58d95b66d5910a418850a39f962d142ce7a58d826651f81fe1ab8886286a84258144b312c8e5a39e85b218b87221fc88a639fa76d12cce5a39e85b218b87221fc88a612c8e7e66f44b33968e7a16c862e1c887f22298d961caa6ea39f91063d584b20ee9eee316845a1178e261428c21229c07239e874a39f81feaba88865cf88a670d48873168886254ce262bc83e1229ce7e365807205c93ce9ba91063d584b20ee88867a693d2454488707e8c5a22b845a1178e262d2a9b51fcc62e01c8e7a39685b21fc8e5a39f97191fcc17239f81fa07f9efe50b87f11c8c62e39e88861c88e7e58a488739f95411c8ce5a18b88861c88d961ca8e7e9ba981251d90fe3168f1e22b8a3e2ef8e261ab878e35589c5221c17239e85b239f81fa07f981245787f331688ae389802a86e95091c8ce5a39f963118bc26e3968e7a1c88d9618b82662a99452221947a1caa6ea3168f1e43f910a1ab8bbe41888a518bc7223658a2e2a9862e05c8e7a39685b21d281fe1ab8a8a1fc960256c8c5aaa688f222a47f32a28d9628b87f254daa9a23c892a44c953d1fcca8a3658a2e2a9872a31da6ea93f90fe440910623c89362ef904242c87f225491324d449539bda1ba448a0311fcc92a2a28a2e1328ba25db8dd235a95611c8ce5a05c8e7a58e85b2099a96e07e81fe1ab8a8a5ce95f296790562ef9c721c8960a10e8c5a254a1d11c8ce7a58e95f224d99b655e462f39f872218b87f23969da27d082161c99e12971910a3c3825a0519c4d18bce7e396817218b872254c9a0e3168f1e38988ae7649d3e355878e288aab249f89c51c8c26e1fc462f1fc817239e874a18b826e5cf941e5088c5a38988ae4ca805a6e3a76d18bc7f209b817239695321c98e7a16c87461df94ee142825e1c88ba218ba3c62fd9f9e4545533)) (q (ReplayFast.packedGroup 6 0x3e34a17251822a1df86be07f886a0f78bce40b8fca88888f218f827207c84ba9359831279ce4e617494707f886a39689461df85ae35a8e726f0494739e85ae2518e5a6ef92920f781fe21a8a8a07e9cc22ef90564d2a59e2449b7e9289b99251c30e47748db16b96d60f748879e383dd1dfc5ae6c3877e1fdce5a08a477f25183dd16bc7f60f7877e099983e279985e221822a39e985a16b984a2a3892a23645af0f7877e099983e279985e16b886a60d864a221822a39e91da28c8ffa9468a1660c47f70f7877e09e8266522477f1fd877e5b489e72218e7208a477f1fd888608a83de1df826e51389e65af96b216b886a4618ffa5ae8aa639ea47209496cd279c7f65ac83de1fd877e221822a39e96ce24a8a8e1c689c639c96d1271ca2e4b248870f7827e09c877d1fdc5ae07f88691dfc5ae21a81fe59145af16b822a22187f61df83de286985e4ba910241086f260d48871df983d1fdc77e60f85ae08a83de09f877e59185ae08a83de0a0877e29991de476983652287f660e867276547f716b822a1af8e1e1dfa486184854a11998311dfc5ae08a82720f746f3365a5b516bc6f21fd9afa1fd877e1bc83de16b826e54345af1fd86f216b88865ae45af1fd85ae1bc89e66de89c692f49e71fd877e1bc83de26f9b35271c6f21fd8e7a6dd83de03c8f8e21c8e726de47f71df85ae0f787f69bd9a763e389c63a189e609b902654949e716b87f669d877e94283dd271c5ae1fd9a761df83de76287f616b8e729bd8f8e69d877e0f7a50a0f7887291547f739c877e0f782661fd877e0f796aa5ac89bfaac90fe2ef8bcd221c8861df47f726f877f0f78a1a2a2877e52287f661689422aa90562ef89c639c985d1fdc5ae1bc98463a1985e1df87f64158bbe271c3de2f398351fdd48a47691de0f7934a09e892e2459646612984e198821e2989e02931477f1df90fe4428bbe41883de4d28a1a2a28e7a616a842244984a271984d1dfce7a616983e6d5983116bc77e16b87f639e88111fdc3de2868a8a26b8a9636787f639e9b42971870e442a81222e98591fdc6f20f78a1a2a289e62aa9052937a5c66d0852e1fd49e71bc88f239e9b766d09b921f4985a241cd9e27947f70f79b3660f826649e96b116bc3de54183de2a28a1a1fd8d9e1c3a8121df85ae2458a9626ba5c6442948a22ecf0e085825a22e8ee916bc90654885ae54549e7085944916bc6f2543a5c6440a5821c394fa2798f9a3e394fe18582de16b49070f7826e39e98591dfc3de29d877e29d86f26c6983a6c483de2868a8a241a9822c38aaaaa6905227c8efe6a5825aaa99b1d2c3c0f649c926e0f788f224481e69aa9b1d29dca760f79af294d8e726d14a7736786f20f78a1a2a2a5c61c390fe442a8122ef8f0e23c894224a891229d8b0e0289282613826677996c2050a5960794b0f0f78a1a2a289b62719b6a612826677996be05081fa8d74a77971910a3c39512545950e93181427799489279d44e3a894fd271c7ae95b47f70f7877f540826e60e46f31df83de2a286f296790529378e726d19b566ba477f0f78a8a1bca59e41790b23728d965b7860e271877e12e90de31d87f5271c3de2a286f29678d96372905293786da9ba87f526fe78a0f749075ab83dd1bcce7a1bc48db05298311bcc6f239c9bb9221c2660f746f30f78aa61d291ba6e2985a94187ee26d83de6c2a22224e8906548987e6e443df1bc88da615a94608a8e726ec9b062369856a51822a221951e01c9b866cf96ca28f928639e8e5a6eb9bb60f782522e89b723e3852218b48db6159b06221951e4a1928a07f886a2369bb201c820a6e1a5966cf955e6659bae6c99a763969b720949bb5236c88654792864a288da965a4bd236db266c19b3e39c84fa08a87326e0488722188da08a4887221a5025b248876158e726ec9b066cf89be6c981fe396886a6ed871a99a8d96440904296c86463e3a6f66dc88866b149bf6cf8f920519ac5236c26a61548d387085928f448a70c7a261221d3ce39e9bad21dc71a438a66921ac86a1bc9b9d21ad85221a9ba639c9d3121ad7ae0829b3a09996c66c08e5a6ea940299a91029608e7a9279ba26c8825269d9b6d1adc4ba1ad86b91fdd6a66b0477302585d91d1ccc232ea21a89f832280e47231c8a3568d88cba8d947231c88cce330a3691c8de428d646bb32f8cca335a4791adccc6336a475156ddd65a6855a7e545f3814a0920d3a0a1179c4c231d83be6d587165ba45170879d9a08344f712ca18510ecb3e948417339e8171083c21e584417339c8e7e179843a145817213d918a396877e9d586da1dc92c677c8e1e5548b0e1fd925e97c895e00aa66208180d29179dd236485f22238e320ec926a38990fe4408b8a0ee8d563e790421ad86ba15b8dd6083997d13dce7e13d45e71c887461798e729e147471c8843a14581721d18a2e1798aa621a8d961df86da46287729d587f697c925e31fa66208188f225783ca73f85f22239dd293f8b8e3898a8e) (ReplayFast.packedGroup 6 0x39f92ee09991e9116d12a47a826e39f92ed0b6d8b60ef84e272d845a5c8826a0b69571116c45a138c3be39f9d19136c3be3959d1911bc21a37a8e067a8824d116c26272d44172b3a82d0efc3be72d827262d43bf0ef972209998b50efc10242d43b3007829e00a430f39983ed040c10205c822a07e8676953877a17a410305c822a0c381021489ee9040c17208a81fa39c81020c4830e39e82ca2fd8baa4c043a73cc8e250c4c01e428430f007830e14884ba05c822a7e881faac1810207f8e7239e80aa3968776965a032283a6b686e867a2ea83122b99bc69479a66816869e0e94313ac18c1a0c484fa94786066d4855650588f2146aae20e983b26f79be66f598661ff8ced0ecc3be8b4a2ea12ba1190e9dc9e722989a6f29bea724431317fa05a0c1869e679a22d0c3c17208a9fa207eab069d2410339c8e7a02a92f639693064a692fe3658a2e47a8aee05c822a1ca84c231da6ea441910a42c9062437a8424b692e229880f64918976a0688aa282885e148a92902ac01e02a92ee0408a660b6867e76542db0408e4e29982da087a8a619c92461cf8dae17fa50e3cca51e39a8ad638442db00780aa07e92ee0408e4e62c8a661ce830e08aa5969ad970676099fe1839d2271d8d9e7268e1e72c9bda13182da664851e9609d1a440a53d0c3c0aa72c81023939c767269d221b093ca6f642df1b0a19a136410302a9d1e0409d1a39e820a62c410302a9d1e0c39cb20409cce554801e69d9c7603d8a6205c822a4bb862e14899fe1399bda0f5a4f22469d8e0b7876e88a430f6bb98b1040c10202a9d1e3969d2205c822a1fb80aa07f81fa699984273e85ea12e907d053c42a862410355480ab39d8e562968e6e39f8ab225988f2a2781fe040810605380aa31c8a7a73b9592744414f62d820a74941073f99d2d040e4fa628820a73540ab7379d0201c98a9028c01e80c40270ec9a260e9401f0288e7a2b6801e02881726bf8026a54822a2bd80aa16e918a317877a10040ab0418aa604080a9028c10602880aa07fa925041c0a2041922a0c39385041c0a205380aa45a8e7e8a340a30c4810609d826202a80a248aa33a447431304180aa07f91b645a8311041c74a02a81fe1e18105053c0aa053841650a8e7e4e781fe266441702a814e07f8459040c1fe04040ab10580aa2a984e211b814e02885264e7914201c825e4db91a22538c65149c41602a846e09a8aa605380a245c8072452894e0988c6644544171388416053801e009923a481922247f92424ba8a2244090421bc865d02ac4e211b886a138846e02a846e1fd44e311b841613885260538afe2b68d8e0078ada05c82d20098afe1de9ada0c3865d138c01e05c822a2b69afe17a446f0078af62b685ba11b817239e918a317859a221446f105814e11b917a3a3446f0078af62b69d5a0f88cf6343846e16c8229105ce56396814e028801e0098e521e285ba10584e248e920648c9222485827e46097a2483823219744e3053820a138478b3958e5a00780261fd80aa85c47871e1820a25e4787053845ba6f9239105c14e50a881a48a431305391aa4718072460414f0c4814e2bd8aea3938ca10c4c3121e284160768a7d0c4c45a0c4878a05385ba2bd8ada3178786a2087fa0f88452393873e279aa190c4c78a05385ba1e1a8821fe83124e593864db93364df892a4d2905293791e66d59f05116c8c61168af60f848db23687621d9a3b1279cada0b3868268b48c70078026a5488c5236e3361d7a3191fec14e1e285ba2bd8ada05c8c5e00787fa14888870b488851fec14e1e285ba2bd8ada05c8c5e0f688d90c4c14e1e28e6245e414f3a083120538e7a8ed93850c4c14e0c48e864e143130c4814e028878a4798c9225a878616e87faa7181fe3a187424c4936ea67891e90f871e48147fb0538e7a4684313053878a2f68e864d9414f1e28bda05393ba09c920d053c78a324814e50c8272490414f486874a1e291e61bf83121fe85ba05347fb1d2921a1e291e61bf831228a9d5a31891a6247827293f9182367a9c647d477f28aa83d0c4ca9e028878a4799d5a3188c9225a87862ba802646d922aa7181fe16e89e64c7877e0c487424ff93d60858e3e26b8792287910a89ba43e3ba82de1fe925680349e73879341251c80280541038a0911e0409181236c172231c22a0078ada16cdafe100452714985b121ad11e21a92051e2c0a22bd878a2ba802605b8d620f888ee3938ca23448cfa0fb48872bd83da11743ef0fb845a08a47f71fd911e21ac28248a47f723193751dfd31e3679431117c45e588822916bc5ae61b9bfe1c09bf516bc5ae1bea91116bd9061bf98e50f7c6e61b8989108ac77e0f7822a09b85ae54a82721fd422b0f7877e522828208a85ae39698611dfc77e236886a393888521ac77e2368e5a1df83de08a820aa52477f0f7894608a827216b986227983de251822a09c877e285983d1dfc1fe21a877e0f78bce2ef90d235a894608a827203d80f261190ee))) (q (q (ReplayFast.packedGroup 6 0x6a38604080e2232410304082aa00681fe0388e7e07e83da69d83126859a1a1838d6a2a29e063969a210f6ce5a39f83da07f8e7a038817208a85f26a79a9a69b8a866a999d224d8b9117cce7e03883da39e85f26aa9aba26f9a3917cce7e03883da17c9a7269e89be68a45f339f80e20f685f26ac825268d45f324da2210f6c2aa07f8e7a0388e7e607982660898062a28d6a69d8e5a57242ab39f83da03882aa60843db03881fe0aa8e7e6a6999668d42ab94d81fe03882aa3969aa50aac0e205c822a07f861e607929e07f80e294d9a31038ce72197877a17c80e20c5817208a82ca0f6a2920aa867a8eb834a800467b05c83160b28e7a19e8ba917cc3da17c865e39e831605c822a1a7877a19e8baa1b183b70ed9de22e99e1919ec0e269da852709897604e86791a7c31619fc1720b243db39e83162fd9a762e5865e05c8d7608a867e0f6962119fc65e1de817235d8e2219ed26604045f3197831605c822a1de82ca4c085f2101842a309a189038c24219781d203880f60778e7a0c581721dd867a80b867e1aa9bc639ca9061a746ab0078e7a19781de03d80e2074867a19fa02e1dd80ca39c869e0a699a91a7c17208a869e1c5842a1aa47170c5872a0cea0fe1c5a1611cac316870a1021c5c2563ab46ab0d3832681f469f1a7834e427469f857833a86f467f80b867e07f941517ce0de81c83fa30985f119fc31605c9bc639c8f72a41869e19fa072833831e821469f8eb88a6879467f05c822a101842a7e8a18919ec65e0778c6619781de22a8679122c48a2e98ba27b3467b05c822a19781de19e842e58881d203d8e7a2cd8e5a97d442f10ba1e119ec65e05c9191122de967ce442f122842e10da06d197c31605c82ca05c85ea08a464365a80727ca430f378830d185c6161919d5d18be68e117461b186861618d86425cb45ff1fb8bed162e4da6939925161d9c2234858a161a20516ed02a78b9e5a2429e7916dcf062a69a5d16cd2d66b295cd166ca66384458f0999d1d152cb7a50645279dc86c6146e76a9d9aac259344df864842a82a448b884842a83d445b20290ad008c37e2dc401b0fa801a00892010aecc4608a402300683ea13780224e692d20ae845a4de81fe122445b4cc845a4c3854a0a582a21468e4e4e8873a387883286c86b21638fa1146d30e0859332116854a0a782960a88e4e4e8873a367a84a16185923e285b5137c01a0fa92020ae801a0fa80224e69d0a122c266467445b1c68e4e4e840230fa801a48082ba082a55d006c01a09f82b9006c01a39a802248d801a394848a18f802247e917e48f8d964ba9102410a5b2116448b12282b9116c1fe487402309c82b9006c45a00682ba12280221af827209f923e48b917e146910e3f28526184863e13745271daa77e12ea75608a451b99aa5c6137d23674291f1008c6e61ba923d006c51a0ae83ea006802209f917d008c20a0988282444401b07f845a39382ba146801a09c922d006c01a47a83ea137401b2c08ade36382ba1af827200682a2008921e35a8526a24854a8e5452735a86be18f827247884d21b8914e3e0827e4748b9e45fa6f6482451b39382ba09c9235122c27247a445b0ae827247e42bb116848a0ae94264899aee09a915d0aece4e0ae448b0fa9382116ce560aec3ea14682ba116848a14992d115bcd2611745274cc920200692a61cf8526326a4fa082936a4d7939a7458a567199371149d2a6480829e0a5829a0a8802244f816e051a112842857a84a451b11582ba116848a12e851a14991fa1388e6e48d45270ae8e7609882ba39b851a122845a0ae845612e852631991c21389195149c51a0ae848a116845612e801a09a85262598c9a6bb94364d393de47093f207f83f2502452745b84e244d451b0ae83ea47a8e6e4bf84df08284dd138c6be18fa5d24ba448b122932e0fa93a24c182a24d5873a6e0448b0fa923e4e882624729d0a50f820a09a9175116c3ea11693a24d586e648f445b0fa845a4cc87164a9445b1bf86ea4a842bb0fa938250b848a4bb83ea4e0845a50b845612e851a14984e20ae8769138d2ee0fa938211584ba50b84e2149c6be4cf44e3146845a1da8fba93784e1146ce1e4cf44e399994266a291b20989225116c6121169319122c702489445b18f863a5099d0a46c44570a782969d5a74a08a4403115840208a43eb0fa877605c822a0a782969d243eb39e8e5a116817208a82960fa848a13884060fe851a15b85ea1dea05d146c17208a829e0a582a281644e34d193562be829e0a58aee0a88ca24a88c76864857a8a7448b0a7934639693562be8aee32892a21228c768b2448b4d193562be829a2bb8ca24a88c76902848a89a43eb05c822a0a782960a883ea81684e2116817208a86c60a586aa1de99c1138c45a05c822a1b1829e0a582a28a6a17e15c877a8a843eb116817208a86c60a782960a884020faa29a85f8582388a2cd0fac29e0a584e21aaa19e0faa1d9138c2960a8a2f5116c45a040918e) (ReplayFast.packedGroup 4 0x39b8e720ef9e7aaae8e7239b9e7a07f9e6e2a28a1a26b8e4e7a2801a0ef84da20487261319dc5136c01a135c67a92f44c72a88d9e971aa9a44288f222e80a2a009e5d0efc4c664784d6131991e3968e72662998600994b607f996e0ef8a8a3658d6a8e0a22226e864623c893a2458b8a609993a4e9995d131d8fe1198e5665e922e13194b607f996e2a28e4e6618a2e136863e1af8d6a278a706270a22270088121518bbe23c8d924348dd62e2867a0288fda3ab866a75e44c71198e560a09979119d98a11984c61bfcdae091a4bd131c4660b6998618f988a1bf8e2a1d298fe1cf86be138a3a2131866a609446762288120b6861236798fe87f9b661af8465229c832384488f0f998410c3c3e60c34887a4d82bd007c01e8e6486b00798691eac01e1ea4833007a57d206c01e5c147ff007a5651fec01e49747f70078bc1039c01e039478b0078ac91e1c01e223472b007aacd1c5c01e9ad46ab007a6611a7c01ea9b467b007a59519dc01e36c465f007a4a917cc01e92943db0078b0500ac01e00a431322490f90aac17208a877a9d241032ef9c71038e5da5e98ba65a7402700980e219d8522396a1cd009c0e219d852203c81720099eda0bd80a1038c01e)) (q (ReplayFast.packedGroup 3 0x574947a09894b5234c606231a4fa6ad88d27a19f467b59f022a799867868e1e09897ee31981fe2599f327c889ae2a49039234c20a0ef9ab693e967277a993a647994e36588d265ba33a657896262248d336586566ad994e93e993a4b382d9231ce7e181481305c822a0c485e9181c2da181817208a9e0e1b18e5a7cf8e727ce8d966069c49181d97a1819f3e2048e4e7ce48132319e79181de7a18190065f846077838606204997a79e91d60b646070b68e2a65e873e79e9e0e1af821e1c08e2a76c8e8e19c8606670a3a218d9aaa0db98d9231c26a6bb9629136d38e08a44c7) (ReplayFast.packedGroup 0 0x917)))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(1,18427031855117),(4,7929694120066585),(6,163),(7,4601179728392031876),(8,16524007006887),(9,50672273),(10,42536068),(30,16935246172807),(32,33325631),(40,42545798),(42,20573372468),(49,31332594341),(56,4474619270072160792),(57,22725337737),(64,55991114313),(65,8953900354289716),(68,13768769740937),(72,7009926146103710212),(77,1164166402032514649606),(79,11498338459785),(82,2292092597885236783),(83,2142890537688967173133),(85,17068247822393),(86,3716324017282490383),(92,98989),(93,27692703887),(95,13698836271238),(102,2805924439038158183945),(115,8317819975393809),(125,28507678796),(130,25807876639),(131,13081444699289),(138,88108),(140,4265085752349237),(141,4494254353164611721),(143,6520674013221508),(145,33065611913),(163,2003299476452429321),(170,25952605348),(174,63298092),(181,31321311876),(182,62971956),(183,2290119863430830633),(184,529403992498427538448390),(195,23666444845),(196,53827749),(208,8354663845940265),(233,121011),(236,44895364),(237,8742243823547433),(239,32252420126),(240,14869225361575),(244,24474636455),(246,16661580728482),(247,17471675596347),(250,98979),(251,61956266),(252,2291810296529188383),(253,34150072383),(256,31721608356),(260,31721605165),(261,32275024590),(262,156431),(263,1034912703361480397316),(264,2021311396764721167),(265,8738941006017076),(267,16245756829741),(270,8742249091666085),(277,90275),(278,1893942731504359945),(279,61953188),(281,8953343749685790),(283,17144089752199),(290,4476030499686760489),(300,8459669897027665),(305,17143402127424),(306,6633282055434427945),(309,17135754097297),(310,27559282732),(311,4293419473285962282),(312,2292090394829941296),(317,1135437745411238954868781),(322,6633563740605301321),(325,6697699686560393),(326,30104690740),(329,15413601663533),(338,16455818633895),(339,32946115240),(342,4186670233074835497),(344,1044225444189048951321),(347,16589491885220),(349,16792295131189),(353,8598068229340213),(354,17480533704251),(355,8741133560593945),(357,1173497929596658815510),(358,8777846451433625),(362,3429221895628681271),(363,34141666874),(364,4331350711326515776),(365,8738941006017064),(366,4331351124729700928),(367,2183901752283402777),(372,14870032249527),(373,16513113317441),(374,14870030675623),(375,8177094318133820),(377,4476188487342606),(380,16661983353506),(381,14865999408265),(382,5912987796190301192),(383,8460291869331529),(385,32271032416),(386,8775571448095894),(389,4474338745342257705),(390,6767928974275125),(392,1848138245111037591568),(395,32139991204),(396,5912705703410438726),(400,8741145920186445),(406,13237654829421081),(407,16661983369890),(409,6979104057921671),(413,17556679805090),(414,21783454345),(415,50679973),(421,8738943291961399),(423,55919750),(426,24604388996),(427,28491950096),(429,4295746327935244337),(430,2199422119911302156337),(435,1840990801943611913),(437,13839104033945),(444,6777890581710668341),(445,2292129434341506104),(447,65367705),(449,4476187950469646),(453,21783457412),(456,4295746327951761968),(458,7647677735588484),(465,1116621308439537219576361),(470,13689750181400079),(476,14868285312647),(479,47270107721),(481,17005568416418),(482,16933632437922),(485,529828845200978394488836),(490,1140215542303947740759190),(491,23391087145045),(506,7614007475531431),(508,2291727616120811716632),(509,8531210907521698),(510,14320675144849),(511,14246713040516),(516,53838512),(517,16588953964689),(518,7612490538356868),(524,17144362944674),(538,15486622712985),(540,4265087365048873),(541,4476738380518431),(543,2021455024766339597),(545,472901669232260212329476),(547,84525),(553,2301023399529798529186),(558,1037816461059459678624837151),(560,2292128881769487949),(561,32262905952),(562,33330098216),(563,8776878598490248),(564,8953905191116896),(566,16242538764353),(576,4042486451805650961),(577,3754291678512180767),(581,8457463879753744),(593,2143249838917807275016),(596,33347971243),(617,32132915855),(618,8459670569164873),(623,2292092596940204575),(625,2292092597885238331),(626,2292129433137478712),(630,7613456511757974),(631,472938924028930770078724),(637,24444171828),(643,33200091784),(654,8738938856701976),(670,1995009039678081900105),(672,6633281921222991377),(686,25028950530092),(688,34154076905),(712,32408968905),(717,8459670166540369),(732,16524007002279),(742,4265085752349240),(746,8742243840086580),(747,2165675699791482383),(755,23380887906869),(761,2291728146165024512142),(762,55323175504),(764,8192407150157),(766,1700095637231528856072),(769,33074257543),(778,10527769230595599),(780,4167776363112374409),(793,59089049),(795,30255718093),(800,7191382288587396),(801,15765258456728),(802,1035021001272032513545),(803,32408182473),(805,1173496767893634318895),(807,14786179920862793),(809,16524814699726),(828,29046954149),(838,8742042127131304),(849,16868943432854),(854,8460705119967404),(855,16512018835505),(857,34141727807),(861,31319218341),(862,65398450),(873,17005981827263),(880,15903244512918),(881,60119211),(883,1894259597957144077),(887,17072550654041),(889,32273419941),(894,4475091667943983),(907,2143142813759340562441),(914,34288008375),(932,8425382100427436),(938,2183901750667260433),(940,4476029125313745484),(957,4330716830105901632),(958,8953355323398820),(960,32124522121),(962,14539889450458701),(964,14868147417735),(969,1035020967604187580937),(970,524607676662008246438916),(975,5992632323955214),(978,6696735035914285),(979,8741144865325096),(980,2292093693767479341),(987,27955371141),(997,2291808231447351839),(998,16589229740697),(1005,17487009734719),(1007,8176613566010009),(1008,3609645559735943199),(1015,25854785908277),(1020,3805764099283529),(1022,14664815953041),(1023,2039504469950226446),(1026,2039292883487186991),(1028,16584116871761),(1030,3912690120793609),(1036,2227128405556388515493),(1037,8950875073576479),(1042,11759356200902175),(1043,6903986900071895574),(1053,33074254471),(1055,4476745499316784),(1073,2183901962205182025),(1075,15484605243950),(1079,6633563740602405424),(1081,4330505733413327424),(1084,16315023723145),(1097,32944530117),(1102,13837221043335),(1105,2292093695651254843),(1107,2183831380850931753),(1109,16868673166021),(1110,43851919),(1112,64068269),(1113,11842745355919),(1126,26349670917),(1131,7984500742729),(1135,20081805642249),(1139,14251955659399),(1141,4472889954560543),(1170,13150294198927),(1172,2183725488440119856),(1174,9291426235685385),(1176,20080191621641),(1177,16792296179765),(1181,8776949331227286),(1194,3736927377509272525321),(1195,3699591022661129),(1196,50424895),(1197,2002345645007969798),(1198,2001149307240846345),(1199,6020791612624900655),(1200,22279225379337),(1201,8953903059106912),(1207,2003120388528949769),(1209,665021086242160251398),(1212,8953900354279489),(1214,7014359037987990),(1221,3681984076846471689),(1225,17144221635222),(1226,64327877),(1250,31729752721),(1259,34154340069),(1260,7158254836297),(1263,7895689151472272),(1264,8953900371606604),(1265,7614489052663973),(1270,1140243048065592723511817),(1272,3524012750935049),(1273,2143575792790452334633),(1274,524902932689793821971462),(1275,524930602805904386298886),(1277,13832683062039556),(1278,30115180688),(1281,14253593078798857),(1284,30254930577),(1285,14596500197508),(1294,55669385),(1296,16523999670961),(1301,20438876724),(1308,16934026432150),(1323,31319215750),(1328,32002908367),(1330,47009957),(1332,4331666337869879336),(1334,1140288516411623760482320),(1337,1173551972789900832809),(1341,14312722932233),(1350,20218437193225),(1363,10281883818543625),(1364,17072548528180),(1365,7895337480273936),(1369,9432437527678468),(1370,31866333892),(1371,2143720754812146749060),(1378,315037532548937710752581582878),(1380,7570571696713),(1386,12674084645129765),(1401,13213500210704),(1403,31852922925),(1411,23129574025),(1414,24876752521),(1415,2001853407536357385),(1416,31720032301),(1417,6485353944873001),(1428,4402210521105332277),(1441,15970754441873),(1442,969752651428557492742),(1444,14820949687038005),(1448,2292091978466489909),(1465,3681987379683697216),(1467,30913940105),(1472,31729209509),(1477,7188067484198929),(1482,15486488490641),(1485,13457917135054864),(1488,2291987044768715311),(1489,24205521631312),(1511,4042272598806004255),(1525,3753197108367465481),(1534,7298685252860644356),(1546,10281059184822788),(1565,4330928486095037005),(1566,11760322838567438),(1567,7473339381658257),(1590,17133872688264),(1637,4263158111562271),(1638,15415751239720),(1639,32132923023),(1641,34135375400),(1643,15418972500511),(1644,20217631886863),(1655,8174203805136937),(1664,3681703153774919711),(1680,4041640379614780967),(1681,3609646659247558681),(1685,7894516052807697),(1686,117419),(1689,7473339381654148),(1697,12117892223108),(1699,4494257383142420137),(1701,14539888233848351),(1704,54631045),(1709,59087505),(1711,8460291861996197),(1715,32407657156),(1716,8174478674655277),(1717,11406962991569417),(1718,16800081332277),(1719,665327331016819347974),(1720,12113722505233),(1721,17067308298292),(1723,19493323295),(1725,8460567142556327),(1738,30645766793),(1747,1804294742163609613),(1751,5992631518648840),(1752,8460286755688080),(1760,6697271503384117),(1765,15691842144905),(1777,16524544678060),(1787,10492576661261834),(1788,14868143219335),(1794,8951012522253888),(1799,17074704208584),(1802,1154336524786747744537736),(1803,1108825956367881740297),(1804,32405533329),(1806,9329083434669060),(1808,31998451215),(1813,9295900658642953),(1819,4439154939148456086),(1820,45656349257),(1822,14045668520580),(1823,7187523776309264),(1829,6633563740597944873),(1840,45664485973),(1841,4331879097008464015),(1842,32399250065),(1844,3681350763524680720),(1846,11759356201950734),(1848,17062848393758),(1853,32132898441),(1855,16520356617780),(1857,7894512831574544),(1861,4473854447875631),(1869,4474762206579298328),(1872,8600685085300936),(1875,10351221367918095),(1881,54079119),(1882,8385584908761133),(1885,2039503990657671209),(1895,3699934612167178),(1898,16313948932745),(1899,14388186929296),(1900,17005981827255),(1907,8742248284266152),(1911,9293627406424585),(1915,1172477345380188617457168),(1916,17072548528186),(1918,7188076613894686),(1919,61164169),(1927,1163919806914533717519495),(1945,13449172698825275),(1959,1579340156619953339129374),(1961,12117489044100),(1962,30115176500),(1966,2217291276224692521536),(1968,4257672150975017525),(1969,8952251351883360),(1975,6489096153942221352),(1977,6485628802854957),(1978,61956141),(1980,4474758906970648592),(1986,4474761656823480344),(1987,2291726911603363315743),(1988,8742042119266984),(1989,8738938833627689),(1991,5318191583411064848),(1993,2291988142534982670),(1997,2069644981265318058560),(2002,23659614225),(2005,12668041719825),(2011,19094599697),(2012,13075795180561),(2028,1025597568283200200196),(2029,2069861580121076435520),(2030,8460704181212815),(2031,482272561390099634069510),(2033,13218600484927),(2035,13080358583313),(2037,4584396990262591552),(2039,7226434788877),(2040,8738927022455833),(2042,8460429710954664),(2056,9326884411413508),(2058,31316856463),(2059,31856085641),(2061,32275012799),(2063,7472298090070079),(2064,3175535891229973513),(2066,15486626378376),(2067,8390129546748476),(2069,51726893),(2074,529875341137308366412297),(2077,16039743163045),(2082,1893062500639052809),(2083,27952969745),(2089,2021310365301480973),(2091,6765861863980568),(2093,8738941004185640),(2095,31319215753),(2119,6204085536891534),(2121,4584396984893882392),(2125,4584397127699979840),(2128,4866742897996469257),(2130,4758655063023684612),(2131,923798378502990613001),(2133,37555217),(2134,15695472822345),(2137,15965227896380),(2138,10351839843208710),(2141,13975830168358406),(2147,8310941582369289),(2152,4758337235311401481),(2153,2199422118674351553584),(2154,2291726770866951061545),(2155,4493234828721853060),(2158,27026076295),(2165,4474761655749738512),(2172,8739383313),(2173,61429293),(2181,13766487777417),(2188,8175441031493673),(2190,32398205605),(2192,1755653094604706962985),(2193,4294756899263379503),(2196,8175440755718185),(2199,8315212393372168),(2221,4293419477580668452),(2229,600630233254361144414208031),(2230,4476742682313269),(2235,8460704581505189),(2239,4331669437106188977),(2240,18422729284105),(2243,7188067484184593),(2245,4257879402469412361),(2256,17487022105231),(2258,27567399557),(2269,8460704583865999),(2281,15691842407049),(2286,17068248621705),(2297,8460291593560743),(2300,7335808072294633512),(2301,33069560473),(2308,5005537569939976),(2309,8317819975377417),(2312,14868013200008),(2314,2001606497779063305),(2329,8317828302141485),(2331,17474107507225),(2342,16449639108775),(2348,17058553426969),(2349,55999251029),(2358,25803128379),(2360,4475043130731954192),(2361,4474618166254797329),(2373,17140192734870),(2379,8950043994258960),(2381,8328098115125),(2382,5588619562386745881),(2385,7046779703147545),(2388,3609645006622572057),(2390,3681987377532010513),(2392,7472856573456960),(2394,20426555962),(2396,15406064759833),(2397,17480549974553),(2398,1903696338964140032017),(2406,7895331026010649),(2409,14111294705829),(2411,26284961064990),(2421,8741144861130776),(2423,7367647746415268)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27d989a1c79c5d0c3c30e17a42df39e8e760b7851672c46bb01c9cb9145c51606087b1145ce7a0b7851639d9cb1145c2de39e989e205820a72e872239e82de1ae9cae28685151aec2de39e81fe1ae451739e82de7218e2a1cf989e205820a72e89ae2a282665c288121459caa718870b1c28a96367a5c6aa688ba44248170b78e7a55647b32a99ea90b7c2de39da9f90b7ce520b7852a1ec9c3220588c662e827274748c739487b20b7852a2059c32231aa1207f8daa6bb98b262b8a8a40489c5231d8be6bb9d2d205c74a1a0873ea8647b339d8c8e09f827259342df39d82de09c8db223142df36c8daa39498be600964e39daa1207f98b262b82de20587b2629a62e62842df00682de6258db613598b936dd7c699a4db309f826239d98b136ad89a39d82727264c8f5c7826262c47f71fd952e32396da0099bce6198daa09c9bd936acc8e5b687f654b8aa602a4c8f36a9bda3238e7e6f34c8f09898651fdc7f605c8db11fdc7f63239bd91fdc7f636ccdb26f347f76198aa61fd9bd23a280726f847f76f287f66f68e7639f83d60609bce14f86c20fb8d4a57b804e36d47f70f587f61704db7a9d9ae11fdc7f60f5818214f8d2214f845e88e8af622c4db309a986536ac7f609f9bcd323c7f66f3827261947f7619826e099952e00996d91eacc8e291aada3708db61ea87f6a6548a700688a50b7c6de0b74da30e0867d056d3920564d8f7a98d49107c03a10748f723d8ff1138c6ea1384d7711e8dcd341cd068dd4d4b9d2845130cc5ca9c342a30a88d4a0f6423709082351fec4561fe456324285612f9ccfe2f942fb0be8c312f5c1b24aa465305c8bd5118c6523bc44131048461358c6a21a9a2f9356c3267eb4c1330488a9353e74a348845d170c3ee224a7490a2e4d24e49649069c8022039fc20fe9f91003c5c2003828a06946b71ad9c59069c1a67da4d270b084611add89201c92f1170c6b617045b75a099ea0989801109c5b61094d1301a8fb2546428b34494f600341270a28f3a40f8f363b08b5e01a8b1620292ae2ec812602e4d1353da41133ec21e19c8dae2999c6d33dcdae16645b77c585b533ccece8c0413306e8131339c7ee043479720080422c58795337c3c209286991e5c87a1e54cd708e824a3ea49972008b166d341a706981927d446b706786b5170d7d6072a0410f4c5c20f447ff26587fe0784cbf353a51d188df3624b862132eccba57389321814cbb24b892a5744ca31818ef67924c9b18182ab09982a9316da027914beb59a827e65a4a73184863e637494f95a98f9190c64207d46d703d8a6625787d25a1885238386d5231c0aa5c74813099970a28689ae72f8a9625a9bce1cf85167188d9e6d9862f367821618b9101145ca6619ca4bea2985151fcc9126a58be91f2c1fe1ab47233979cbd1aed70a099989d1add4f65f5818682e46632238171131c7221ad8cd21ae441f2c5880a107446759c82ab0aa97f239684665fb8e5666b44670aa97f2396978639b8c590aac2aa5e1967238a84c62a98465131c2aa5e18c5a59c42ab39c82aa59c446709a86f10aace2a119978623182aa0b644675fb874a09a820a51e42ab0fa82aa09982725e142ab1d283ea39c82aa2a982661fc42ab05c8aa60fa88120c483d60aa877658882669e48e225d9871a16143eb0b6846607f83be1318026231826e58e96361ab89be56c420f19881fa08380260fa817214e82f600a44c739c846711987ca574894e08284c67a1494f119991d1f2c7ca181826e0ef47cb1199e8a2a98e6e3198a5a0ef86f27a188f207f9f0e79b8c6e25b8a227979e321f28fb6771a66a43f91062ef900ea5a82da29caa91119c4662a9894e1bc4c933688daa320c5f238944673168465317dbf20284c5b09c8605241de4a46e9e8518bcfe21f1890508ae58608a43e70f9862d0c4c3e60c445eb0f985e9315e7c608a4c53977822905cc17208a4c4b32082292f9c3e62f94c470f98dc530ec3e6a4e4bdb0f98f412f5e8be08a4bc30f9960d205c81608a4b970f99bc52e4e5a608a4b8f0f98cf12dbcefa08a4b4b0f991650b2c3e60b24b0f0f98d592c1c3e69ab4b030f98e912bfc3e68e94afb0f98d752bdc3e676b4aef6a182292bac3e699d4adf0f9a5b91ecc7b208a48930f988912b6c3e67e84ad70f99b512b2c3e62f547871e182292aac3e6a914aa391a82292a7c3e6a4f4a9b0f9a9512a1c3e69a34a7f0f9a6fd29de7de08a4a1f0f99091285c3e695249e70f98fcd17cc5f208a49e330e8229113c44e08a42c30b0822926ec3e66bf444b1128229110c44208a444711182290a4c3e60a442d30f982d114cc3e614c45370f9853514ec3e614e453f0f9853d147c51e08a45131448229266cc4a08a4463118822925ecc5608a496331482290b1c2c608a445311482290f5c3e60f5450f1438229253c26a0ef491b4588229245cc5a08a46f31818e6e1bc48d31ff88e51bcc8c623495d258e963656c92ea440904224581fe1ab8a221bc82d9) (ReplayFast.packedGroup 6 0x5659dee58f477b734807266595a51ddd4a6525a73e52e46bb1aea2d679846bb01c81f676d9996752459313c94f25378072521410707f857a0d0860e3958e760fa8e6e31988f22a986ba041859213c826a60098ba62b8ba22888fea8d19dce62a477315e8e5639d83ea39b8aa61ae859213ca3268a28d6287c475f278857a0f88451164dc7e55d457b0d08e562968e760fa8e6e31982262a9875e38881fe0068772245844e25880a20908eee07e823a018871e2848c321e1868a1ce8d660c583760e7aa2a8d08776594857a881857e86c457b164857a8e7477704187f631da446807a452880880a4b9477339d853d1d9cd66122c48a3d2475f319a4ea0d081fe0e08e6e254845d18acaf2389434300683422968c5e18aa4ea319462b00688690d0c3423888a5a02884123c48c210d0c0a239b834113bc4ea13b86210d0c1fa296881a0278c5e86e8f128858c6639d869207f8e560fa830e389862a245875e0d0857668199ee67ea9a667c475f13e8cbe091a04918ac1fa389886a41c44030a5829e100461f3358629170c61e170471f1f88c7e267470b37d8a0d1aed89e1ae9ca51c0ddc209b98e51b2cb2e01a888518bd49e560862e1b293fa56795d666587c91b2ce56188462f39386231c293fa1f293fa573862e57587021888c425768d962868a8a527959e94ba66aaa690fe23c8bbe1eb889d18bc6ca18b86ad1b2c1fe39b93f9188c1fe1ab86221b247031c0871e1d793f91c7c7664fe870b1c7949d1c0d5d257595da1c0870a3a3476757695d6574870a573913e07f955a93886ae888a38216c860e231470b31988f21c2470357087021d7caa6875470357595da36595ce32e8a8e28b875d188d5c239d95ce18895c623e8765188d5d61c08e765738a2e5708a8e527821e5768d9644f959eaa686221ea86ae26f95591d9d5d628b95da3658a8e1d7d49eaa6959d1c7ce6e5758aa6372a1d697895be39d95d2576955a094959d1c2ca5a31ba5e25718a7a56f470339d93f91b2c62e5759582576959e97191024108fde556462f5678e6e5738a1a2a289ae1b2958252795da387870e36790f623ca5c62a5870a18b95c51b2c6fe1308e6e74146b339f8e561cf86ca00682de39b8aa65048e56041869e39f86b208081fe93ea52a2598a420b6aa1a1a69ae603386aa1dc9c2a3888d8a423aa121fda8ba134a1a51b2ce6e2a99412395810639f86b207fa4fa94a896629086caa84873e0b7a8ba73fa20283ba40a10a875e143869a8f346cb2e3850e4f146b362781fe5c28e6e72e820a26c4663579a92294b442f34d8d2210b465f0a4845d18ac7e6a8a461f187a2720c8a015187c35235645c3170a1f9185d4ea09c9485179c26a0a09821170e1620cf9f8d101c4067b945471b282dd14ec53a18d863e1849a1d14ec616697861e6844527956a97d148de8209b99250cec33a0d89f7d146c0262bd44c30569482148815a3969481056c51a5188e7a517846614e944614984c2151947e28b871a99a910a418a84251a910642c94521798c76050815a437a4c651945471468e7251844c31498466130945114ec51a5188e7e51d451b51182721464527149948205c94621468aa64fe452705c852339593f9146d4461c08e2a51d8e761bc874a39b947e7bca5e25198b9e28d945eaac8e1e33890fe183862a3e7945a146946e31b89fe280a8c2151875e1ac451b1d9907d145d07600a44f733f853d12feb5e2148a0a4be44071c784061ec448b12fa18210a8489137cdb200985c205c44bf3d28406122cf4a82683fa81943f775a84de10183fa81e420f7e683fa7f240e312f84c2574402739c820e14b877a05c8662009852239f8db63718e2200680e212280d29ca8ffa0fd448b006802a8d2804a0fdcad66b6999a2aa83f5038df1205380e23ab43f7053a2520fd834e0fe87b10fdc3f6101871e0d89f4d0fdc7b20d89f81038cc9a0388266a19848a6ab420f39f866205c84f61dd820e373877a39c8e5a3888de200688c69c483f600688c623c88a21e982050bfc0a22998f11083ce7a05c8662373853a1dd877a3888dd21de8dce388801a13d8e5a39c81721988dea3068e7a14e877614683ea028820e3c480d649984fa27f8516354865e0bfa6e227d90a60508efe937973696b826e096821671d451b05ca7120fdc206a9d804a14685267db85861aba2220fd4deb13d88f23789aa25054de31de8776198817239e853a3738e22374c01a07f869e14685764998cbe66e44f73738e7a19881723748ada13d471f1c7a0c5374c77a1988e7a3738e2205c8ad66b68aca231851913dd3be13d4dcf1988172371c3d61174dc3203880683c4a7f29f8e2536dc3d605c48c707e88c536ccada05c4dab8ec833a89949f727e8a0202648c786e802922ee42e80183628ec481783d84068b8481301280291c8c72282884368b94723102840683e414f6b4814e10187211ece17a824842a8a847230fea07115bc56e352471f82483fa817414f053a0a1145c7f6)) (q (ReplayFast.packedGroup 6 0xa1ba42e0b1851e07481de285a13a909a1ea0c98d0e90d88e622f84aa67342e789982e280182e690b842207481de838a13a7f7a425108e42e0b8a0068cd842284e81d683883ee1de899690944232c58cb2060806e11e99b21088bae3cd874a3b9a0e208286890b9c8d289982e277fa005002c47e0b984fe002a1763da42e30b8832e0cfa33634ba42d0b8c2c696885060b887ee192a41a42f8a3690b880e9098a4334d841128de5a242f88d334b8411192ccb2060841e201a42e34aa425141c03a00d85050b8c06a0b18cb206080ba3b1903e0b8a42e10795aa141e41a41ba1e90b8c1823408d2e90d8d128cd42c714a84120b1852a7ba42c714aa0e28cd8cb205c82c6801836e0e5838e899a42e829a13a23688d10b1c2de0b1852a349a0e28cd83169688cb20608a361418f6a4218ebe290a3b219282e290b464b1ee80c21928bb9290c3160e4836a90ba2661eea1a128dc52a349a3369688cb20608a368ec83920daa42e899841e9069cca42f4a370b782c60c58cb218e863e0b8a42e1ee9c2d283c38e2364a0390b841e27fe05690647bb1fb880a1eea41927dd01a90d48d314aa33632c81820c585063da9086349a5a27328c4a90688d234a8d0a075a42e90da0062029edd234e0e290981f221e8396788880290b46130cb835e899a02a90b42e30c58cb234083920dca4368eca266587847e01a86120b844b32cd88d212c49db3f0990926cd56e1a7499f0dd853521ac04a21a494f19d8a110cec33a2534953870a24a0c9a3c5253e85a2538bfa7e1494f0d48e2d1d6c75a3b2a301251cc2a3a649030e39b2923ec0560b548171438172671802e67582725ff443727fa6b9102e4662058436102a09d231c66e14d486b292a1ad1ffc7ea804a43e202a4491fac7ea803880e91047eb2018945137c4de37347e72cf82911f2e05621547b38cda42e331a4351ebd06697890811eaccce336a3351deca8634e47771ff81f11dce9726444767430a301103dfc21039f611d8c902791433ba16834e0ce475f967a84264a474336ba8822929a8e41b461f1878ab91c7c67233d46db123845910fc43e37687691aec94e63946b72fa99151acc6be7d9468b046815d187ced6001460f22290222f345c30098e0e0e7868916dc0263838a6d15fcd2e51042db0b782d915ec4661818c9a09f991d159cc5a643446b8b383fe83a423b00b8c56015802e1159ab693e810600a823a0fb846a078808a15982063889c29159c02e08e8d8d11ac02e115823a0398d8d08ec18293e9ab600b845600aa3e2315844a0f88cae08e43b71b68e4a4ac423b2a98e6e39d8e56707873e1bc8452869823a1d89c0a9168cd2914423b9018cd2900402f00b801a08e402f93e8106005802e0808056012805a39b851e143869a2fd846a3ab8baa0ed820a23243b72fda2520ed86be439a1a911ac50e109869a833a3da11aa2ae0f88ae21598af20c28576a1685b511ae1ca2cb9ff21438182047812a4f88ed23b2a3de9508c2e076a8ae84ba85a3a6a8d28fb445316b858a1b8a4da1ad4343025809294584e508ec02a8f8850e6ada4fa041820629093c608e83421178c3e55a43431ac850e94a81de93e8a426ad93c614781820418aa61118cae0f88ad22b885662fba1b639b8426395873e1bc9c0a0d0a3ca32da3c50d0d9a61d3a25108eca424f181061a68e067b89d4230f8ad208ac3e2117410739b810607f857a07e822a3898af20f883ee117850eabb422b93b810615ea4fa0d0823a2968e6e39d89624238e2207e8aa602aa58a07f8e5631989660fa88f208a844e18390725ca874232a90ce13e846a11484d27f586ba56244538c9857e8be422b041857a00680a22a980aa0d0824239d8e5631989660fa8e6e114822a076868a187873e2db8cde16885c282d99a61c786be602820a68f471f8769ff6895a40a9008b1a4b745c31cf85c2677933a16b86be702457b2968106962a4fa07f8e763958c66259834239b8aa6090801a02a80a222385ea076861e15e8ada6c5814e164866a1fa8eb23ab807223283b61b199dd164c73a1d9457b389845e2bca1f5041c10615e84ef22385e9041c57a0d08a5a39d8c66395810613b81fa08e801a00a871e276873913be5e224588ae38984122749081041c57a31984ee0418c5224588ad041ce560418d66087801a2968e7631985921e181fa028871e284459313b857a10444ef041801a07f8e76319805613b80a21c78592183c0560d08e5641c866a3594593296834207f823a39b860e38941070d08a5a39d8e6e319875e0a5805607f823a028859213b871e041860f351a7a913be5e2245908222b41070a580a20d081fe50e80560b5857a1838e562968e760fa8e6e3198aa6419871e216810619a836aa8a9cc613e84ee8c9a1a68bea352a1a857e1dc44ef1dd8d5d041c05615e8e5639d83ea39b8aa641c810613b83a68c9a2fa15fa351164c57a0d081fe50e8e567f3862113bc4ee164475f15e875e104477713c86ae1dd877a) (ReplayFast.packedGroup 6 0x985361d9424b01581260258416075a2660d98fa5075c02e8018122838812602da13a28784421d6a2c500bc2e209288b606080b684ea0e2046812204981de90981d6899823690d838602599da105891230e99d605c802d0b8c18202da13a838811a0488126077a426075a26608da436123a2c62a18441092c0b684e81d6899806e048a0e2046812606081663b88ede3a7a5560ba8abe2d7a42e2cf8a9e6e583ce8b1423701b84aa4fb41d704981de909838683880b684e818294c81d63c0a2c690ba436813894622f8a161e5a419048c1228019dfe049824a05c82e28b1812280181de909831602da13a025a42e251a4363c08daa0b382422d484164eba3ba1a18dbe21a909a08d424b049812280181de909831683880b6092a1390b8c126048a006077a4260c5a0e202da13a110824b2a78a1690b9fde9064123048a42e0c581d689983360cb41d72cf80962dc41238388032027831602da13a04681262e2833e22ea26694ca2c607582ca0f4a38e41b87f690687822c5880a092879a3f48c2e04885520f1424b05c83c226d824a32182cd075c49e123849690da266926a405049c2e289981d60c581250b8c1d60b98411075c0b684ea336075a43612180960b8a42e1ec99da0d183320d7835a87aa266801a3b25bb8ace24042e38cd82e289981260c6832a87a832f23ea3b1049c12610442e30258de6104417f77fa42d049c0b684ea336075a4361218096678907a3d8812633287b290982e2838817e2a786926728e0e23642e30e5817d049c0b684e81d690d99e241e8f622d8a3361218182411850204982e20cb8a0e801432f8cd80b684e81d690d81822d88a0241142e302d8a9e07841278cd81d690d8b6206080b684e90460b880b684e81d690da33612181828388b624118a1690680420498bc280142e702da11d075c412075a26602583ee2dea61e5bba321075c41202d81e277fa42e8cd80b684e99b23cd8ee611e806e0258182838811a35d815e22d825680da40505fc1e202dc09606080b68cd82e6075a0060fb817e7ee8d066678a86235a61e2d5a42e901a2660d7875601a84767ef417f0b981d6801a0e200c80b6104a336025818290d817e1ec8b3e379a2660cb822e031c0c68ec432f0cb806a11f8f2905fc2e613780b610481d6801a336100809605f86060ef842290184827054423705847e899808a49280a28ec822e119417f0b984de02d81d68cd80960608aa62598aae1bc817e90184821d59c1505fce427598a12023817d0b9c2e602d8e261fe93290b9c0b61fe842290980b60b987aa90ba336332a4369068096137840222b8b3605a869e10e8e0e23696e67ed443b2d9a4ae389442390980b60b987aa90ba336332a436025a4fa98d843a10442e702da42610080960b9a4fa13786060ef88ae2418ca21b585790efc2720d8c27e0ef84650b9e41a137a42602582e622b860615e83be09c9e4a7ae81fe61d42e7025818207bcaa639586f102dc1ee02da1ea83881da90981d280180960b9802690b853620383524988bd63c842e707b80b687a81d2801a0e200c81da9098096060a02a899806a0c882c605c82e61fba1a23ad8eba41e8f1a0aca47e2ad8b2a0bba43a1688dfe170853a8ec42e72fd857e37fa3b290ea14aa4c91bd0b1c02614d41ef07b83d614340b707ba0e2076a426074a00694c8442899a1f601a8ad227f82c600c818220180b63ae8fd66b5a42e0e282910b8c7e690b41ef838a2c6047845e076a426074a00602581ee1fb8806203a41a90b805e2d48de60e2a2ee0b4a26690d92ba15fa31507be0e28b1811e11781d28018032076a426025818207b82e2906885621e8de62cfa2660b1806a70e80b50b8c1da07b845e0a5805e2d488aa4198a4626c838a3e942c708ba3b20e082cd07bc45e06081ee90688aa42f41ef838a2c6047845e909887a7678b1e90b8b260e28c2290e40970b182e202582e68cd851e0c28ace07b8b4a19741ef0b882c602582e68cda8d290d842207b94ae90ba41a9098cb2060a13a22f879683842e70b981ee12e81ea12e81ee0b982e20b1a3721928d3907bc42290682e680182c606089922638d2a90b8d36342880a2c5a33690d835e69ca8ce4228ec21379a460304097108a41a0b9a0060b8808a84e809634aa42e34d8d0a27da335025c2e202282e607b82e68018422906a42620182e2022a13a02582c632c818212e852e1478d2e343a42e215a43696388be1e59a6a7089e260d4836212b843d108c2e60b882c6141842290b8d2e192e02a07a4507968898e42f8a41108cb8a0b882c6108a13a8dc8d3a1478a162d2845d108c2e6801a426203a0e200c82c632c8182050806607a851e285a1ea11783522c68a8602ea4363b18b5a8fc42e70b8829a0b1a5a232c818201f82e614781d23c094ae077830a838a13a90da42e9098ace22f8afe11789e61e5a41a1a787c10b9c2e20b1807e104804eabc83090b8c2e690682e20b1906e10442e3968a2660b8a0060b9a41a))) (q (q (ReplayFast.packedGroup 6 0x34f8112909818a001c12a001804221ba8aa90641133a68f4634f811a22f819204a80024ad410b031803e0428112110a2c5044c03e031804684e810a8018766838410b0c5802e14c8da20a48b3e22e40c78cd803e031a006042a3b20d6817d042c03e031a006240803e011a13a8cda0e206380c6801810a0c58c622b38b3e90b87b28e4a906899410b0c58bc1031e33600f83560d7a3b223ea42d011c316011a00603186128cd40c700f8046801810a2cf8e968998336031410b011a00600f831690b833e89985562b382cd011c31600f802e044a0e200f804604b831600b802614c84428b1811e909804e01d810a8999bee3d18d3e5868daa90b8846906804221e813104bc04e01d83b20fb404700b831600f804eacc80760428a62212882e90b80468cd835a0cca3b289985daa4540470c5803e00b8046044c5560bea915011c03e0c5802e01d804e042884a90b961a36a403f044803e0c58412009823500fc412044803e04b8046009816300b8af504bcb622d68161011e0e2044803e87a802e05ba42e34c8e96534a26604b8f2e3c6a2960118fee449a41904be3b2117812e80182ee16885a615aa38d05bc17200f812e801a1ea4988f1641e802e05b915a018a266a31a62212985a21cca40508dc02e93a416390b8e96899412f04b803d044c03e044a00604bc07601283b21174113909803e87a809e00d81128cd812e08f8e9608da2668ec96268538b2a90e824a05882b1092c06a87a80365fe8f2108fe426318a42e8138b1a3c9423704b81128cd803e87a8e96899832200b8d2e534412f90981128cd812e0f5a1ea00f8e96899832200d802e8b180be08ba3b20e781d502fc492a368f363b08c0a01a80be02c890e24f8c8904bc1128cda1ea9098c6200ba42e8138b1a2d683522038bb24228ec200985320f5a2c60a3a2660dda3b208b9c55044c4ba104406f00b915900fe13a87aa0e2104806e00f8112801802634c802e14f85426d8831689999e233c8f2d044c41200f8d3200b83a2025c026150403f104802e00f8316044403f025a41a90b8b5a87a8b1a838841200b803e8018186019880a7779ade3b1903e0098bb232c853d00fc41200b803e0de8113009a4e900fe1ea90ba0e200f841200ba2666788f2e3c6851a98c409790b841200b809604ba00620f839a04441d7009853104be1ea83881860468dc6822409787aa42e2c6a0e200f84128ec834e025a006061806607580ba1fb812e4caa439075e1ea8ec834e838803e3ae8f1a60a8fee058cf327b0412f90ba3b20d391be5018f2102dc7ee4ca409787a802e014883e75ca2667ec932a3fb406f84ea0e20468c6200ba42606488be025a00601ba42e813879690680b68ec834e08da2660de812723994e102dc05200b839a08f88e6538832689985f62109d0d01bc096801a13a838a42606488be00f811a82fa26601b823612a831e059a3b23b78ece02da41a21e812d02dc84615f409784ea42622fa0e2064811a318809690b81262ce80b61fb8d2e8f9a2660c88235049e13a838a426064802e90688b24c5887a93095f502de4262ce80b60c583228998d2e2dc40b784e88be318802e08da2660df94da2dc40972c68b5a3308352203a06900bc09680180b684e816290ba0e200ba1ea0468182822802e3714097075802e11780b684ea0e2046812606081de90980960de850e89982362a1a435025c126077a426075802e11780b684ea0e20468096060824a899823690d82560b4872d095c12606080b684ea0e204681d6077a426092a26608da436025825632a82d304981d602da13a0258026391853690184a220542572dd88e1092c126077a426075816202da13a0258f02a41a4368138b8222f88ea6a441d7058a42e00ba1ea04980b684e80960c5834e0d483268eca00689981de3c0a906a40a426813a4362e085ce22f88ea9018256657416300b845e696802e0498096008a266058831614383a20e7a0068ec81d60f9a435075c0b684ea42a838416302da13a0258126008a26601b802e117a1ea838811a060816280181de90981d60c7a3b232ba4362d884aa22f81663b88e9e009857e38382f203d8695075c126058a006077a4260258022899802e11780b684ea0e2046818208da4362d98b0a9978861058c0b684e80960498022899806e00ba1ea838811a0608322058a43612a99e23cd8ec23b9925a057825608b8262901a3b21db99c5058c02e87a80960498022899832283880b684e8b0a2b187ee777854e3838eba90e8fee3c6954d048c06e12a93e900bc09600b8b3e37981d6899402f0b8824a838802e801803202da13a01980560488126060a42e05881d689983660b482e602e938a1ee42e7046a021058c2e20b980b684e802e8018066048a0e204680960608b524eba41a2029dde3ad8eda0588256391a4050b9c8b609282e390d802e801a0e202da13a06082e289981d612a8b522cfa41a116a42d0b8e43600ba006838812602da13a025836694ca2c6) (ReplayFast.packedGroup 6 0x6e84d675141c739b84de04197720719e22642801278d41c7137990a04197726ada55106ec4de0719e3206381fe06e90562ef84de07f9e2a2a289ae958a4de2a593624d681fa393990a728802a78e82160188d9e1c9a48238e89c236e87f23858e1a31a8d6e1f341c741481fe06ec4de78c818e78a934a16e85b261f96e5068c18e09c81a228b81fe64c98ea5a898a1068c18e09c827e597419b09c9941064c272063ddda13799360639ed278b826a57a9aee3939ecd063d936137818e57a9e2e0649aee7b341931379e2e5e784de78b818e57a93b673391d61359d6d063c4de78b826a64d418b137818a7ab81065e59e260638276578418f0629eae6ad8e6e7a49eb601c992d062d92e1378272789417f134a6dd05ce32e7f488068ca416f7fe88827d64163137876224ba57904fc4de2769e2d04dc4de718413313781326869a1209c980504cd8061379a1204c94ce39b9aee6874133137826a684412f39a8af104ac6be18da3a1049ca225a84123137891622b865222a91563a341130a5829e009410b07e8715038c27611940c713793f9030c4de1cc40ab2b49fe901fc27256b403f2978bc6157402702a802600f801a1369ab6353845e3a38c36313883203180c23838e0a317807e02a845e6ad802600f84da3538e8e30d801a313883203180c238384061cf848a16b858a93686e618e9679031c01a19e8812039886a41d40c300984da3538d4a030899e03080aa136845e30d9ab6009803e3538e8e0068c4e20c8e2201f859a3848a4a9ca802a016a56e352845e15283f615d840649985e21228fb61d49c09030c0261368d4e35280c20eb8535030c0aa6ad802600f84da3538e8e35288c616440ab136845e310802614f8d4901fc07e02aa9fa03140ab009803e01f84da03180c202a8c8d030c27262faa1203040c7009803e1369cbe6279c861c680c31cf848901fdab635284da00982de14f40270098d4900fce5a352803e136806f1cc92b2122403f3958e52136853601f866e0e7806e00f8e52136845e0538c3615e8a6a2e780c66bb8e22030a4f609f9935031ce52136845e30d820a388990a030cade8d2820501fc06e136803e3938e561018a6a01dc20a7389fe228e406f3938e52136853601b82f6011406f39484da14d866a36f803e087860201b8ae6947406f14d866a11780f20eba6f66c5404700680a100fce5214f84d900ed33a1d1855900de00a7ff9f5a300887d00cc47e04d402f1378621000c4de000a43600c802e9018e461cf402f000a43600b87561d4a3368ec8d0e14f85420c5839e0e683760e0a42e801a26687a8b5e01a803698c8b1a3c586ce41e86ee0ba403300c800290d802e1888e46901949e54e8712567403300ca33600f803a00ca336000a43673da18e801403f068a13900cc03284e800290d89a600ee0e206ea42500cc18a83840070418465000c006909800201d8032071a005000c03a000803e00b80460d9806d011c00200ba336030804611c80e236da2c5011c006909a336332803a011803e318802e01f40c300e8002001a426011803e318802e34e8a9e0dca006285a0e26b393da906403b899803a7ba800101de33600181cd00ec00200b803a01bc0c614c403b000803e00e80328018006909838a9238a0100ec03280180069054033000803e00b80260e18531000c006909a0e206e803a00f802e00ca0060138002899836e04f9d0e1558a620be84e5000c03e00ca006011802e00084420e180c28b14003838800690980468cd8cca11f84fe3da8f663a78ece85a800255940338388006909804600f803201ba26601da3363328d1200287ee201886e42fa41901dc03e11080768b1406f01b803901fd4c640c954500ee0e2001a426011803e318802e84e811a22f8192048a26600ea00601992b68b184428cd8cca121819a106a14100ec36e04940071378006801803a8cd804600b81c2042807e18594d501fc04623c803a00184de0428112801a336070807d044e0068cd81c200ba3b2236822e57384c207f955a1ab862e888a4be575410b001a00600ea33607084de00b810a8ec822e04184c1042c006801803a8cd81c2137804600b810a53581061308262521410b001a00600ea336070804601fc03e31883920daa42e1eca26611f951a107907a9068f620178b5226e84fd001c4de00e83ee00ea336011803e0f5a0e201fa2662d8810a044a13a753818e0468f2e3b38005044c04e0e3802e090ab3101fc03e013807e0ec410b00ea0e28cd847e00b88da06d953900ec02600f803a058844100ec03a8b14007001803d00ec03a00ba4ea031c67e00f40c312494c501dc0464ae811e838403b00f8076801804600b83820e283668eca166899822e01a84920ba8f363b080c613080b203081fe00e87ee420a419031c1aa838407700f8386838802e00985320138296031a13a01d8029031c11e00f8e9a0628f4634f8005011c03e00b8316011a13a031810a00985328388442046a2c63a68f46)) (q (ReplayFast.packedGroup 6 0x907880a90c440f7eaa25a202a261063c8561778005049d66209c8421044c98e001407f94a87ad00bc12616c862a01f818e18584c207f86ae04984da044802e8888e52103462b049807e063861613081fe1ab811200b955609ca222529892a39494b5044c07e00b86161308662005c11202881fe005891624688ae22a8af24ca87a220888362534017005862a00995ee2ba8e2518acada18aa1f5198c616130801a042461708980c6049ce5600b407f393802f00b872201f81261c8802e0b7875219841271858126063866e00687220bf80c5049c6ce049802e09c94991b3c1261ce872200b827e1308a2ea7e81fe5a886ad049c72256b873a00b874a13081fe1ab8126a7e46171c8802e01f873a185818e00b86ce1ab8a225a887451b3c7221c946631c886ce00b461718582de1c8802e198827252694961d4c5b213e9b81198c02e1c886161ce958e52c95ae4758745185c72200b874a1308672a7c872200b8662185875201fc07e52647530d681291d2c72208980c51d1c722a7e802d1ced4be1c8963209c802d1c8c02e04184c209887211cdc916104472304184c200ba46e1cd94961ce8106130802e39b818e1958a3e2a98e761bc8662446949a1c892ea387910644386f6272900e3f280061daa5ee9788cc633694aa77e94569f496a205086ae44e869d1cec02e52686be524473704184c239b818e08487361ce949a9fb94911cfe5ee001473b00b95ba1af95791cdc02e04184c291b802e168a5e604184c20848e6e06386560b7949a8e8a7ee6b9473303780051cbc7d2001472707f80c51c8d48652f94e652646cf563827252544ff4c9800513dd69241644d72948005063d4ba0638106130826213f440f1b385061358942146431f8f7831e89e440b177840a1c88802203840e80944df13784f5149c4de1494077137807501bc4de01b46bb13786b91c4c4de1dc4703137a9591adc4de1ad43b713783b51bfc4de69545231378521164c4de164457b1378579041c4de04146ef1378701159c4de15946631378661109c4de10946d71378c591b3c4de32e458b137858916bc4de16b469b137a5751a5c4de7f146931378d651a3c4de82b468b1379fe1055c4de05546871379c0919fc4de84d465f137a4d9192c4de7f5462f1379f09188c4de80f461b1379035184c4de1864603137909517dc4de4ac45cf1378da5170c4de4f045bb1379db116cc4de7aa420b1378209004c4de00445a7137a895166c4de4804577137939915bc4de4e0453f137853d15ac4de1a1455f137919d155c4de75845531379e51152c4de69245431379e3d14ec4de7294537137990d14cc4de793452f1379d49146c4de79245071379e45140c4de4da44ff13795d5136c4de57344d713795c112bc4de79844ab1379e55129c4de72a44a31379779127c4de76e44971379911121c4de79644831379e7511ec4de76f4477137977d11cc4de754445b1379e69114c4de79c4443137980d10fc4de694443b1379a61108c4de5dd441b1379789105c4de5e04403137972d0f9c4de5e343d3137968d0f3c4de77243c71379c850f0c4de76d43bf137974d0ecc4de77043a313786990e6c4de72b43971379cb10e3c4de5c2437b1379cb90dbc4de3a3435f13793a10d6c4de1cf43571378a690d3c4de70143471379c0d0cfc4de704433713796e10ccc4de706432f13799210cac4de6464327137991d0c6c4de63142fb13799150bdc4de63942f313798710bbc4de64942e7137989d0b8c4de59642df13787390b4c4de7a342cf1379cbd0acc4de757429f1379e850a4c4de79f428f1379e81095c4de755424b137873e11487fd08fc4de1a3423b1378239073cd2222a88f281583d606e41c70a684e61aa947106ec56e86140f703d8005068ca1a98a419b23d959232d93b1064c856001418f137a489062c0fe001415b97f800504fcd1e17740070018e5204f815a64e413f04f82720018e560634007001813e06484de04f800665082620624193066818d056c006056994204f819213781a2001815a04181c65ea41a3001815a650418b04197a9056ce56063813e09f813e063828209c94a2597815a07e8e4e07f8a8a286993e6288d6a068934a1d789126998189068e4b6415415b07f9931001c4de00181a20638e6e0569de208298e9056c4de068818e0019ab6041813e0608e2a39d86f239b815a74d86563d48239056c1a20638e6e64f84de068818e39b81060924007068818e38a813e39d815a1bc8276001415b13781a2063813e05695a204182765d4415b05684de04f84f2068818e09d81ba13881065c341bb06881ba063415b13781a2063810608f8159068c13e09f81ce62881ce597813e2a981a264f84de63a8e2a04f86fe13e873a6e098c9092c1c65e9423f04f81c695142371378736a8641cf09c813d001c4de39d8005071c26204f41bb137813e0418e6e939413f13781c6063813e78d990a09b820a56f413f39a84de64284de071818e4d7826e04f95be) (ReplayFast.packedGroup 6 0x88283fa8b741a7083800903fc1a600240ab23c814e15980e6200800a02a842a7e440eb010808206c8aca00d800623c8b020b180eaa0094c200a81fa07b892206f40eb2b28b9600188f22cd9eb298d9b1639580e64358249031c1b201080822d18aca2e58b0200d9abe80b90be00188f205d87ea0d68e5601584b1010c3d6010802500dc03623c80c681581ad031c0c623c80e900dc0c623c803603ac026304a1f5031c0c600b88f203a80fe2be87c9058c91223f850503fc0c600b80ea93e808223c80fe3718ad607981fa01681ee06fa51e388885624a88fe2f68e9616da5fe12f926673e40ff031802e93e80820f5845e2b282c601b85ba9bd878a08140eb02080ea034802a2a682962b2845d031c18214f8e7607580fe3e680c503fc182075853e39d816203180fe151800906bc1d60e1838a215419f3bfa4de38d8e3231889f27108259061c95600141770ed8065059da8271c9a99057ca661c59b3200a411f09b802d046ca6200140bb0cb8266106408314a851e3488d2e34d80ba0468d4e2f08081046c3d614740bf09984a102ec1c214740b31ff8191019c06616285ad02acdc22009f61020c856102800501dc6ba95aa36d019c0820f785ad013c8ce0014043010831214340430b28b9100dc8a222a8036010844e07c404301795ed00dc29601380e641c82960399701008c106119400b00d888e0088076010a106061802e079888e0f5802213b803601d8042841818685f811a01981b205d82c60c5800a0e7837e101a15e08b848e4968eb641e8eda94999e20598b5687b88b6329400b05d84ee0b1831622383d6008803601d8042841818600ba17e0468066002a1de06c814e1b6880a8578006777837625d898a257a80a3ad84069338b0e3b6822e8ad815e5bc82720cd404306c8ada05d84ee067802200d80762238f3e06c8042101822e4968eba3c691be3888469010c1b205d80aa21b8ad62e5888e00884ee00d80763cf81860ff800a8ae8b2e46680660108886388a2ce160a51e81640431fb80422cca2fd02ac4ee008803601d888e3cf81860ff800a466806604780aa8a893f63ae80ba1fb857e01040ab061822e70e925901dc1b213b8c26008817600d800a223919a0b1853e0c58182076818e861837e01d839e0fd840608b80b20ff847e02aa2ba06d86c902ce17e02fa15d02ac2ae0ff847e8ae81b601a887a277402305d800a13b802281180aa3a580b102ac4ee008a046002817602a80b306381da14f40ab00d888e818a0820c8806a06c84ee309a096002817646680768398b6212482ea3cd8ec20b1853e0e78182a32a0c501dcb322c184de2d9a56e329402301d8036019800a835888e8188b2e06c817646684ee00b836602a831602c87ee25d895e008888602e8b0e8378eba3b1a0e63888fd640f8b5a83a92c235a8bb502cc3160198b2e001880a8378b326bd839e820a0c608b80b23ad8eba41e8f1a67891be0afa0e683a85723038b660a8a0c102ac88e002a0d606c817600d834a1fb880a8378b3202a81ae87d80250d2c02e002a0d6223a0622cb81b205d8036466800625d8ad6388a0ea0d28886160a51e830434b0d4834a837a0c63838aa90d9e64200b40230018b3201981420b180220c58be282080ba2f98eb6a3ca0e506cc88e371419f0c582c505dc4ee34d84ee0028d2e063411f046811e845403700d9b5e224a25d01dc1427db40372b69f5a000843229f9f89007ce7614f400b13b8076075831600b801e000840e32c800a34d8d0e10b819e10c817600d419f81881b27e2400b0c583660e2800905dc02e34b8d36343800a837a0da203819e0018b2205d440f13b853e01dc07613b81c314a8a160078dc501dc05a0078076070840e4198dc5103c97622a41c342087be1ed8c46009407700780764ca8e2501dc01e000879e93e81fe070401f103841e2b684c215e8aca81581fe0808c3e00aa4fa0078e4e16485ba1e2401f0d5836e01d801e08f840515ecada0c48025159e186203814d130c40e14f84ed107cb42107805a1ef447f88983fe820441f932841e2b68025107c7a62d089b9103cd2213b41cb2168005070c1be307857906fc616049c56604941b78ae88068af41af2e58bed06ac972001416f7f485de8cc40438b0880a8ae400b06b8d1e0008d0a34d841206f800a00b804207081aa82c404300b9fd206d9f59002ccb2060898226390be001840e13081ca7f49f5a7fe816e0108009072c06a072a332107a329072c47e7c7a16906fc1ae3478d367ba41af1ab81f21ab802e06f81ae8cb81b282c41af07281ae83641bf7f49ffe06f9f591abc6ae823802d1abc52a147818e2858d22371419f06781b2811461718597b118ac62a0cf46630ec82660ef462b0cd82660bc461318499990c3c30e0158c2241c8e250c3c30e315438f0e3839609982e5078c1e27d2802d07bc18207b8579185e59a14145672a9827e15945e7383a4b9177c80a8ca45b317986fd04fcd1604f44db09b8415130e00a)))) (q (q (q (ReplayFast.packedGroup 6 0x438a1103cc1fa00681fe04180760f1847a0d9800a03c83c298b8716028811a04380420c888f288881a20f3878e49d81c903cc36607f847a0418076028834a23ca2220f380f201f434b22a81e6228899a05a878e008849e24481a108dc07695a807607f823609c807662698f694d990108dc23607e801a07f85a201d834a63d8e6a3938a1a2a280221a4990600a82ca36780ca602986e1c18c76050a4fe23c81e50dac4ba0c3436339480210d2c27201d42370a08075048c086636407763e807609a83b101dd33e01d823677c834a5d880a20868016048434b95c83b101dc3b201d933e0d88a660d29d3e19c9b5a0d9c0ca028436377c830e002823a01f81fe2bc8b9208a434b0d280820c3434b63e9a360089c9a6fe8f963939e1508dc3b20d89d3e00282d608d834a5d88682030aa1908dc00a0b5836263e83b2397a36e1a082350d8c3b201d835319b8a660219b590d2c26209f862600898fa0028e6e640832663b834a94a8ab263d8b9a135434b39b99023668a3e08482ea03798f21658e5664143270c4a52a2ac88aa22884d625e805a0824323001aa0a073431f1cb88e1060c18226a41f306089a1025c182025417b060817900bc1f200b41e7079802d069c1a600b4153054802d044c11200b40fb03e802d03dc0f600b431325f802d0bfc96a00b42eb259802d076c1da00b41df077802d0b5c50e00b40cf033802d05ac16a00b40cb032802d074c1d200b4083020802d0b2c6820bf412300281210b1c6de1ac42bf0d496890aec106a8141a32a281a10adc00a19442af00287350aac00a29d429f08e88a90a5c00a17c424b00289e108ec00a245422f00282b9083c00a258420b1fb87bd07bc7ee1ed41eb1fb8bf5001c85e00141d72138005073c85200141c3252800506ec95a00141b720e800506cc83e00141af1e78005069c97600141532578005053c82200140fb03e8005047c83600140db036800503bc0ee00141172918005043c7da00140ff297800503cce0211b4043006881900fc00a324402303c804200883ea0aa86f1008c04200880f2393803e0a7404303c818201081060478605010c182010402303c8272181826200840f303c86060d8832503cc00a041823a01040e7015994a0ca82960a9800a03c98fa00a86be03f859e3dd8f7a400a4de43492ea375998239486060548b9e6088006039850e47381e27a7988503fc00e00280560a58d5635a8e262a8996a113907222580e61dd40f363e800e015802e03c8d6a1c9996903cc32a1af82960a9859e3dd8f7a93790d24ba8dd66608b8a39486060548b9e09d9822001966e31f8fbd03ac00693e802d038cbe200140df001898a00b40d32618005021c0f200b407f0028919014c96e001403f082802d003c0260028296017906642f800e41b82d60148d86324874213e8d7a01f836a0b587d62e1803e39a8e6e393838229180869838ca9021e7d6078407f0028c81014c00e002805208f906642f829604e8e261e18789018c62e0bd8a3e387a85d00cc26a097862d003c0de0a5a076034805e009800e02190660388d8642f80de41b8bde2d482960028bca0178d7e03485f20fb83da305a0762ff83720c588260148a46284807e38a8e4236f815600a806217da30a8f3a3c28928cca00c40e3037a076034805e2d490be0a58026002906e2f48bde38989e200380e219d807d038c05e42f90660a58a46045802901fc07e0db40df04e82962d4906642f8a4603780d201480260388436389829600289e20ae878619d836e262802e0559f55038c026017906642f80e2291829631f885d003c00e07a802d038d066017829642f88220f280e2021c08600a40e3034802607840df0028d863248e11034c00a1138035014c1fe4194027009805271e80da031c01a00a4027009803502ac5ca171406f0c7a20d009ddaa20a883e01490f201ba86e3888026006800a02a87861aa83c902ac01a15a80de00a402700980c600b92660b6800a2588a4627880aa05589b603484f203a84fa03840eb24c9715038c00a0ae89628f7a3aa8faa37e8c48b12350a13235ca2aa3a986a63eb86d1034c00a0de853a24ca3de871a3aa8fa8b122e882b5031c0d2006869d009c01a0028786291802501bc052002906642f8036113844a2bb80de01b40ab36188a501bc2961a7403704e8e25009d0761a7401f1ad85a65f48262116400b22385ea00783d6223a18600d80aa077800a009806e1ae8076198406f1b186c20e3402700783d622380aa00981ba1178ad607ea51e0b1806ea29866a1ca40ab0f5888e00781ba14f404300b8466175825e0c940370f5888e395835a0198489007c04200780aa00d8006010802e24f893a23c860631081ce22740ab00d8006010802e249893a02a852609a994902ac036001804200b892624f810600b8e760388519010c1b22b680c6010808206c8aca00d800623c80ea2cc8b4203f81d219e814e02a8f6e07b810e248890a2e9a80269f40ff00280fe0698806) (ReplayFast.packedGroup 6 0xb6c01665242c300597b90afc0165c442af00592110aac0165cc42a700585310a7c01614b429b0059d7d0a2c016141423b00593d108dc016140422f23f800108ac922000422324a800107cc93200041eb2e98001071cb9e00041b324d8001065c0166a04173005981505bc016108415700597bd052c016598413331e800104bc016629411f0059ce5042ccea00040ab1348001026c09a000408733b8001020c01670d4037005834d008c0fe1cc810e065803600140030b680860008282021802200583860d892c6020997e000988613384e201d40870e180860088209021c00209b801600085360bc8a8e24b836200882ee052832d020c26a000c386008810a020811e002830e0d5808600b82da08d803602a80761af8001047c00a02084560c3808a042808200b80360b6811e1af8075047c01604282da18f808200b823623c813210483ee0a983ba04780e60d8807601c8876170411f005863e888811e1678f7e418877e07c8125047cd5638940ab04280821d3875605c80aa05b410b020810a002812e071800e047836200886920b7823e055a0ca8ef81b28f2412f02081fe04783ee0f8812e38941af115830e00b81ae20441c702081c60bc830e07a83360e182660cf41eb005834e07f8106021a4220d1833e98b8119071c016071853602083620e18552141822207a86d5088c01614d8532099842207f81f60b689be01d41f307f81f5071c362071808208d80fb03e830d071c3860718dca07c820a2a3891e088814a0bb422309983e6052c14a01d420b06d832907cc0820c3821e07e866a021824e04783a61ca41eb0d4830d071c0220e182920b48a8e07182fe08d84ae19f8bf25d041c715d8082002811e0c381ae10482c200a41c3005872e04680f607e832106edd16125807212b41b7005850601c8291000c11e0d880020d6a0d28fe81b3220861d06ac25e0ca41a709b827a0b84197038818304381c9025ccb2025417732c8325053ccb2060413f32ca8ed017ccb2017413b32c81e9008ce6a008413304f802104bc12e008411f08b8021044ccb278740df32c8ac5034ccb218040b732c8ca902acd2a008409b32c836d025cb6a17f408b033881101ac11a03d81cd014c7e205a88e1009c016009404300d80b60348022037818606c80423958caa1a1805205e809a8518196807405300d8e560d6404302d803603480de0108022061805206d81b2003808a025806a09d8289026ce56019406b05e84f209d826a599964a7368c7a405a1527dea10e84f8f5e0af874e01a84b5025ce5632a408b09da30d010c10600dc04238980960038042117808a305817600d80b606c813a070817a7dc4097003804208a408b02280360038042104809617380b606d814e06c811e03085d228485ee0eb40930058139022c0420038a41010c09222680b601081ba00d81b606c811e003a4ca02281fe08ea1560258c060eb85ba37d823d024c0b601081ba226803605381b2078a4ca025801a1a78666082408b022829a1a7404300d889a34781f100dc0b605481a6044814e06c811e016803601082d60e24043026804216e81c5010c3020c180922df80427878205026c5da139403700380b606c81b608e82d601681a6053811e026833a00da4ca07f801a15a83a202a86aa174860900dc0b60698035026c0b6069813a389800e02d81b206d823a07682d601681a6053844693281fe006802a026822213e85f604c861215a80c206a85a908ec3aa0c340b701680b62d0837102dc0b6389420b03085f67dc41af033802d06ac1aa8a94083020802106ac0761a986a28de400f005800d042c2aa008407f0128515017c1f2005c29e08e838e017801601f81ae081407f0e380b601f401701f823a2d3838e01780160468a4e0824017006823a0e3906e041807e02d810a02881aa0058f1108ec23a22b807e274805a081807e0ab839e02d811e06c80520028512006810a093801738180160db439f01f80b606981aa025438f08e88ad0e2c49a078437b03b83790e1ce76008437b03680290d2c21a0d2437701682050dcc89a85643272d985fd03ec0fa00b43131358ab10bfc2fe00842f71318d3a00840f31cb815207340770bd807603c827e0c442f739b82f6395837a0c482f639580750bdc2f601d83760c4c37203c42f70dd83ce0bd800a0c48aa60bd80720c983c10ddc0f20dd80760e182760e241d70758026001438b03c800a92c832603a8e7600880f21958d96098a59263b90422e68c9e63d98f20baa5290e1c0f209899050c4c25e03cc31203c810601d40f303c83110dfca2a46b8792355881e2e2871d03cc0f20a08aa61bb43130c4837d0e0c0fa07843130ef83825d5965609a83120a743830e08e6e5da43832a98072595437f0ef837b01d83770a080f295a437309982f50d9ca560ba8ab108dc11200840f3041807607f80f262682f663d82366308366002a4be640a22223c802e02082d600888726024367006836503cc10601d827203c434b)) (q (ReplayFast.packedGroup 6 0x6d826e033c21e07e811a03d824e062801a07f802a0c3810e1768322076aa29020ca664a54013004812602082e2136812600480cd049c1fe00d808207c8076049812e09b934a414905a937a5ce971801a051831a00da4be027837e0de414738a8106026412f02081260418e2a04b809a00d810615b81f292f809e0b2837a16c81ea5ad412f041808201d8256971870e0ca910a0858f0e09681460cf4127041845a09b82f9020c03601d808204181fe07e801a1c5802a032865e04b845a2a38222271812611484aa92e815e37b803d04bc08200681fa00a871607f8106052820a020810607f801a07e871600a80ca052832a01d807a0ef812d052c03601d82224d28032414a4de0ee408300d80763878012157868e0b880ce1058a8e08889c61068126128808211d934a98b9052054819d020e8820098081049c0362a388660f040cf2a98e6e11e407b0838d82389404f07a83b500cc0360cf83461fd81a2888a62e1e38332036810e92e8e0e01340170018042072401300d8226005807a0338aa601d812638789ae2a484de004832e12b871a1cf9c72407819e00c82e9004c03601e801603381262a489ae01d8e1e137801236584960f5873d049c03611480120be40cf00d807a00580ce0a4845a365aad60e540cf00d8e2a01e82220898016377a4924158bbe0ad8266355a7c20be407b00d801639b807638780ce04986961c6862236b832a289822292481a298b90521e380fe124849613f86aa012807a03c412739b8126005845a08980760ca82060dd804a01e812f00d83f2121812e4079c720ce412f93783ba0cf412700d8e6e0058076387822228ca49209990520bea4de124a62e38d8496318807a05640cf15b826616640a70998319005c0ce0058e6e01ec27a06a401738a8016033807a05e835a0199f7101ec03638a80ce005807601e800a94a80420aa8e2206180a60d680668039f5e220a01901ec03607c814a0824017033801a0898026a20869e00581a608240170898aa694a940e01e8d56364825e0cb868a005848a0e1818612540cf38a801a1a7812e00980cea20830e077812504bc0360068076020812e23c814a08280ea0ba81ba0bc80120cc414b00d8e2a01982262a389c602e412f38a812794a8099020c00aa208a4a361803e010850100dc12e06f8082052836e04b828a049830208d81fe01d81f60c981fa02889be1c580ca0a998da00da4be0d884620a7414b04b8082049815605c816e07f814a23c81620704173020812e0a282660c04157020812e0a281b206f814b020812e0a281fe07d83268888e4e0a9412f020812e395836d04bc08204980ea39b82a601d83020948325049c082119808204184f20a240970468321020c12602082da0258e6e0bf409702081260b68106052865609d80ea01d8e560dc8096047ce1e11a4083049826204b81560d3812e002835209a81fe07d807604786e61af8d6a665863e1018176065808219a82d602aa305055c126098812e0d4823a09a811e01d80a2032a4be13e8e4e0a682de6e0412f041812e39b82c104bc106395815609a80ea01d82520af412709f812607d81fe09c8149049c1260a08a8a05c827205283720cd82ae028812e032a2da92f82fd05cc272049814a0cd8e4e0bf812e18f860e10281c60628171049c2c609c812607f8e4e07d82fe94d812d0b1c07609c8372387a5c643f8f9e0b1812d0cec0fe03c41c30708339140c69e30181e5060c1821f8813d13cc26e0c041ef01681ed119c16e09783010aac9d6503814e045415b0548159062c11a062a42105dc29a04182a9025c6ea1198371000c096000406305d8001005c01601840e700580e500cc01600c414f005814e000413f000801604f403b00e800107bc01607b41d700581d5017c05e000413b04e80010c8c0160c841670058165049c01604941bf00581bd058c016058800105fc17e000419b066800113bc01619044eb1428001137c8c200044cb1328001135c65a00042530948001134c5fa00044cf0059551131dd7600044c3005a12512fc0163d344b7005a5d512cd2be000449f2a08001126c56200044933c28001123d00a000448b3aa800111fc016192447b005862d11bdec6000446b1bd8001119c01618643f30fc8001118cf96000444b18c800110dd87a000411300080160444433118800110bd04a00040df0378001034c0d2000442b7998001108e04e000441f431800108cc232000440f4948001102c872000440745380010ffdc9600042870a180010fee65600043f742a80010facb9a00043df7c980010f6d14600043d716f80010f3ea8e00043cb3ff80010f1dcda00043c34a380010efc0163bb43bb6d580010ede23e00043b396780010ebe16e00040b702d80010eacba2000439f13c80010e3c4ea000438b31d80010e1cc72000437300599550dbc016154436300585490d4c0165ec434f0059ef90cec016150433700598cd0c9c01614e41f700581f50c0c01614d42ff0059951) (ReplayFast.packedGroup 6 0x1b88011014c6fa004403b02a8011007c27200440071da8011000c01e00180020c48031007c0061cb811a00781ce03b80da031401f07f8006046872e0758b3a0ef4007004803a000801e0418006a7d403b0048036000801e041800600e8e4e07f828265a823265f403b00d801200081f20d6807601986be8ff401f000800600c801209d803698d9676593823294a9669000c03a000872e00780f2075401f007800a0b5803a000809205680de389403b007800203a800600282d601481d205a803a0298192489815a00a8cae03f80564c2845d014c0020c7403b004801e00282d6000872e01a8006029827e03f8116590966a59d840a593401f03e800306b800200780ba0188b3202f401f02e80120008006014a8d2007800a113803a474807600a804a01698021af818d00ec03608a81ea156806e090804a339401f0008cae0578e25000c8e600181d205a88de27e8a0a1f7801e00e80ba000807a04e403b074803a02ec00a0b5403b0c28012108807638986be308803a600401f00d801208a800a11384460b5830a007855a5ffa24601d86be600401f28289fa2cc8001001c0ae02e8006038800a0b580de007800603880ae02e800a0b5815a037cb322b08e4e03740e300180ba02b80be038801f004803608a826209c80062e280ba02b805223788e627e8a061f181d288782ba2ac801e46c8501038c0ae05680ae00180ba02fc00a38982d6153400702f872e038800606480f304681160dd40e302e80ae074831d02fc0be395801200d80be02b8272098807239397e6509805202840bf02e80ae02f800a0b58036004822a01d86e60d68272912a3fe07a86be67f40bf004803608a80ae2a981060d9807201da52a09886e65f687920d681ee90f40bb06b80af09a8011027c262004404f05aaae100cc0120a0826a09d966d008c282004c04e004810602e8021004c0be00480f202b40230278e6e008801200c800a0b5804e10e4033038803203cc04e004814500cc03607e801a07f80e208880121c5802a01380320b3831607e809e299801a01d801200a8342032a4be39382de13ea24215540e300480af0a3804f393809d00fc03602b804d008c09e393809e00480f200d80120c3802200f83e607fa62e120403f00482660bb40230048aa60d7800a02780e2008803e1a7848100fc03608880120d7934a4158bbe03d803e3559cc103dc09e0048682051403f02780e203f803e38440f339b828d02fce6e02740bb0048521029c15203c831e07480f9027c07600480be00d80a6052822a03d80ba0498aa62a383b209b9056416a5ce3898102355841e36489ea36684d20278266157847610089ce1a782021aa811214040a700d8c1a052800a02e8126029815604d8a8e10384ba115826e02281e2058c16a00a80563154157306814a02e801202f80362a3836a103414b00d800a03d8126029872e04d8222052826e05480fa014815a23882d60748156a3483d20e884264c293e5055c136049826e00280a605480fa0b58e26055815f308845d055c3e204d81260298c1609b8159052c1360998125051c69a0f9413700480bf02f820903dc136049810606d80f6029413700d812604181b608880ba2a39746415801204d81fe040848104dc036049810606d822202e8a8e5d19056040813607f8036049810606d822202e8a8e5d190523e18472927839904dc03602e810604981b60888a8e5d1905604080a636f801a07f826e028824605a87e219981e223b843e12e8c621314103040803502ec036049813606d80ba05181fe98b8451051c0a604d812606d80f602e41370048e560b440f7046872e09b81fe05480f607e8321049c32e00d81360298012082859a0bb8a8e088974600290524168f86410807604982e20b9868a9a482fa0518dbe0bc814a35583ae375872e0458b8a01f8015052c0360888a8e5d1905e42c905a3898c1a05281c60a184ea12789fa0808c6200a816a23b414b1cb811628482021aa41470c685f69c54127049803604d820a0b9822288840a702981372a9801202fce5611f40a708280be01d85f604d871202e81460298401051c0360888a8e5d190524008f8636681460fd8629051c2e294e82e504dc03602f807617d820a0888a8e08981fe07e801a00a871600c81465d181364148f86400814a0bea2220b9414b00da49e0fd84a5051c03602f832e0ac84ae08583f904dc036088840207f84728888135049c1fe0be40bf00d80be049814606d82222a3835618a97469b183f502fc12605180be06d41471258036049822e0ca82e20cb8a8e5d1800a414905a4009042069814604f82f20f181320508bf213584420b58381051c00a0ca82e20bc803608b8a8e5d1905a4109052400886604c84b22fc80fa13582d61c0412700d8126125814608b81fe06282fa0ca832e11082e64d283aa19184f5051c12612581fe0be812f0668035049c03606d8a8e07f81260ec9052400812e10ba62e0d1412f00d84aa12b82321294127))) (q (ReplayFast.packedGroup 6 0x62f82ea019996605b9891002c65e04740070008e5600280020038e6e01d998e00182d60d6802219798ba23283a204a40070008e6e48d80760148012050996206ba5aa066400300780a6007800201b809e00180f663540070078006006801601d809e01b80026359886084904e971400700282d6007801600080061a4809e01b845601498d600481423678176656401b007809e01b9821005c01e027806e0019981000c01e027800a008801e00c80760038006660865e00698220408016656800200b80420478356a20803e65a401700780220028032006982203b807600199823879226037813a0e181c2066849a06990a64418356042900e36b80fe2e2815e01f8015006c00a01d8032001998200382d6006995a066910640381ae0508051006c00a00382d600c9226004c00a0588051003c0a6007400700780a6393801e01d801a00a8032133809e019997e0038c1a621803a01580063f190b2004808665681c600b400f0038ae201183e20fb401b23c80ba037800265680727c6400f009801a016805e012800d00ac02200d801d003c0220078076393841200a800e00dc0fa018858e06e402b008800a393841238983ee349801a08f839236f86aa32b83e200a82f62bc804e044813e045400f0078e4e0038035017c30e016c01a0098046012c20e092829619d8e223544047008800a00782d601d8e4e38984260e8809200dc06e06580661334027002807600d82d653283a6008801e083824a0a88e4e10983a2346802601180e2015806e6214047008801e0e8806e13384be0198586178a231009c5f603080260c1895100dc01e0028e4e00c84ce027997e315801e01880e500cc06e0074027007806e12f4023089801f01d801e009802259d803259e809a19780361cf81ba04740370078026008967600c967a026966605c80ea03c81ce59340333958026007964a00e804600d966600c802d00dc13200d4047007802659b80ba0089676049974641690421038c1a3898d5606e83ad00cc026395803100dce560098032002801e0098e5659b80ba008967604997464149002055814241790b206396420b58051008ce6e002801e009966e393967a00d96660008042a20966a052802200b4037009801e00d9649009c01e00940171f1801500bc1520004027041802e009807648998b207f996a07e80a21c580ca6218056017997e0168192056811a3648349009c00a00b8106009804601a811a04380162e281fe65a98b2012997e37c834901ac106053800200b995a07f812e65a404b04d8a220168d6a9e88889009c02601280c5009c02e04181fe65a98b202a80da035814e051982201a8026090a3d500bc02202e81fe00681fa0288716032802e00e807a62b814a068811a04383221e381ca0548b8a12398a901ec07607f801a02881fa1c580ca00b805600e8066017807a415906a2ef8fca00181d201680ce05e997101ec12602e97464d29971017c106299a4ba92f807a179870a8fd80c20ef818202c402f02e98821fd814a068a222046810e1e3988e17981c9007c01e00b4053115830e02281e100bc00a05f8072062805e00b80023938042713942607f805213b8082053814601d84ce028806601380d28fe408300b800202b815100bc05e01c802e3939c4d00bc05e01c807602b81fe00680a207e821a00b813e04680ce043929603084fa768819e133402f002821a032802e07982d6050808e025808200e9aae7c681ea04c8169017eaea048816601d846e02d835a902806602681aa02a805e91341ab0028a6600ea34e0b58cfa1399a4289d41670489c5270f81fe71181b601d412301d812207f9c46aba835a02b800a0008042054814605987f5048c00a000804207faaea0489f2e01d835a02b81520519d22059c0668fe412301d838a00081fe23c80ae0ee815243f91062ef90b200681fa132817a1c5816604884ed062c00a05f84b65bc805206297c20008e4e01097ea0d6a8825f480ae002838a000804223c803a05481b205196960b5a33d062c17e5bc805212d80de06289ee27c8e4e06a97e906cc1ea13290a642ea4de3fd8e3a27a81b105fce560758e6e2a9807204184c25be80ae041807606f817e5f241d702b80e905fc2ea000401305f801104ac12a00440370048dfa00d41d329c8011073c4e200441c3124803506fdd1600d41bb738801106dc3f200d41b3112803506bc43600d41ab0048c9600d41a710c8011067db82004419b10a801101cc07200d41974938035064c23200d418f0ff8011062c3fa00d41870fa803505edc7200d41770f7803505cc3da00d416f0f3801105ac3ca00d415f43a8035056e74600d41579f48035052e62e00d41471e4803504ec86600d41372a48035049ca8e00d4103193801103ec65600440f7189801103cc39e00440ef0e38011038c6e600440df08b803502fc22a00d40bb088803502ac1f200d40a709d801101bc27e004406b18d8011019c6be004406318e8011016c63e0044057) (ReplayFast.packedGroup 1 0x7809e007800200380ea02f807600180fa0718186395800a65da52a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3304:=zu 63 1 [61,55,47] (by decide)
  have Z3305:=zu 63 1 [61,55,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3528:=zb 21 1 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3542:=zb 22 4 (by decide)
  have Z3543:=zb 22 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3604:=zb 29 5 (by decide)
  have Z3608:=zb 30 1 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3649:=zb 34 4 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3658:=zb 35 4 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3675:=zb 37 3 (by decide)
  intro h16 h70 h78 h87 h90 h94 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u64 := (R u128 (m.sepC 63 (by decide)) 128)
  have u77 := (R (R (R (R u78 (R (zl 13 1 [12,15,5,29,45] (by decide)) u70 70) 78) u80 80) u94 94) u110 110)
  have u74 := (R (R (R (R u78 (R (zl 13 1 [15,9,5,29,45] (by decide)) u70 70) 78) u80 80) u94 94) u110 110)
  have u111 := (R u109 (R u77 (zu 44 1 [46,12] (by decide)) 77) 109)
  have u105 := (R u109 (R u77 (zu 44 1 [40,12] (by decide)) 77) 109)
  have u101 := (R u109 (R u77 (zu 44 1 [36,12] (by decide)) 77) 109)
  have u125 := (R u109 (R u77 (zu 44 1 [60,12] (by decide)) 77) 109)
  have u73 := (R u77 (R u74 (R u65 (zu 8 1 [9,12,0] (by decide)) 65) 74) 77)
  have u10 := (R u74 (m.sepC 9 (by decide)) 74)
  have u13 := (R u77 (m.sepC 12 (by decide)) 77)
  have u79 := (R u109 (R u78 (R u77 (zu 12 1 [13,14,44] (by decide)) 77) 78) 109)
  have u69 := (R u109 (R u78 (R u77 (zu 12 1 [13,4,44] (by decide)) 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 (zu 12 1 [13,28,44] (by decide)) 77) 78) 109)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s35829 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 38 0 (by decide)),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨Z1102,(zp true [41,55] [16] 1 0 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z1102⟩,⟨Z1849,(R (R (zp true [14,19,25] [] 0 0 (by decide)) u79 79) u90 90),Z1849,Z1849⟩,⟨bk49.2.2.1.1.2.2,(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z188,(zb 62 2 (by decide)),(zp false [6,17,27] [] 0 0 (by decide)),Z188⟩,⟨Z1226,(zp true [7,21,26] [] 0 0 (by decide)),Z1226,Z1226⟩,⟨Z2053,(R (R (zp true [14,28,59] [] 0 0 (by decide)) u79 79) u93 93),Z2053,Z2053⟩,⟨(R u128 Z2871 128),(R (zp true [25,38,59] [] 0 0 (by decide)) u90 90),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u78 (R u74 Z503 74) 78),(R (zp true [14,31] [16] 1 0 (by decide)) u79 79),(zp false [17,30,54] [] 0 0 (by decide)),(R u78 (R u74 Z503 74) 78)⟩,⟨Z1410,(zp true [7,37,55] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [19,25,55] [] 0 0 (by decide)) u90 90),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u128 Z3090 128),(R (zp true [28,41,47] [] 0 0 (by decide)) u93 93),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R Z983 u87 87),(R (zp true [25,59] [32] 0 1 (by decide)) u90 90),(zp false [23,24,57] [] 0 0 (by decide)),(R Z983 u87 87)⟩,⟨Z1582,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),Z1582,Z1582⟩,⟨bk113.1.2.1.1.2.1,(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3462,(zp true [37,55,59] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 44 0 (by decide)),(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),bk1.1.2.2.1.1⟩,⟨Z1122,(zp true [59,62] [32] 0 1 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),Z1122⟩,⟨Z1878,(R (zp true [14,21,31] [] 0 0 (by decide)) u79 79),Z1878,Z1878⟩,⟨(R u126 Z2774 126),(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z300,(zp true [7,31] [32] 0 1 (by decide)),(zp false [6,30,51] [] 0 0 (by decide)),Z300⟩,⟨(R Z1252 u87 87),(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2069,(R (zp true [14,35,62] [] 0 0 (by decide)) u79 79),Z2069,Z2069⟩,⟨bk49.2.2.2.1.1,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u74 Z605 74),(R (zp true [14,62] [32] 0 1 (by decide)) u79 79),(zp false [18,24,30] [] 0 0 (by decide)),(R u74 Z605 74)⟩,⟨Z1427,(R (zp true [11,14,19] [] 0 0 (by decide)) u79 79),Z1427,Z1427⟩,⟨bk107.2.1.2.1.2.2,(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u128 Z3244 128),(zp true [31,37,41] [] 0 0 (by decide)),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z1000,(R (zp true [28,47] [32] 0 1 (by decide)) u93 93),(zp false [23,30,39] [] 0 0 (by decide)),Z1000⟩,⟨(R (R Z1623 u79 79) u87 87),(zp true [11,26,55] [] 0 0 (by decide)),(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨bk113.1.2.2.2.1,(R (zp true [21,28,55] [] 0 0 (by decide)) u93 93),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3519,(zp true [47,59,62] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 51 1 (by decide)),(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),bk65.2.1.2.1.2.1⟩,⟨Z1157,(zp true [7,11,62] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1962,(R (R (zp true [14,22,41] [] 0 0 (by decide)) u79 79) u87 87),Z1962,Z1962⟩,⟨Z2807,(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),Z2807,Z2807⟩⟩,⟨⟨Z353,(R (zp true [11,14] [32] 0 1 (by decide)) u79 79),(zp false [17,20,30] [] 0 0 (by decide)),Z353⟩,⟨Z1316,(zp true [7,26,31] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2091,(R (zp true [14,47,62] [] 0 0 (by decide)) u79 79),Z2091,Z2091⟩,⟨(R u126 Z2983 126),(zp true [26,37,55] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u16 Z797 16),(zp true [21,38] [16] 1 0 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),(R u16 Z797 16)⟩,⟨Z1459,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),Z1459,Z1459⟩,⟨bk45.1.2.1.2.2.1,(zp true [19,37,47] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u128 Z3307 128),(zp true [31,47,62] [] 0 0 (by decide)),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨Z1026,(zp true [31,47] [16] 1 0 (by decide)),(zp false [24,27,54] [] 0 0 (by decide)),Z1026⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [11,31,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.1.2.1,(zp true [21,37,38] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3570,(zp false [3,17,20] [] 0 0 (by decide)),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z166,(zb 57 2 (by decide)),(R (R (zp false [5,24,29] [] 0 0 (by decide)) u70 70) u94 94),Z166⟩,⟨Z1205,(zp true [7,19,21] [] 0 0 (by decide)),Z1205,Z1205⟩,⟨Z2017,(R (R (zp true [14,26,28] [] 0 0 (by decide)) u79 79) u93 93),Z2017,Z2017⟩,⟨Z2846,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),Z2846,Z2846⟩⟩,⟨⟨(R u16 Z370 16),(zp true [11,59] [16] 1 0 (by decide)),(zp false [17,27,30] [] 0 0 (by decide)),(R u16 Z370 16)⟩,⟨Z1388,(zp true [7,31,37] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨(R Z2178 u10 10),(R (R (zp true [19,22,28] [] 0 0 (by decide)) u87 87) u93 93),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨bk107.2.2.1.2.2.1,(R (zp true [28,31,47] [] 0 0 (by decide)) u93 93),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z921,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z921⟩,⟨Z1521,(zp true [11,21,38] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk49.1.1.2.2.2.2,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u87 87) u90 90),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3357,(zp true [35,41,55] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z1057,(zp true [35,59] [32] 0 1 (by decide)),(zp false [27,30,39] [] 0 0 (by decide)),Z1057⟩,⟨Z1782,(zp true [11,38,47] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2660,(zp true [21,59,62] [] 0 0 (by decide)),Z2660,Z2660⟩,⟨Z3616,(zp false [3,20,33] [] 0 0 (by decide)),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 38 4 (by decide)),(zp false [3,30,39] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1106,(zp true [41,62] [16] 0 0 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z1106⟩,⟨Z1858,(R (zp true [14,19,35] [] 0 0 (by decide)) u79 79),Z1858,Z1858⟩,⟨bk113.2.2.1.1.1,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z192,(zp true [7,11] [16] 1 0 (by decide)),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z192⟩,⟨Z1240,(zp true [7,21,37] [] 0 0 (by decide)),Z1240,Z1240⟩,⟨Z2057,(R (zp true [14,31,38] [] 0 0 (by decide)) u79 79),Z2057,Z2057⟩,⟨Z2876,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),Z2876,Z2876⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [14,37] [16] 1 0 (by decide)) u79 79),(zp false [17,39,53] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨Z1414,(zp true [7,38,47] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(zp true [19,26,31] [] 0 0 (by decide)),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨Z3102,(R (zp true [28,47,59] [] 0 0 (by decide)) u93 93),Z3102,Z3102⟩⟩,⟨⟨(R Z988 u87 87),(zp true [26,31] [32] 0 1 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),(R Z988 u87 87)⟩,⟨Z1586,(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),Z1586,Z1586⟩,⟨bk49.1.2.2.1.1,(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3467,(zp true [38,41,62] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 47 0 (by decide)),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk65.1.2.1.2.1.1⟩,⟨(R (R Z1142 u70 70) u94 94),(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),(zp false [30,51,54] [] 0 0 (by decide)),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1885,(R (zp true [14,21,41] [] 0 0 (by decide)) u79 79),Z1885,Z1885⟩,⟨(R u126 Z2778 126),(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z315,(zp true [7,41] [16] 1 0 (by decide)),(zp false [6,51,54] [] 0 0 (by decide)),Z315⟩,⟨Z1260,(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),Z1260,Z1260⟩,⟨Z2079,(R (zp true [14,37,59] [] 0 0 (by decide)) u79 79),Z2079,Z2079⟩,⟨(R (R Z2942 u105 105) u125 125),(zp true [26,31,41] [] 0 0 (by decide)),(R (R Z2942 u105 105) u125 125),(R (R Z2942 u105 105) u125 125)⟩⟩,⟨⟨(R u16 Z729 16),(zp true [19,31] [16] 1 0 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),(R u16 Z729 16)⟩,⟨Z1431,(R (zp true [11,14,26] [] 0 0 (by decide)) u79 79),Z1431,Z1431⟩,⟨bk107.2.1.2.2.2.1,(zp true [19,31,41] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u128 (R u126 Z3292 126) 128),(zp true [31,37,62] [] 0 0 (by decide)),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨Z1005,(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),(zp false [23,30,57] [] 0 0 (by decide)),Z1005⟩,⟨(R u16 Z1631 16),(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.2.1.2.1,(zp true [21,31,38] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3531,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z3531,Z3531⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 53 0 (by decide)),(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk65.2.1.1.1.2.1⟩,⟨Z1161,(R (R (zp true [7,14,25] [] 0 0 (by decide)) u79 79) u90 90),Z1161,Z1161⟩,⟨Z1967,(R (R (zp true [14,22,62] [] 0 0 (by decide)) u79 79) u87 87),Z1967,Z1967⟩,⟨Z2821,(R (R (zp true [25,28,38] [] 0 0 (by decide)) u90 90) u93 93),Z2821,Z2821⟩⟩,⟨⟨Z357,(R (zp true [11,25] [32] 0 1 (by decide)) u90 90),(zp false [17,20,54] [] 0 0 (by decide)),Z357⟩,⟨Z1325,(zp true [7,26,55] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2095,(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),Z2095,Z2095⟩,⟨Z2999,(zp true [26,41,47] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [21,62] [16] 1 0 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1463 u90 90),(zp true [11,19,35] [] 0 0 (by decide)),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨bk45.2.1.2.2.1,(zp true [19,38,55] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3317,(zp true [35,37,38] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨Z1030,(zp true [31,55] [32] 0 0 (by decide)),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z1030⟩,⟨Z1742,(zp true [11,35,37] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨Z2636,(zp true [21,38,55] [] 0 0 (by decide)),Z2636,Z2636⟩,⟨Z3578,(zp false [3,17,33] [] 0 0 (by decide)),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z174,(zb 59 1 (by decide)),(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),Z174⟩,⟨Z1210,(R (zp true [7,19,28] [] 0 0 (by decide)) u93 93),Z1210,Z1210⟩,⟨Z2029,(R (zp true [14,26,41] [] 0 0 (by decide)) u79 79),Z2029,Z2029⟩,⟨Z2853,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),Z2853,Z2853⟩⟩,⟨⟨Z385,(R (zp true [14,19] [16] 1 0 (by decide)) u79 79),(zp false [17,27,54] [] 0 0 (by decide)),Z385⟩,⟨Z1392,(zp true [7,31,55] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨(R u74 Z2201 74),(R (zp true [19,22,41] [] 0 0 (by decide)) u87 87),(R u74 Z2201 74),(R u74 Z2201 74)⟩,⟨(R Z3073 u64 64),(R (zp true [28,35,37] [] 0 0 (by decide)) u93 93),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z932,(R (zp true [25,31] [16] 1 0 (by decide)) u90 90),(zp false [20,30,51] [] 0 0 (by decide)),Z932⟩,⟨(R (R Z1544 u14 14) u62 62),(zp true [11,21,59] [] 0 0 (by decide)),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨bk113.1.1.1.2.2.1,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3375,(zp true [35,47,62] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨Z1067,(zp true [37,47] [16] 1 0 (by decide)),(zp false [27,30,57] [] 0 0 (by decide)),Z1067⟩,⟨bk107.1.1.2.1.2.2,(zp true [11,41,47] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2669,(R (R (zp true [22,25,37] [] 0 0 (by decide)) u87 87) u90 90),Z2669,Z2669⟩,⟨Z3632,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 41 1 (by decide)),(zp false [3,33,39] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1110,(zp true [47,55] [32] 0 1 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z1110⟩,⟨Z1864,(R (zp true [14,19,47] [] 0 0 (by decide)) u79 79),Z1864,Z1864⟩,⟨(R Z2756 u62 62),(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [7,19] [16] 1 0 (by decide)),(zp false [6,23,30] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1244,(zp true [7,21,55] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨Z2061,(R (zp true [14,31,59] [] 0 0 (by decide)) u79 79),Z2061,Z2061⟩,⟨(R u128 Z2881 128),(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [14,41] [32] 0 1 (by decide)) u79 79),(zp false [17,53,57] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨Z1418,(zp true [7,41,59] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.2.1.2.2.1.1,(zp true [19,26,62] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u128 (R u126 Z3195 126) 128),(zp true [31,35,37] [] 0 0 (by decide)),(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨Z992,(zp true [26,55] [16] 1 0 (by decide)),(zp false [23,27,57] [] 0 0 (by decide)),Z992⟩,⟨Z1590,(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),Z1590,Z1590⟩,⟨bk49.1.2.2.1.2.1,(zp true [21,26,41] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3495,(zp true [38,55,59] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,(zb 47 4 (by decide)),(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),Z88⟩,⟨(R (R Z1147 u70 70) u94 94),(zp true [7,11,31] [] 0 0 (by decide)),(zp false [30,54,57] [] 0 0 (by decide)),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1889,(R (zp true [14,21,62] [] 0 0 (by decide)) u79 79),Z1889,Z1889⟩,⟨Z2787,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z2787,Z2787⟩⟩,⟨⟨Z322,(zp true [7,47] [32] 0 0 (by decide)),(zp false [17,18,30] [] 0 0 (by decide)),Z322⟩,⟨(R (R Z1304 u73 73) u90 90),(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),(R (R Z1304 u73 73) u90 90),(R (R Z1304 u73 73) u90 90)⟩,⟨Z2083,(R (zp true [14,38,59] [] 0 0 (by decide)) u79 79),Z2083,Z2083⟩,⟨Z2960,(zp true [26,31,62] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨(R u16 Z783 16),(zp true [19,59] [32] 0 1 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R u16 Z783 16)⟩,⟨Z1445,(R (zp true [11,14,37] [] 0 0 (by decide)) u79 79),Z1445,Z1445⟩,⟨bk107.2.1.1.2.2.1,(zp true [19,31,62] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u128 Z3296 128),(zp true [31,38,59] [] 0 0 (by decide)),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨Z1009,(zp true [31,35] [32] 0 0 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),Z1009⟩,⟨(R u16 Z1639 16),(R (zp true [11,28,47] [] 0 0 (by decide)) u93 93),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.2.1.1.1.2.1,(zp true [21,31,59] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3545,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z157,(zb 54 5 (by decide)),(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),Z157⟩,⟨Z1165,(R (zp true [7,14,35] [] 0 0 (by decide)) u79 79),Z1165,Z1165⟩,⟨(R (R (R Z1991 u70 70) u101 101) u110 110),(R (R (zp true [14,25,35] [] 0 0 (by decide)) u79 79) u90 90),(R (R (R Z1991 u70 70) u101 101) u110 110),(R (R (R Z1991 u70 70) u101 101) u110 110)⟩,⟨(R Z2835 u87 87),(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u16 Z361 16),(zp true [11,31] [32] 0 1 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),(R u16 Z361 16)⟩,⟨Z1360,(R (zp true [7,28,35] [] 0 0 (by decide)) u93 93),Z1360,Z1360⟩,⟨Z2099,(zp true [19,21,35] [] 0 0 (by decide)),Z2099,Z2099⟩,⟨bk107.2.2.2.2.1.1,(zp true [26,47,59] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [22,28] [16] 1 0 (by decide)) u87 87) u93 93),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1468,(zp true [11,19,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [19,41,59] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3325,(zp true [35,37,59] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨Z1034,(zp true [31,62] [16] 1 0 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z1034⟩,⟨Z1769,(zp true [11,35,55] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨Z2646,(zp true [21,41,55] [] 0 0 (by decide)),Z2646,Z2646⟩,⟨Z3596,(zp false [3,18,23] [] 0 0 (by decide)),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z178,(zb 59 4 (by decide)),(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),Z178⟩,⟨Z1216,(zp true [7,19,38] [] 0 0 (by decide)),Z1216,Z1216⟩,⟨(R (R Z2044 u101 101) u111 111),(R (zp true [14,26,62] [] 0 0 (by decide)) u79 79),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨(R Z2862 u64 64),(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R (zp true [14,22] [16] 1 0 (by decide)) u79 79) u87 87),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R (R Z400 u70 70) u80 80)⟩,⟨Z1397,(zp true [7,35,38] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.2.1.1.1.1,(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R Z3077 u64 64),(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z957,(R (zp true [25,37] [16] 1 0 (by decide)) u90 90),(zp false [20,39,53] [] 0 0 (by decide)),Z957⟩,⟨Z1574,(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),Z1574,Z1574⟩,⟨bk113.1.1.2.1.2.2,(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3385,(zp true [37,38,55] [] 0 0 (by decide)),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u87 87) u93 93),(zp true [37,59] [32] 0 1 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),(R (R (R Z1094 u69 69) u87 87) u93 93)⟩,⟨bk107.1.1.2.2.2.1,(zp true [11,47,55] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2674,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u87 87) u90 90),Z2674,Z2674⟩,⟨Z3649,(zp false [3,24,39] [] 0 0 (by decide)),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(zb 42 0 (by decide)),(zp false [3,39,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1114,(zp true [47,62] [32] 0 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z1114⟩,⟨Z1873,(R (R (zp true [14,21,22] [] 0 0 (by decide)) u79 79) u87 87),Z1873,Z1873⟩,⟨(R Z2760 u62 62),(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z270,(zp true [7,26] [32] 0 1 (by decide)),(zp false [6,27,54] [] 0 0 (by decide)),Z270⟩,⟨(R Z1248 u87 87),(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2065,(R (zp true [14,35,41] [] 0 0 (by decide)) u79 79),Z2065,Z2065⟩,⟨Z2885,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z2885,Z2885⟩⟩,⟨⟨(R Z589 u10 10),(R (zp true [14,55] [32] 0 1 (by decide)) u79 79),(zp false [18,23,27] [] 0 0 (by decide)),(R Z589 u10 10)⟩,⟨Z1423,(zp true [7,47,62] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [19,28,41] [] 0 0 (by decide)) u93 93),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R Z3234 u64 64),(zp true [31,35,55] [] 0 0 (by decide)),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z996,(R (zp true [28,31] [16] 1 0 (by decide)) u93 93),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z996⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(zp true [11,26,37] [] 0 0 (by decide)),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨bk113.1.2.2.1.1,(R (zp true [21,28,31] [] 0 0 (by decide)) u93 93),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3501,(zp true [41,55,59] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 48 1 (by decide)),(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk1.2.1.1.2.2.1⟩,⟨Z1152,(zp true [7,11,41] [] 0 0 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),Z1152⟩,⟨Z1944,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u79 79) u87 87),Z1944,Z1944⟩,⟨Z2795,(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),Z2795,Z2795⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),(zp true [7,59] [32] 0 1 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),(R (R Z348 u69 69) u79 79)⟩,⟨Z1309,(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),Z1309,Z1309⟩,⟨Z2087,(R (zp true [14,41,59] [] 0 0 (by decide)) u79 79),Z2087,Z2087⟩,⟨(R Z2971 u62 62),(zp true [26,35,55] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u16 Z787 16),(zp true [21,26] [32] 0 1 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),(R u16 Z787 16)⟩,⟨Z1449,(R (zp true [11,14,55] [] 0 0 (by decide)) u79 79),Z1449,Z1449⟩,⟨bk45.1.2.2.2.1,(zp true [19,35,47] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u128 (R u126 Z3303 126) 128),(zp true [31,41,59] [] 0 0 (by decide)),(R u128 (R u126 Z3303 126) 128),(R u128 (R u126 Z3303 126) 128)⟩⟩,⟨⟨Z1019,(zp true [31,38] [16] 1 0 (by decide)),(zp false [23,54,57] [] 0 0 (by decide)),Z1019⟩,⟨(R u128 Z1658 128),(zp true [11,31,35] [] 0 0 (by decide)),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨bk113.2.1.2.1.1,(zp true [21,35,47] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3553,(zp false [3,6,30] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z162,(zb 55 3 (by decide)),(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),Z162⟩,⟨Z1172,(R (zp true [7,14,47] [] 0 0 (by decide)) u79 79),Z1172,Z1172⟩,⟨(R (R Z1995 u70 70) u110 110),(R (R (zp true [14,25,47] [] 0 0 (by decide)) u79 79) u90 90),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2840,(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),Z2840,Z2840⟩⟩,⟨⟨Z366,(zp true [11,47] [16] 1 0 (by decide)),(zp false [17,24,30] [] 0 0 (by decide)),Z366⟩,⟨Z1382,(R (zp true [7,28,55] [] 0 0 (by decide)) u93 93),Z1382,Z1382⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp true [19,21,47] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk107.2.2.2.1.1,(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z904,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),(zp false [20,27,57] [] 0 0 (by decide)),Z904⟩,⟨(R Z1489 u13 13),(R (zp true [11,21,28] [] 0 0 (by decide)) u93 93),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),(zp true [19,47,62] [] 0 0 (by decide)),(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩,⟨Z3339,(zp true [35,38,55] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨Z1040,(zp true [35,41] [32] 0 1 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z1040⟩,⟨Z1778,(zp true [11,37,47] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨Z2651,(zp true [21,47,59] [] 0 0 (by decide)),Z2651,Z2651⟩,⟨Z3608,(zp false [3,18,39] [] 0 0 (by decide)),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z184,(m.conC 7 (by decide)),(R (zp false [5,33,51] [] 0 0 (by decide)) u70 70),Z184⟩,⟨Z1221,(zp true [7,19,59] [] 0 0 (by decide)),Z1221,Z1221⟩,⟨Z2049,(R (R (zp true [14,28,38] [] 0 0 (by decide)) u79 79) u93 93),Z2049,Z2049⟩,⟨Z2867,(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),Z2867,Z2867⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (zp true [14,26] [16] 1 0 (by decide)) u79 79),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R (R Z405 u70 70) u80 80)⟩,⟨Z1404,(zp true [7,35,62] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [19,25,37] [] 0 0 (by decide)) u90 90),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u128 Z3083 128),(R (zp true [28,37,47] [] 0 0 (by decide)) u93 93),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z962,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),(zp false [23,24,27] [] 0 0 (by decide)),Z962⟩,⟨Z1578,(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),Z1578,Z1578⟩,⟨bk113.1.2.1.1.1,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u90 90) u93 93),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3434,(zp true [37,41,62] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z1098,(zp true [38,59] [16] 1 0 (by decide)),(zp false [27,51,57] [] 0 0 (by decide)),Z1098⟩,⟨Z1840,(zp true [11,55,62] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨Z2678,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z2678,Z2678⟩,⟨Z3656,(zp false [3,27,51] [] 0 0 (by decide)),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 38 1 (by decide)),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.1⟩,⟨Z1103,(zp true [41,55] [32] 0 1 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z1103⟩,⟨Z1850,(R (zp true [14,19,26] [] 0 0 (by decide)) u79 79),Z1850,Z1850⟩,⟨bk49.2.1.2.2.2.2,(R (zp true [22,31,37] [] 0 0 (by decide)) u87 87),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z189,(zb 62 3 (by decide)),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z189⟩,⟨Z1227,(R (zp true [7,21,28] [] 0 0 (by decide)) u93 93),Z1227,Z1227⟩,⟨Z2054,(R (R (zp true [14,28,62] [] 0 0 (by decide)) u79 79) u93 93),Z2054,Z2054⟩,⟨Z2872,(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),Z2872,Z2872⟩⟩,⟨⟨(R (R u74 (R Z509 u73 73) 74) u90 90),(R (zp true [14,31] [32] 0 1 (by decide)) u79 79),(zp false [17,30,57] [] 0 0 (by decide)),(R (R u74 (R Z509 u73 73) 74) u90 90)⟩,⟨Z1411,(zp true [7,37,59] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [19,25,59] [] 0 0 (by decide)) u90 90),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u128 Z3091 128),(R (zp true [28,41,55] [] 0 0 (by decide)) u93 93),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R Z984 u87 87),(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R Z984 u87 87)⟩,⟨Z1583,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1583,Z1583⟩,⟨(R u113 Z2521 113),(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3463,(zp true [37,55,62] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 44 1 (by decide)),(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),bk1.1.2.1.1.2.1⟩,⟨Z1125,(R (zp true [7,11,14] [] 0 0 (by decide)) u79 79),(zp false [30,33,54] [] 0 0 (by decide)),Z1125⟩,⟨Z1879,(R (zp true [14,21,35] [] 0 0 (by decide)) u79 79),Z1879,Z1879⟩,⟨(R u126 Z2775 126),(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z308,(zp true [7,35] [32] 0 1 (by decide)),(zp false [6,30,54] [] 0 0 (by decide)),Z308⟩,⟨Z1254,(R (zp true [7,22,55] [] 0 0 (by decide)) u87 87),Z1254,Z1254⟩,⟨Z2072,(R (zp true [14,37,41] [] 0 0 (by decide)) u79 79),Z2072,Z2072⟩,⟨bk113.2.2.2.1.2.2,(zp true [26,31,35] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u74 Z606 74),(zp true [19,21] [16] 1 0 (by decide)),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R u74 Z606 74)⟩,⟨Z1428,(R (zp true [11,14,21] [] 0 0 (by decide)) u79 79),Z1428,Z1428⟩,⟨bk107.2.1.2.1.2.1,(zp true [19,31,35] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u128 Z3246 128),(zp true [31,37,47] [] 0 0 (by decide)),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z1002,(R (zp true [28,55] [16] 1 0 (by decide)) u93 93),(zp false [23,30,51] [] 0 0 (by decide)),Z1002⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),(zp true [11,26,59] [] 0 0 (by decide)),(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨bk113.1.2.2.1.2.2,(R (zp true [21,28,59] [] 0 0 (by decide)) u93 93),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3524,(zp true [55,59,62] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 51 2 (by decide)),(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),bk65.2.1.1.2.1.1⟩,⟨Z1158,(R (zp true [7,14,19] [] 0 0 (by decide)) u79 79),Z1158,Z1158⟩,⟨Z1964,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u79 79) u87 87),Z1964,Z1964⟩,⟨Z2809,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u93 93),Z2809,Z2809⟩⟩,⟨⟨Z354,(zp true [11,21] [16] 1 0 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),Z354⟩,⟨Z1318,(zp true [7,26,37] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨Z2092,(R (zp true [14,55,59] [] 0 0 (by decide)) u79 79),Z2092,Z2092⟩,⟨(R u126 Z2984 126),(zp true [26,37,62] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [21,47] [16] 1 0 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1460 u90 90),(zp true [11,19,26] [] 0 0 (by decide)),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 (R Z2312 u13 13) 45),(zp true [19,37,55] [] 0 0 (by decide)),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u128 Z3308 128),(zp true [31,55,59] [] 0 0 (by decide)),(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨Z1027,(zp true [31,47] [32] 0 1 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),Z1027⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [11,31,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2626,(zp true [21,37,47] [] 0 0 (by decide)),Z2626,Z2626⟩,⟨Z3572,(zp false [3,17,27] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z167,(zb 57 5 (by decide)),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u94 94),Z167⟩,⟨Z1206,(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),Z1206,Z1206⟩,⟨Z2018,(R (zp true [14,26,31] [] 0 0 (by decide)) u79 79),Z2018,Z2018⟩,⟨Z2847,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),Z2847,Z2847⟩⟩,⟨⟨(R u16 Z371 16),(zp true [11,59] [32] 0 1 (by decide)),(zp false [17,27,39] [] 0 0 (by decide)),(R u16 Z371 16)⟩,⟨Z1389,(zp true [7,31,38] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨(R Z2179 u10 10),(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),(R Z2179 u10 10),(R Z2179 u10 10)⟩,⟨Z3047,(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),Z3047,Z3047⟩⟩,⟨⟨Z922,(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z922⟩,⟨Z1524,(zp true [11,21,41] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk49.1.1.2.2.2.1,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,⟨Z3359,(zp true [35,41,62] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨Z1063,(zp true [37,38] [32] 0 1 (by decide)),(zp false [27,30,51] [] 0 0 (by decide)),Z1063⟩,⟨Z1784,(zp true [11,38,55] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2662,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u87 87) u90 90),Z2662,Z2662⟩,⟨Z3617,(zp false [3,20,39] [] 0 0 (by decide)),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 38 5 (by decide)),(zp false [3,30,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1107,(zp true [41,62] [32] 0 0 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z1107⟩,⟨Z1859,(R (zp true [14,19,37] [] 0 0 (by decide)) u79 79),Z1859,Z1859⟩,⟨bk113.2.2.1.2.2.1,(R (zp true [22,31,55] [] 0 0 (by decide)) u87 87),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z193,(zp true [7,11] [32] 0 1 (by decide)),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z193⟩,⟨Z1241,(zp true [7,21,38] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨Z2058,(R (zp true [14,31,41] [] 0 0 (by decide)) u79 79),Z2058,Z2058⟩,⟨(R u128 Z2877 128),(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [14,37] [32] 0 1 (by decide)) u79 79),(zp false [17,39,57] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1415,(zp true [7,38,62] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨Z2242,(zp true [19,26,41] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨bk45.2.2.2.2.2.2,(R (zp true [28,47,62] [] 0 0 (by decide)) u93 93),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z989,(zp true [26,41] [32] 0 1 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),Z989⟩,⟨Z1587,(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),Z1587,Z1587⟩,⟨bk49.1.2.1.2.2.1,(zp true [21,26,31] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3488,(zp true [38,47,55] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u74 bk65.1.2.2.1.2.2 74),(zb 47 1 (by decide)),(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),(R u74 bk65.1.2.2.1.2.2 74)⟩,⟨(R Z1143 u94 94),(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),(zp false [30,51,57] [] 0 0 (by decide)),(R Z1143 u94 94)⟩,⟨Z1886,(R (zp true [14,21,47] [] 0 0 (by decide)) u79 79),Z1886,Z1886⟩,⟨Z2779,(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),Z2779,Z2779⟩⟩,⟨⟨Z318,(zp true [7,41] [32] 0 1 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),Z318⟩,⟨Z1261,(R (R (zp true [7,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1261,Z1261⟩,⟨Z2080,(R (zp true [14,37,62] [] 0 0 (by decide)) u79 79),Z2080,Z2080⟩,⟨Z2946,(zp true [26,31,47] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z732 16),(zp true [19,47] [16] 1 0 (by decide)),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R u16 Z732 16)⟩,⟨Z1432,(R (R (zp true [11,14,28] [] 0 0 (by decide)) u79 79) u93 93),Z1432,Z1432⟩,⟨bk107.2.1.2.2.2.2,(zp true [19,31,47] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R u128 (R u126 Z3293 126) 128),(zp true [31,38,41] [] 0 0 (by decide)),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨Z1006,(R (zp true [28,62] [16] 1 0 (by decide)) u93 93),(zp false [23,39,51] [] 0 0 (by decide)),Z1006⟩,⟨(R u16 Z1633 16),(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2575,(zp true [21,31,41] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3540,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),Z3540,Z3540⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 53 2 (by decide)),(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),bk65.2.1.1.1.2.2⟩,⟨Z1162,(R (zp true [7,14,26] [] 0 0 (by decide)) u79 79),Z1162,Z1162⟩,⟨Z1969,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u79 79) u90 90),Z1969,Z1969⟩,⟨Z2827,(R (R (zp true [25,28,41] [] 0 0 (by decide)) u90 90) u93 93),Z2827,Z2827⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [11,28] [16] 1 0 (by decide)) u93 93),(zp false [17,23,27] [] 0 0 (by decide)),(R u16 Z358 16)⟩,⟨(R Z1330 u10 10),(zp true [7,26,59] [] 0 0 (by decide)),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2096,(zp true [19,21,26] [] 0 0 (by decide)),Z2096,Z2096⟩,⟨bk43.2.2.2.2.1.2,(zp true [26,41,55] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [21,62] [32] 0 1 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1464,(zp true [11,19,47] [] 0 0 (by decide)),Z1464,Z1464⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp true [19,38,59] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3318,(zp true [35,37,41] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z1031,(zp true [31,55] [32] 0 1 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z1031⟩,⟨Z1754,(zp true [11,35,38] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨Z2639,(zp true [21,38,59] [] 0 0 (by decide)),Z2639,Z2639⟩,⟨Z3579,(zp false [3,17,39] [] 0 0 (by decide)),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z175,(zb 59 2 (by decide)),(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),Z175⟩,⟨Z1211,(zp true [7,19,31] [] 0 0 (by decide)),Z1211,Z1211⟩,⟨Z2032,(R (zp true [14,26,47] [] 0 0 (by decide)) u79 79),Z2032,Z2032⟩,⟨Z2856,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),Z2856,Z2856⟩⟩,⟨⟨Z386,(R (zp true [14,19] [32] 0 1 (by decide)) u79 79),(zp false [17,27,57] [] 0 0 (by decide)),Z386⟩,⟨Z1393,(zp true [7,31,59] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨(R (R Z2202 u105 105) u110 110),(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),(R (R Z2202 u105 105) u110 110),(R (R Z2202 u105 105) u110 110)⟩,⟨(R Z3074 u64 64),(R (zp true [28,35,41] [] 0 0 (by decide)) u93 93),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z933 u90 90),(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),(zp false [20,30,54] [] 0 0 (by decide)),(R Z933 u90 90)⟩,⟨(R (R Z1545 u14 14) u62 62),(zp true [11,21,62] [] 0 0 (by decide)),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨bk113.1.1.1.2.2.2,(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3378,(zp true [35,55,59] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z1089 u69 69) u87 87) u93 93),(zp true [37,47] [32] 0 1 (by decide)),(zp false [27,33,39] [] 0 0 (by decide)),(R (R (R Z1089 u69 69) u87 87) u93 93)⟩,⟨bk107.1.1.2.2.1.2,(zp true [11,41,55] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2670,(R (R (zp true [22,25,38] [] 0 0 (by decide)) u87 87) u90 90),Z2670,Z2670⟩,⟨Z3633,(zp false [3,23,30] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 41 3 (by decide)),(zp false [3,33,53] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1111,(zp true [47,59] [16] 1 0 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z1111⟩,⟨Z1866,(R (zp true [14,19,55] [] 0 0 (by decide)) u79 79),Z1866,Z1866⟩,⟨Z2757,(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),Z2757,Z2757⟩⟩,⟨⟨Z263,(zp true [7,19] [32] 0 1 (by decide)),(zp false [6,23,39] [] 0 0 (by decide)),Z263⟩,⟨Z1245,(zp true [7,21,59] [] 0 0 (by decide)),Z1245,Z1245⟩,⟨Z2062,(R (zp true [14,31,62] [] 0 0 (by decide)) u79 79),Z2062,Z2062⟩,⟨Z2882,(R (zp true [25,55,59] [] 0 0 (by decide)) u90 90),Z2882,Z2882⟩⟩,⟨⟨Z565,(R (zp true [14,47] [16] 1 0 (by decide)) u79 79),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z565⟩,⟨Z1419,(zp true [7,41,62] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk43.2.1.2.1.1,(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(zp true [31,35,38] [] 0 0 (by decide)),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z993,(zp true [26,55] [32] 0 1 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z993⟩,⟨Z1591,(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),Z1591,Z1591⟩,⟨bk49.1.2.2.2.2.2,(zp true [21,26,47] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3496,(zp true [41,47,55] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 10 (by decide)),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk1.2.1.2.1.2.2⟩,⟨Z1149,(zp true [7,11,35] [] 0 0 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),Z1149⟩,⟨bk45.1.1.2.2.1,(R (R (R (zp true [14,22,25] [] 0 0 (by decide)) u79 79) u87 87) u90 90),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2790,(R (zp true [25,26,35] [] 0 0 (by decide)) u90 90),Z2790,Z2790⟩⟩,⟨⟨Z323,(zp true [7,47] [32] 0 1 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),Z323⟩,⟨(R (R (R Z1305 u73 73) u90 90) u93 93),(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),(R (R (R Z1305 u73 73) u90 90) u93 93),(R (R (R Z1305 u73 73) u90 90) u93 93)⟩,⟨Z2084,(R (zp true [14,38,62] [] 0 0 (by decide)) u79 79),Z2084,Z2084⟩,⟨Z2961,(zp true [26,35,37] [] 0 0 (by decide)),Z2961,Z2961⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [21,22] [32] 0 1 (by decide)) u87 87),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R u16 Z784 16)⟩,⟨Z1446,(R (zp true [11,14,38] [] 0 0 (by decide)) u79 79),Z1446,Z1446⟩,⟨bk107.2.2.1.1.1,(zp true [19,35,37] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R u128 Z3299 128),(zp true [31,38,62] [] 0 0 (by decide)),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨Z1016,(zp true [31,35] [32] 0 1 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),Z1016⟩,⟨(R u16 Z1642 16),(R (zp true [11,28,55] [] 0 0 (by decide)) u93 93),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.2.1.2.1.2.2,(zp true [21,31,62] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3546,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z159,(zb 55 0 (by decide)),(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z159⟩,⟨Z1166,(R (zp true [7,14,37] [] 0 0 (by decide)) u79 79),Z1166,Z1166⟩,⟨(R (R Z1992 u70 70) u101 101),(R (R (zp true [14,25,37] [] 0 0 (by decide)) u79 79) u90 90),(R (R Z1992 u70 70) u101 101),(R (R Z1992 u70 70) u101 101)⟩,⟨(R Z2836 u87 87),(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z363,(zp true [11,35] [32] 0 1 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),Z363⟩,⟨Z1362,(R (zp true [7,28,37] [] 0 0 (by decide)) u93 93),Z1362,Z1362⟩,⟨Z2100,(zp true [19,21,37] [] 0 0 (by decide)),Z2100,Z2100⟩,⟨bk107.2.2.2.2.1.2,(zp true [26,47,62] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z883,(R (zp true [22,31] [16] 1 0 (by decide)) u87 87),(zp false [20,27,30] [] 0 0 (by decide)),Z883⟩,⟨Z1471,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z1471,Z1471⟩,⟨Z2435,(zp true [19,41,62] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3328,(zp true [35,37,62] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨Z1036,(zp true [31,62] [32] 0 1 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z1036⟩,⟨Z1770,(zp true [11,35,59] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨Z2647,(zp true [21,41,59] [] 0 0 (by decide)),Z2647,Z2647⟩,⟨Z3598,(zp false [3,18,27] [] 0 0 (by decide)),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z179,(zb 59 5 (by decide)),(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),Z179⟩,⟨Z1217,(zp true [7,19,41] [] 0 0 (by decide)),Z1217,Z1217⟩,⟨(R (R Z2046 u101 101) u111 111),(R (R (zp true [14,28,31] [] 0 0 (by decide)) u79 79) u93 93),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨(R Z2864 u64 64),(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R (zp true [14,22] [32] 0 1 (by decide)) u79 79) u87 87),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R (R Z401 u70 70) u80 80)⟩,⟨Z1398,(zp true [7,35,41] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp true [19,25,28] [] 0 0 (by decide)) u90 90) u93 93),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z3078 u64 64),(R (zp true [28,35,62] [] 0 0 (by decide)) u93 93),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z958,(R (zp true [25,37] [32] 0 1 (by decide)) u90 90),(zp false [20,51,53] [] 0 0 (by decide)),Z958⟩,⟨Z1575,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),Z1575,Z1575⟩,⟨bk113.1.1.2.2.1,(R (zp true [21,22,55] [] 0 0 (by decide)) u87 87),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3388,(zp true [37,41,47] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨Z1095,(zp true [37,62] [32] 0 1 (by decide)),(zp false [27,39,54] [] 0 0 (by decide)),Z1095⟩,⟨bk107.1.2.1.1.1,(zp true [11,47,59] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2675,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u87 87) u90 90),Z2675,Z2675⟩,⟨Z3652,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zb 42 2 (by decide)),(zp false [3,39,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1115,(zp true [55,59] [16] 1 0 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z1115⟩,⟨Z1874,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u79 79) u90 90),Z1874,Z1874⟩,⟨(R u126 Z2768 126),(R (zp true [22,37,47] [] 0 0 (by decide)) u87 87),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z271 u14 14),(R (zp true [7,28] [16] 1 0 (by decide)) u93 93),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R Z271 u14 14)⟩,⟨(R Z1249 u87 87),(R (R (zp true [7,22,28] [] 0 0 (by decide)) u87 87) u93 93),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2066,(R (zp true [14,35,47] [] 0 0 (by decide)) u79 79),Z2066,Z2066⟩,⟨(R u128 Z2886 128),(R (zp true [26,28,37] [] 0 0 (by decide)) u93 93),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u74 Z593 74),(R (zp true [14,59] [16] 1 0 (by decide)) u79 79),(zp false [18,23,30] [] 0 0 (by decide)),(R u74 Z593 74)⟩,⟨Z1424,(zp true [7,55,59] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨bk43.2.1.1.2.2.2,(R (zp true [19,28,47] [] 0 0 (by decide)) u93 93),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R Z3235 u64 64),(zp true [31,35,59] [] 0 0 (by decide)),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z997,(R (zp true [28,31] [32] 0 1 (by decide)) u93 93),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z997⟩,⟨(R (R Z1620 u87 87) u93 93),(zp true [11,26,38] [] 0 0 (by decide)),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨bk113.1.2.2.1.2.1,(R (zp true [21,28,35] [] 0 0 (by decide)) u93 93),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3505,(zp true [41,55,62] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 48 4 (by decide)),(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk65.2.1.2.1.2.2⟩,⟨Z1153,(zp true [7,11,47] [] 0 0 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),Z1153⟩,⟨Z1949,(R (R (zp true [14,22,35] [] 0 0 (by decide)) u79 79) u87 87),Z1949,Z1949⟩,⟨Z2796,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z2796,Z2796⟩⟩,⟨⟨(R (R Z349 u69 69) u87 87),(zp true [7,62] [16] 1 0 (by decide)),(zp false [17,20,24] [] 0 0 (by decide)),(R (R Z349 u69 69) u87 87)⟩,⟨Z1311,(R (zp true [7,25,59] [] 0 0 (by decide)) u90 90),Z1311,Z1311⟩,⟨Z2088,(R (zp true [14,41,62] [] 0 0 (by decide)) u79 79),Z2088,Z2088⟩,⟨(R Z2972 u62 62),(zp true [26,35,62] [] 0 0 (by decide)),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u16 Z794 16),(zp true [21,31] [16] 1 0 (by decide)),(zp false [18,30,54] [] 0 0 (by decide)),(R u16 Z794 16)⟩,⟨Z1456,(R (zp true [11,14,59] [] 0 0 (by decide)) u79 79),Z1456,Z1456⟩,⟨bk45.2.1.1.1.1,(zp true [19,35,59] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R u128 (R u126 Z3304 126) 128),(zp true [31,41,62] [] 0 0 (by decide)),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z1020,(zp true [31,38] [32] 0 1 (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),Z1020⟩,⟨(R u128 Z1660 128),(zp true [11,31,37] [] 0 0 (by decide)),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨bk113.2.1.1.2.1,(zp true [21,35,55] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3563,(zp false [3,6,39] [] 0 0 (by decide)),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z163,(m.conC 9 (by decide)),(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),Z163⟩,⟨Z1173,(R (zp true [7,14,55] [] 0 0 (by decide)) u79 79),Z1173,Z1173⟩,⟨Z1996,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u79 79) u90 90),Z1996,Z1996⟩,⟨Z2841,(R (zp true [25,31,55] [] 0 0 (by decide)) u90 90),Z2841,Z2841⟩⟩,⟨⟨(R u16 Z367 16),(zp true [11,47] [32] 0 1 (by decide)),(zp false [17,24,54] [] 0 0 (by decide)),(R u16 Z367 16)⟩,⟨Z1383,(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),Z1383,Z1383⟩,⟨Z2155,(zp true [19,21,55] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.1.2.2.2,(R (zp true [28,31,37] [] 0 0 (by decide)) u93 93),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z905,(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z905⟩,⟨(R Z1490 u13 13),(zp true [11,21,31] [] 0 0 (by decide)),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨bk49.1.1.1.1.2.2,(zp true [19,55,59] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3351,(zp true [35,38,59] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨Z1041,(zp true [35,47] [16] 1 0 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z1041⟩,⟨Z1779,(zp true [11,37,55] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨Z2652,(zp true [21,47,62] [] 0 0 (by decide)),Z2652,Z2652⟩,⟨Z3613,(zp false [3,18,51] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z185,(zb 62 0 (by decide)),(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z185⟩,⟨Z1222,(zp true [7,19,62] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨Z2050,(R (R (zp true [14,28,41] [] 0 0 (by decide)) u79 79) u93 93),Z2050,Z2050⟩,⟨(R u128 Z2868 128),(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R (R Z429 u10 10) u13 13),(R (zp true [14,26] [32] 0 1 (by decide)) u79 79),(zp false [17,30,39] [] 0 0 (by decide)),(R (R Z429 u10 10) u13 13)⟩,⟨Z1407,(zp true [7,37,38] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨(R u43 Z2225 43),(R (zp true [19,25,38] [] 0 0 (by decide)) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 Z3085 128),(R (zp true [28,37,55] [] 0 0 (by decide)) u93 93),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z970,(R (zp true [25,55] [16] 1 0 (by decide)) u90 90),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z970⟩,⟨Z1579,(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),Z1579,Z1579⟩,⟨bk113.1.1.2.2.2.2,(R (zp true [21,25,31] [] 0 0 (by decide)) u90 90),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3437,(zp true [37,47,55] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨Z1099,(zp true [38,59] [32] 0 1 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),Z1099⟩,⟨Z1841,(zp true [11,59,62] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨Z2679,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u93 93),Z2679,Z2679⟩,⟨Z3658,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 38 2 (by decide)),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.1⟩,⟨Z1104,(zp true [41,59] [16] 1 0 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z1104⟩,⟨Z1853,(R (R (zp true [14,19,28] [] 0 0 (by decide)) u79 79) u93 93),Z1853,Z1853⟩,⟨bk49.2.2.1.2.1,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z190,(zb 62 4 (by decide)),(zp false [6,17,30] [] 0 0 (by decide)),Z190⟩,⟨Z1238,(zp true [7,21,31] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨Z2055,(R (zp true [14,31,35] [] 0 0 (by decide)) u79 79),Z2055,Z2055⟩,⟨(R u128 Z2874 128),(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z512,(R (zp true [14,35] [16] 1 0 (by decide)) u79 79),(zp false [17,33,51] [] 0 0 (by decide)),Z512⟩,⟨Z1412,(zp true [7,37,62] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u128 Z3095 128),(R (zp true [28,41,62] [] 0 0 (by decide)) u93 93),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R Z985 u87 87),(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),(zp false [23,27,30] [] 0 0 (by decide)),(R Z985 u87 87)⟩,⟨Z1584,(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),Z1584,Z1584⟩,⟨Z2522,(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),Z2522,Z2522⟩,⟨Z3464,(zp true [37,59,62] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u74 bk65.1.2.1.2.2.1 74),(zb 44 4 (by decide)),(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),(R u74 bk65.1.2.1.2.2.1 74)⟩,⟨Z1128,(zp true [7,11,19] [] 0 0 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),Z1128⟩,⟨Z1882,(R (zp true [14,21,37] [] 0 0 (by decide)) u79 79),Z1882,Z1882⟩,⟨Z2776,(R (zp true [22,47,55] [] 0 0 (by decide)) u87 87),Z2776,Z2776⟩⟩,⟨⟨Z309,(zp true [7,37] [32] 0 1 (by decide)),(zp false [6,33,39] [] 0 0 (by decide)),Z309⟩,⟨Z1255,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),Z1255,Z1255⟩,⟨Z2076,(R (zp true [14,37,47] [] 0 0 (by decide)) u79 79),Z2076,Z2076⟩,⟨bk113.2.2.2.1.2.1,(zp true [26,31,37] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u74 Z607 74),(zp true [19,21] [32] 0 1 (by decide)),(zp false [18,27,30] [] 0 0 (by decide)),(R u74 Z607 74)⟩,⟨Z1429,(R (R (zp true [11,14,22] [] 0 0 (by decide)) u79 79) u87 87),Z1429,Z1429⟩,⟨bk107.2.1.2.2.1.1,(zp true [19,31,37] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R (R Z3263 u111 111) u125 125),(zp true [31,37,55] [] 0 0 (by decide)),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z1003,(R (zp true [28,55] [32] 0 1 (by decide)) u93 93),(zp false [23,30,53] [] 0 0 (by decide)),Z1003⟩,⟨Z1625,(zp true [11,26,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.2.1.1.1.1,(zp true [21,31,35] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3525,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z3525,Z3525⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 51 4 (by decide)),(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),bk65.2.1.1.2.1.2⟩,⟨Z1159,(R (zp true [7,14,21] [] 0 0 (by decide)) u79 79),Z1159,Z1159⟩,⟨Z1965,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u79 79) u87 87),Z1965,Z1965⟩,⟨Z2810,(R (R (zp true [25,28,35] [] 0 0 (by decide)) u90 90) u93 93),Z2810,Z2810⟩⟩,⟨⟨(R u16 Z355 16),(zp true [11,21] [32] 0 1 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),(R u16 Z355 16)⟩,⟨Z1320,(zp true [7,26,41] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨Z2093,(R (zp true [14,55,62] [] 0 0 (by decide)) u79 79),Z2093,Z2093⟩,⟨(R u126 Z2989 126),(zp true [26,38,41] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [21,47] [32] 0 1 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1461 u90 90),(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨bk45.2.2.1.1.2.1,(zp true [19,37,59] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u128 Z3309 128),(zp true [31,55,62] [] 0 0 (by decide)),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨Z1028,(zp true [31,55] [16] 0 0 (by decide)),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z1028⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [11,31,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2628,(zp true [21,37,55] [] 0 0 (by decide)),Z2628,Z2628⟩,⟨Z3574,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z172,(m.conC 2 (by decide)),(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),Z172⟩,⟨Z1208,(R (zp true [7,19,25] [] 0 0 (by decide)) u90 90),Z1208,Z1208⟩,⟨Z2020,(R (zp true [14,26,35] [] 0 0 (by decide)) u79 79),Z2020,Z2020⟩,⟨Z2850,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),Z2850,Z2850⟩⟩,⟨⟨Z372,(zp true [11,62] [16] 1 0 (by decide)),(zp false [17,27,51] [] 0 0 (by decide)),Z372⟩,⟨Z1390,(zp true [7,31,41] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨(R u74 Z2196 74),(R (zp true [19,22,37] [] 0 0 (by decide)) u87 87),(R u74 Z2196 74),(R u74 Z2196 74)⟩,⟨Z3052,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),Z3052,Z3052⟩⟩,⟨⟨(R Z930 u90 90),(R (zp true [25,26] [32] 0 1 (by decide)) u90 90),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R Z930 u90 90)⟩,⟨Z1530,(zp true [11,21,47] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨(R u49 Z2505 49),(R (R (zp true [21,22,28] [] 0 0 (by decide)) u87 87) u93 93),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3372,(zp true [35,47,55] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨Z1064,(zp true [37,41] [16] 1 0 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),Z1064⟩,⟨bk43.1.1.2.1.2.2,(zp true [11,38,59] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2664,(R (R (R (zp true [22,25,28] [] 0 0 (by decide)) u87 87) u90 90) u93 93),Z2664,Z2664⟩,⟨Z3619,(zp false [3,20,51] [] 0 0 (by decide)),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 39 1 (by decide)),(zp false [3,30,53] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1108,(zp true [41,62] [32] 0 1 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z1108⟩,⟨Z1862,(R (zp true [14,19,38] [] 0 0 (by decide)) u79 79),Z1862,Z1862⟩,⟨Z2734,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z2734,Z2734⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [7,14] [16] 1 0 (by decide)) u79 79),(zp false [6,20,51] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1242,(zp true [7,21,41] [] 0 0 (by decide)),Z1242,Z1242⟩,⟨Z2059,(R (zp true [14,31,47] [] 0 0 (by decide)) u79 79),Z2059,Z2059⟩,⟨Z2879,(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),Z2879,Z2879⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [14,38] [32] 0 1 (by decide)) u79 79),(zp false [17,51,53] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨Z1416,(zp true [7,41,47] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk43.2.1.2.1.2.2,(zp true [19,26,47] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk45.2.2.2.2.2.1,(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨Z990,(zp true [26,47] [16] 1 0 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),Z990⟩,⟨Z1588,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1588,Z1588⟩,⟨bk49.1.2.1.2.1,(zp true [21,26,35] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3489,(zp true [38,47,59] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u74 bk65.1.2.2.2.1.1 74),(zb 47 2 (by decide)),(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),(R u74 bk65.1.2.2.2.1.1 74)⟩,⟨(R (R Z1145 u70 70) u94 94),(zp true [7,11,26] [] 0 0 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1887,(R (zp true [14,21,55] [] 0 0 (by decide)) u79 79),Z1887,Z1887⟩,⟨(R u126 Z2780 126),(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z320,(zp true [7,47] [16] 0 0 (by decide)),(zp false [17,18,27] [] 0 0 (by decide)),Z320⟩,⟨Z1276,(R (zp true [7,25,31] [] 0 0 (by decide)) u90 90),Z1276,Z1276⟩,⟨Z2081,(R (zp true [14,38,47] [] 0 0 (by decide)) u79 79),Z2081,Z2081⟩,⟨Z2949,(zp true [26,31,55] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨(R Z750 u13 13),(zp true [19,47] [32] 0 1 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R Z750 u13 13)⟩,⟨Z1433,(R (zp true [11,14,31] [] 0 0 (by decide)) u79 79),Z1433,Z1433⟩,⟨bk107.2.1.2.2.1.2,(zp true [19,31,55] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u128 (R u126 Z3294 126) 128),(zp true [31,38,47] [] 0 0 (by decide)),(R u128 (R u126 Z3294 126) 128),(R u128 (R u126 Z3294 126) 128)⟩⟩,⟨⟨Z1007,(zp true [31,35] [16] 0 0 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),Z1007⟩,⟨Z1636,(R (zp true [11,28,38] [] 0 0 (by decide)) u93 93),Z1636,Z1636⟩,⟨bk49.2.1.2.1.2.1,(zp true [21,31,47] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3542,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z139,(zb 53 4 (by decide)),(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z139⟩,⟨Z1163,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u79 79) u93 93),Z1163,Z1163⟩,⟨Z1981,(R (R (R (zp true [14,25,28] [] 0 0 (by decide)) u79 79) u90 90) u93 93),Z1981,Z1981⟩,⟨Z2830,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u90 90) u93 93),Z2830,Z2830⟩⟩,⟨⟨Z359,(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z359⟩,⟨(R Z1331 u10 10),(zp true [7,26,62] [] 0 0 (by decide)),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2097,(R (zp true [19,21,28] [] 0 0 (by decide)) u93 93),Z2097,Z2097⟩,⟨bk43.2.2.2.1.2.1,(zp true [26,41,62] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [22,25] [16] 1 0 (by decide)) u87 87) u90 90),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1465 u90 90),(zp true [11,19,55] [] 0 0 (by decide)),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [19,41,47] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3320,(zp true [35,37,47] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z1032,(zp true [31,59] [16] 1 0 (by decide)),(zp false [24,30,39] [] 0 0 (by decide)),Z1032⟩,⟨Z1755,(zp true [11,35,41] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨Z2642,(zp true [21,38,62] [] 0 0 (by decide)),Z2642,Z2642⟩,⟨Z3589,(zp false [3,17,51] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z176,(m.conC 8 (by decide)),(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),Z176⟩,⟨Z1212,(zp true [7,19,35] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z2041,(R (zp true [14,26,55] [] 0 0 (by decide)) u79 79),Z2041,Z2041⟩,⟨Z2859,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),Z2859,Z2859⟩⟩,⟨⟨Z389,(R (zp true [14,21] [16] 1 0 (by decide)) u79 79),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z389⟩,⟨Z1394,(zp true [7,31,62] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [19,22,55] [] 0 0 (by decide)) u87 87),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R Z3075 u64 64),(R (zp true [28,35,47] [] 0 0 (by decide)) u93 93),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [25,35] [16] 1 0 (by decide)) u90 90),(zp false [20,30,57] [] 0 0 (by decide)),(R Z934 u90 90)⟩,⟨Z1572,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1572,Z1572⟩,⟨bk113.1.1.1.1.2.2,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3382,(zp true [35,55,62] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨(R (R Z1091 u69 69) u87 87),(zp true [37,55] [32] 0 1 (by decide)),(zp false [27,33,51] [] 0 0 (by decide)),(R (R Z1091 u69 69) u87 87)⟩,⟨bk107.1.1.2.2.1.1,(zp true [11,41,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2671,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u87 87) u90 90),Z2671,Z2671⟩,⟨Z3635,(zp false [3,23,39] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),(zb 41 4 (by decide)),(zp false [3,39,51] [] 0 0 (by decide)),(R (R (R u65 Z34 65) u69 69) u73 73)⟩,⟨Z1112,(zp true [47,59] [32] 0 1 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z1112⟩,⟨Z1867,(R (zp true [14,19,59] [] 0 0 (by decide)) u79 79),Z1867,Z1867⟩,⟨(R Z2758 u62 62),(R (zp true [22,35,55] [] 0 0 (by decide)) u87 87),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R Z268 u14 14),(R (zp true [7,25] [16] 1 0 (by decide)) u90 90),(zp false [6,24,30] [] 0 0 (by decide)),(R Z268 u14 14)⟩,⟨Z1246,(zp true [7,21,62] [] 0 0 (by decide)),Z1246,Z1246⟩,⟨Z2063,(R (zp true [14,35,37] [] 0 0 (by decide)) u79 79),Z2063,Z2063⟩,⟨(R u128 Z2883 128),(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u16 Z570 16),(R (zp true [14,47] [32] 0 1 (by decide)) u79 79),(zp false [18,20,30] [] 0 0 (by decide)),(R u16 Z570 16)⟩,⟨Z1420,(zp true [7,47,55] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [19,28,35] [] 0 0 (by decide)) u93 93),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3211,(zp true [31,35,41] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z994,(zp true [26,59] [32] 0 1 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z994⟩,⟨Z1592,(R (zp true [11,25,62] [] 0 0 (by decide)) u90 90),Z1592,Z1592⟩,⟨bk49.1.2.2.2.2.1,(zp true [21,26,59] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3498,(zp true [41,47,59] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 47 5 (by decide)),(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),bk1.2.1.2.1.1⟩,⟨Z1150,(zp true [7,11,37] [] 0 0 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),Z1150⟩,⟨bk45.1.1.2.2.2.2,(R (R (zp true [14,22,26] [] 0 0 (by decide)) u79 79) u87 87),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2792,(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),Z2792,Z2792⟩⟩,⟨⟨Z333,(zp true [7,55] [32] 0 1 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),Z333⟩,⟨(R (R Z1306 u73 73) u93 93),(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),(R (R Z1306 u73 73) u93 93),(R (R Z1306 u73 73) u93 93)⟩,⟨Z2085,(R (zp true [14,41,47] [] 0 0 (by decide)) u79 79),Z2085,Z2085⟩,⟨Z2962,(zp true [26,35,41] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R u16 Z785 16),(R (zp true [21,25] [32] 0 1 (by decide)) u90 90),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R u16 Z785 16)⟩,⟨Z1447,(R (zp true [11,14,41] [] 0 0 (by decide)) u79 79),Z1447,Z1447⟩,⟨bk45.1.2.2.2.2.2,(zp true [19,35,38] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨(R u128 (R u126 Z3301 126) 128),(zp true [31,41,47] [] 0 0 (by decide)),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z1017,(zp true [31,37] [16] 1 0 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),Z1017⟩,⟨(R Z1647 u64 64),(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨bk113.2.1.2.2.1,(zp true [21,35,37] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3547,(zp false [3,6,23] [] 0 0 (by decide)),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z160,(zb 55 1 (by decide)),(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),Z160⟩,⟨Z1167,(R (zp true [7,14,38] [] 0 0 (by decide)) u79 79),Z1167,Z1167⟩,⟨(R (R (R Z1993 u70 70) u101 101) u110 110),(R (R (zp true [14,25,38] [] 0 0 (by decide)) u79 79) u90 90),(R (R (R Z1993 u70 70) u101 101) u110 110),(R (R (R Z1993 u70 70) u101 101) u110 110)⟩,⟨(R Z2837 u87 87),(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u16 Z364 16),(zp true [11,37] [32] 0 1 (by decide)),(zp false [17,24,27] [] 0 0 (by decide)),(R u16 Z364 16)⟩,⟨Z1371,(R (zp true [7,28,41] [] 0 0 (by decide)) u93 93),Z1371,Z1371⟩,⟨Z2101,(zp true [19,21,38] [] 0 0 (by decide)),Z2101,Z2101⟩,⟨bk107.2.2.2.1.2.2,(zp true [26,55,59] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z894,(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),(zp false [20,27,39] [] 0 0 (by decide)),Z894⟩,⟨Z1477,(R (zp true [11,21,25] [] 0 0 (by decide)) u90 90),Z1477,Z1477⟩,⟨(R Z2456 u64 64),(zp true [19,47,55] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3335,(zp true [35,38,41] [] 0 0 (by decide)),Z3335,Z3335⟩⟩,⟨⟨Z1038,(zp true [35,37] [32] 0 1 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z1038⟩,⟨Z1771,(zp true [11,35,62] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨Z2648,(zp true [21,41,62] [] 0 0 (by decide)),Z2648,Z2648⟩,⟨Z3601,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z180,(m.conC 0 (by decide)),(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),Z180⟩,⟨Z1219,(zp true [7,19,47] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨(R Z2047 u111 111),(R (R (zp true [14,28,35] [] 0 0 (by decide)) u79 79) u93 93),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2865 u64 64),(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z402 u70 70),(R (R (zp true [14,25] [16] 1 0 (by decide)) u79 79) u90 90),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R Z402 u70 70)⟩,⟨Z1399,(zp true [7,35,47] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u128 Z3079 128),(R (zp true [28,37,38] [] 0 0 (by decide)) u93 93),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z959,(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),(zp false [20,51,54] [] 0 0 (by decide)),Z959⟩,⟨Z1576,(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),Z1576,Z1576⟩,⟨bk113.1.1.2.1.2.1,(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3401,(zp true [37,41,55] [] 0 0 (by decide)),Z3401,Z3401⟩⟩,⟨⟨Z1096,(zp true [38,41] [32] 0 1 (by decide)),(zp false [27,39,57] [] 0 0 (by decide)),Z1096⟩,⟨Z1833,(zp true [11,47,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2676,(R (R (zp true [22,26,28] [] 0 0 (by decide)) u87 87) u93 93),Z2676,Z2676⟩,⟨Z3653,(zp false [3,27,33] [] 0 0 (by decide)),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(zb 42 3 (by decide)),(zp false [3,51,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1117,(zp true [55,59] [32] 0 1 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z1117⟩,⟨Z1875,(R (zp true [14,21,26] [] 0 0 (by decide)) u79 79),Z1875,Z1875⟩,⟨(R u126 Z2769 126),(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z272 u14 14),(R (zp true [7,28] [32] 0 1 (by decide)) u93 93),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R Z272 u14 14)⟩,⟨(R Z1250 u87 87),(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2067,(R (zp true [14,35,55] [] 0 0 (by decide)) u79 79),Z2067,Z2067⟩,⟨Z2889,(R (zp true [26,28,41] [] 0 0 (by decide)) u93 93),Z2889,Z2889⟩⟩,⟨⟨(R u74 Z594 74),(R (zp true [14,59] [32] 0 1 (by decide)) u79 79),(zp false [18,23,51] [] 0 0 (by decide)),(R u74 Z594 74)⟩,⟨Z1425,(zp true [7,55,62] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [19,28,55] [] 0 0 (by decide)) u93 93),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R Z3236 u64 64),(zp true [31,35,62] [] 0 0 (by decide)),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z998,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z998⟩,⟨(R (R Z1621 u79 79) u93 93),(zp true [11,26,41] [] 0 0 (by decide)),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨bk113.1.2.1.2.2.2,(R (zp true [21,28,41] [] 0 0 (by decide)) u93 93),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3506,(zp true [47,55,59] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 48 5 (by decide)),(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),bk65.2.1.1.2.2.2⟩,⟨Z1154,(zp true [7,11,55] [] 0 0 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),Z1154⟩,⟨Z1956,(R (R (zp true [14,22,37] [] 0 0 (by decide)) u79 79) u87 87),Z1956,Z1956⟩,⟨Z2797,(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z350 u69 69) u79 79) u87 87),(zp true [7,62] [32] 0 1 (by decide)),(zp false [17,20,27] [] 0 0 (by decide)),(R (R (R Z350 u69 69) u79 79) u87 87)⟩,⟨Z1312,(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),Z1312,Z1312⟩,⟨Z2089,(R (zp true [14,47,55] [] 0 0 (by decide)) u79 79),Z2089,Z2089⟩,⟨(R u126 Z2973 126),(zp true [26,37,41] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u16 Z795 16),(zp true [21,31] [32] 0 1 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),(R u16 Z795 16)⟩,⟨Z1457,(R (zp true [11,14,62] [] 0 0 (by decide)) u79 79),Z1457,Z1457⟩,⟨bk45.1.2.2.1.1,(zp true [19,35,62] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u128 (R u126 Z3305 126) 128),(zp true [31,47,55] [] 0 0 (by decide)),(R u128 (R u126 Z3305 126) 128),(R u128 (R u126 Z3305 126) 128)⟩⟩,⟨⟨Z1021,(zp true [31,41] [16] 1 0 (by decide)),(zp false [24,27,30] [] 0 0 (by decide)),Z1021⟩,⟨(R u128 Z1669 128),(zp true [11,31,38] [] 0 0 (by decide)),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨bk113.2.1.1.1.2.2,(zp true [21,35,59] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3564,(zp false [3,6,54] [] 0 0 (by decide)),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z164,(zb 55 4 (by decide)),(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),Z164⟩,⟨Z1201,(R (zp true [7,14,59] [] 0 0 (by decide)) u79 79),Z1201,Z1201⟩,⟨Z2003,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u79 79) u90 90),Z2003,Z2003⟩,⟨Z2843,(R (zp true [25,31,59] [] 0 0 (by decide)) u90 90),Z2843,Z2843⟩⟩,⟨⟨(R u16 Z368 16),(zp true [11,55] [16] 1 0 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),(R u16 Z368 16)⟩,⟨Z1385,(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),Z1385,Z1385⟩,⟨Z2176,(zp true [19,21,59] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk107.2.2.2.2.2.2,(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z906,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z906⟩,⟨(R Z1492 u13 13),(zp true [11,21,35] [] 0 0 (by decide)),(R Z1492 u13 13),(R Z1492 u13 13)⟩,⟨bk49.1.1.1.2.1,(zp true [19,55,62] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3352,(zp true [35,38,62] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨Z1042,(zp true [35,47] [32] 0 1 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z1042⟩,⟨Z1780,(zp true [11,37,59] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨Z2653,(zp true [21,55,59] [] 0 0 (by decide)),Z2653,Z2653⟩,⟨Z3614,(zp false [3,18,54] [] 0 0 (by decide)),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z186,(m.conC 6 (by decide)),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),Z186⟩,⟨Z1223,(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),Z1223,Z1223⟩,⟨Z2051,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u79 79) u93 93),Z2051,Z2051⟩,⟨Z2869,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),Z2869,Z2869⟩⟩,⟨⟨(R u78 (R u74 Z496 74) 78),(R (R (zp true [14,28] [16] 1 0 (by decide)) u79 79) u93 93),(zp false [17,30,51] [] 0 0 (by decide)),(R u78 (R u74 Z496 74) 78)⟩,⟨Z1408,(zp true [7,37,41] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3087,(R (zp true [28,37,62] [] 0 0 (by decide)) u93 93),Z3087,Z3087⟩⟩,⟨⟨Z971,(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),(zp false [23,24,30] [] 0 0 (by decide)),Z971⟩,⟨Z1580,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z1580,Z1580⟩,⟨bk113.1.1.2.2.2.1,(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3439,(zp true [37,47,59] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨Z1100,(zp true [41,47] [16] 1 0 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z1100⟩,⟨Z1844,(R (zp true [14,19,21] [] 0 0 (by decide)) u79 79),Z1844,Z1844⟩,⟨Z2680,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u87 87) u93 93),Z2680,Z2680⟩,⟨Z3672,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 38 3 (by decide)),(zp false [3,30,33] [] 0 0 (by decide)),bk1.1.1.2.1.1⟩,⟨Z1105,(zp true [41,59] [32] 0 1 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z1105⟩,⟨Z1856,(R (zp true [14,19,31] [] 0 0 (by decide)) u79 79),Z1856,Z1856⟩,⟨bk113.2.2.1.2.1,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z191,(zb 62 5 (by decide)),(zp false [6,17,54] [] 0 0 (by decide)),Z191⟩,⟨Z1239,(zp true [7,21,35] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨Z2056,(R (zp true [14,31,37] [] 0 0 (by decide)) u79 79),Z2056,Z2056⟩,⟨(R u128 Z2875 128),(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [14,35] [32] 0 1 (by decide)) u79 79),(zp false [17,39,51] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨Z1413,(zp true [7,38,41] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u128 Z3096 128),(R (zp true [28,47,55] [] 0 0 (by decide)) u93 93),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z986,(zp true [26,31] [16] 1 0 (by decide)),(zp false [23,27,33] [] 0 0 (by decide)),Z986⟩,⟨Z1585,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z1585,Z1585⟩,⟨bk49.1.2.1.2.2.2,(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3465,(zp true [38,41,47] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 4 (by decide)),(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),bk65.1.2.1.1.2.2⟩,⟨Z1134,(zp true [7,11,21] [] 0 0 (by decide)),(zp false [30,39,54] [] 0 0 (by decide)),Z1134⟩,⟨Z1884,(R (zp true [14,21,38] [] 0 0 (by decide)) u79 79),Z1884,Z1884⟩,⟨(R u126 Z2777 126),(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z310,(zp true [7,38] [32] 0 1 (by decide)),(zp false [6,39,51] [] 0 0 (by decide)),Z310⟩,⟨Z1258,(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),Z1258,Z1258⟩,⟨Z2077,(R (zp true [14,37,55] [] 0 0 (by decide)) u79 79),Z2077,Z2077⟩,⟨bk113.2.2.2.2.1.2,(zp true [26,31,38] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z616 u80 80),(R (zp true [19,25] [32] 0 1 (by decide)) u90 90),(zp false [18,27,39] [] 0 0 (by decide)),(R Z616 u80 80)⟩,⟨Z1430,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u79 79) u90 90),Z1430,Z1430⟩,⟨bk107.2.1.2.1.1,(zp true [19,31,38] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u128 (R u126 Z3291 126) 128),(zp true [31,37,59] [] 0 0 (by decide)),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨Z1004,(R (zp true [28,59] [16] 1 0 (by decide)) u93 93),(zp false [23,30,54] [] 0 0 (by decide)),Z1004⟩,⟨(R u16 Z1628 16),(R (zp true [11,28,31] [] 0 0 (by decide)) u93 93),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.2.2.2.2.2,(zp true [21,31,37] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3528,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z3528,Z3528⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 51 5 (by decide)),(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk65.2.1.1.2.2.1⟩,⟨Z1160,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u79 79) u87 87),Z1160,Z1160⟩,⟨Z1966,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u79 79) u87 87),Z1966,Z1966⟩,⟨Z2816,(R (R (zp true [25,28,37] [] 0 0 (by decide)) u90 90) u93 93),Z2816,Z2816⟩⟩,⟨⟨Z356,(R (zp true [11,25] [16] 1 0 (by decide)) u90 90),(zp false [17,20,53] [] 0 0 (by decide)),Z356⟩,⟨Z1322,(zp true [7,26,47] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨Z2094,(R (zp true [14,59,62] [] 0 0 (by decide)) u79 79),Z2094,Z2094⟩,⟨(R Z2996 u90 90),(zp true [26,38,47] [] 0 0 (by decide)),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [21,55] [32] 0 1 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1462 u90 90),(zp true [11,19,31] [] 0 0 (by decide)),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨bk45.2.2.1.1.1,(zp true [19,37,62] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u128 Z3315 128),(zp true [31,59,62] [] 0 0 (by decide)),(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩,⟨⟨Z1029,(zp true [31,55] [16] 1 0 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z1029⟩,⟨Z1731,(zp true [11,31,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨Z2633,(zp true [21,37,59] [] 0 0 (by decide)),Z2633,Z2633⟩,⟨Z3575,(zp false [3,17,30] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z173,(zb 59 0 (by decide)),(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z173⟩,⟨Z1209,(zp true [7,19,26] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z2021,(R (zp true [14,26,37] [] 0 0 (by decide)) u79 79),Z2021,Z2021⟩,⟨Z2852,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z2852,Z2852⟩⟩,⟨⟨(R u16 Z373 16),(zp true [11,62] [32] 0 1 (by decide)),(zp false [17,27,53] [] 0 0 (by decide)),(R u16 Z373 16)⟩,⟨Z1391,(zp true [7,31,47] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨(R u74 Z2197 74),(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),(R u74 Z2197 74),(R u74 Z2197 74)⟩,⟨Z3067,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z3067,Z3067⟩⟩,⟨⟨(R Z931 u90 90),(R (R (zp true [25,28] [32] 0 1 (by decide)) u90 90) u93 93),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R Z931 u90 90)⟩,⟨(R Z1540 u14 14),(zp true [11,21,55] [] 0 0 (by decide)),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk113.1.1.1.2.1,(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3373,(zp true [35,47,59] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨Z1065,(zp true [37,41] [32] 0 1 (by decide)),(zp false [27,30,54] [] 0 0 (by decide)),Z1065⟩,⟨Z1807,(zp true [11,38,62] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨Z2666,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u87 87) u90 90),Z2666,Z2666⟩,⟨Z3620,(zp false [3,23,27] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 41 0 (by decide)),(zp false [3,30,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1109,(zp true [47,55] [16] 1 0 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z1109⟩,⟨Z1863,(R (zp true [14,19,41] [] 0 0 (by decide)) u79 79),Z1863,Z1863⟩,⟨Z2750,(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),Z2750,Z2750⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [7,14] [32] 0 1 (by decide)) u79 79),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk1.2.2.1.1.2.2⟩,⟨Z1243,(zp true [7,21,47] [] 0 0 (by decide)),Z1243,Z1243⟩,⟨Z2060,(R (zp true [14,31,55] [] 0 0 (by decide)) u79 79),Z2060,Z2060⟩,⟨(R u128 Z2880 128),(R (zp true [25,47,59] [] 0 0 (by decide)) u90 90),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [14,41] [16] 1 0 (by decide)) u79 79),(zp false [17,51,54] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨Z1417,(zp true [7,41,55] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk43.2.1.2.1.2.1,(zp true [19,26,59] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp true [28,55,62] [] 0 0 (by decide)) u93 93),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z991,(zp true [26,47] [32] 0 1 (by decide)),(zp false [23,27,54] [] 0 0 (by decide)),Z991⟩,⟨Z1589,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),Z1589,Z1589⟩,⟨bk49.1.2.2.1.2.2,(zp true [21,26,38] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3491,(zp true [38,47,62] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 47 3 (by decide)),(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),bk65.1.2.1.1.2.1⟩,⟨(R (R Z1146 u70 70) u94 94),(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),(zp false [30,53,57] [] 0 0 (by decide)),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1888,(R (zp true [14,21,59] [] 0 0 (by decide)) u79 79),Z1888,Z1888⟩,⟨Z2783,(R (R (zp true [25,26,28] [] 0 0 (by decide)) u90 90) u93 93),Z2783,Z2783⟩⟩,⟨⟨Z321,(zp true [7,47] [16] 1 0 (by decide)),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z321⟩,⟨(R (R (R Z1301 u73 73) u90 90) u93 93),(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),(R (R (R Z1301 u73 73) u90 90) u93 93),(R (R (R Z1301 u73 73) u90 90) u93 93)⟩,⟨Z2082,(R (zp true [14,38,55] [] 0 0 (by decide)) u79 79),Z2082,Z2082⟩,⟨Z2950,(zp true [26,31,59] [] 0 0 (by decide)),Z2950,Z2950⟩⟩,⟨⟨(R u16 Z782 16),(zp true [19,59] [16] 1 0 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R u16 Z782 16)⟩,⟨Z1444,(R (zp true [11,14,35] [] 0 0 (by decide)) u79 79),Z1444,Z1444⟩,⟨bk107.2.1.1.2.2.2,(zp true [19,31,59] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u128 Z3295 128),(zp true [31,38,55] [] 0 0 (by decide)),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z1008,(zp true [31,35] [16] 1 0 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),Z1008⟩,⟨(R u16 Z1637 16),(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.2.1.1.2.2.2,(zp true [21,31,55] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3543,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z141,(zb 53 5 (by decide)),(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),Z141⟩,⟨Z1164,(R (zp true [7,14,31] [] 0 0 (by decide)) u79 79),Z1164,Z1164⟩,⟨(R (R Z1990 u101 101) u110 110),(R (R (zp true [14,25,31] [] 0 0 (by decide)) u79 79) u90 90),(R (R Z1990 u101 101) u110 110),(R (R Z1990 u101 101) u110 110)⟩,⟨Z2834,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u90 90) u93 93),Z2834,Z2834⟩⟩,⟨⟨Z360,(zp true [11,31] [16] 1 0 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),Z360⟩,⟨(R Z1333 u10 10),(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2098,(zp true [19,21,31] [] 0 0 (by decide)),Z2098,Z2098⟩,⟨bk43.2.2.2.2.2.1,(zp true [26,47,55] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [22,25] [32] 0 1 (by decide)) u87 87) u90 90),(zp false [20,24,54] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1467,(zp true [11,19,59] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [19,41,55] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3322,(zp true [35,37,55] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z1033,(zp true [31,59] [32] 0 1 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),Z1033⟩,⟨Z1768,(zp true [11,35,47] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨Z2645,(zp true [21,41,47] [] 0 0 (by decide)),Z2645,Z2645⟩,⟨Z3591,(zp false [3,17,54] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z177,(zb 59 3 (by decide)),(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),Z177⟩,⟨Z1214,(zp true [7,19,37] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨(R (R Z2043 u101 101) u111 111),(R (zp true [14,26,59] [] 0 0 (by decide)) u79 79),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨(R Z2861 u64 64),(R (zp true [25,37,38] [] 0 0 (by decide)) u90 90),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z398,(R (zp true [14,21] [32] 0 1 (by decide)) u79 79),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z398⟩,⟨Z1395,(zp true [7,35,37] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3076,(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),Z3076,Z3076⟩⟩,⟨⟨Z941,(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),(zp false [20,33,51] [] 0 0 (by decide)),Z941⟩,⟨Z1573,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),Z1573,Z1573⟩,⟨bk113.1.1.1.1.2.1,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3384,(zp true [37,38,47] [] 0 0 (by decide)),Z3384,Z3384⟩⟩,⟨⟨(R (R Z1093 u69 69) u93 93),(zp true [37,59] [16] 1 0 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),(R (R Z1093 u69 69) u93 93)⟩,⟨bk107.1.1.2.2.2.2,(zp true [11,41,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2673,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u87 87) u90 90),Z2673,Z2673⟩,⟨Z3641,(zp false [3,23,51] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(zb 41 5 (by decide)),(zp false [3,39,53] [] 0 0 (by decide)),Z35⟩,⟨Z1113,(zp true [47,62] [16] 1 0 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z1113⟩,⟨Z1870,(R (zp true [14,19,62] [] 0 0 (by decide)) u79 79),Z1870,Z1870⟩,⟨(R Z2759 u62 62),(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z269 u14 14),(R (zp true [7,25] [32] 0 1 (by decide)) u90 90),(zp false [6,27,51] [] 0 0 (by decide)),(R Z269 u14 14)⟩,⟨Z1247,(R (R (zp true [7,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1247,Z1247⟩,⟨Z2064,(R (zp true [14,35,38] [] 0 0 (by decide)) u79 79),Z2064,Z2064⟩,⟨(R u128 Z2884 128),(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [14,55] [16] 1 0 (by decide)) u79 79),(zp false [18,20,51] [] 0 0 (by decide)),(R u16 Z582 16)⟩,⟨Z1422,(zp true [7,47,59] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [19,28,37] [] 0 0 (by decide)) u93 93),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R Z3232 u64 64),(zp true [31,35,47] [] 0 0 (by decide)),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z995,(zp true [26,62] [16] 1 0 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z995⟩,⟨Z1594,(zp true [11,26,31] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨bk49.1.2.1.1.2.2,(zp true [21,26,62] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3500,(zp true [41,47,62] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 48 0 (by decide)),(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk1.2.1.1.2.1.2⟩,⟨Z1151,(zp true [7,11,38] [] 0 0 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z1151⟩,⟨Z1943,(R (R (R (zp true [14,22,28] [] 0 0 (by decide)) u79 79) u87 87) u93 93),Z1943,Z1943⟩,⟨Z2793,(R (zp true [25,26,38] [] 0 0 (by decide)) u90 90),Z2793,Z2793⟩⟩,⟨⟨(R (R (R Z347 u69 69) u79 79) u87 87),(zp true [7,59] [16] 1 0 (by decide)),(zp false [17,18,54] [] 0 0 (by decide)),(R (R (R Z347 u69 69) u79 79) u87 87)⟩,⟨Z1308,(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),Z1308,Z1308⟩,⟨Z2086,(R (zp true [14,41,55] [] 0 0 (by decide)) u79 79),Z2086,Z2086⟩,⟨Z2966,(zp true [26,35,47] [] 0 0 (by decide)),Z2966,Z2966⟩⟩,⟨⟨(R u16 Z786 16),(zp true [21,26] [16] 1 0 (by decide)),(zp false [18,30,33] [] 0 0 (by decide)),(R u16 Z786 16)⟩,⟨Z1448,(R (zp true [11,14,47] [] 0 0 (by decide)) u79 79),Z1448,Z1448⟩,⟨bk45.1.2.2.2.2.1,(zp true [19,35,41] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨(R u128 (R u126 Z3302 126) 128),(zp true [31,41,55] [] 0 0 (by decide)),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z1018,(zp true [31,37] [32] 0 1 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),Z1018⟩,⟨Z1656,(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),Z1656,Z1656⟩,⟨bk113.2.1.2.1.2.1,(zp true [21,35,41] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3550,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z161,(zb 55 2 (by decide)),(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),Z161⟩,⟨Z1168,(R (zp true [7,14,41] [] 0 0 (by decide)) u79 79),Z1168,Z1168⟩,⟨(R (R (R Z1994 u70 70) u101 101) u110 110),(R (R (zp true [14,25,41] [] 0 0 (by decide)) u79 79) u90 90),(R (R (R Z1994 u70 70) u101 101) u110 110),(R (R (R Z1994 u70 70) u101 101) u110 110)⟩,⟨(R Z2838 u87 87),(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z365,(zp true [11,38] [32] 0 1 (by decide)),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z365⟩,⟨Z1381,(R (zp true [7,28,47] [] 0 0 (by decide)) u93 93),Z1381,Z1381⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [19,21,41] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.2.1.2.1,(zp true [26,55,62] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z901,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),(zp false [20,27,51] [] 0 0 (by decide)),Z901⟩,⟨(R Z1487 u13 13),(zp true [11,21,26] [] 0 0 (by decide)),(R Z1487 u13 13),(R Z1487 u13 13)⟩,⟨(R u128 Z2478 128),(zp true [19,47,59] [] 0 0 (by decide)),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3337,(zp true [35,38,47] [] 0 0 (by decide)),Z3337,Z3337⟩⟩,⟨⟨Z1039,(zp true [35,38] [32] 0 1 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z1039⟩,⟨Z1775,(zp true [11,37,41] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨Z2650,(zp true [21,47,55] [] 0 0 (by decide)),Z2650,Z2650⟩,⟨Z3604,(zp false [3,18,30] [] 0 0 (by decide)),Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z182,(m.conC 1 (by decide)),(R (zp false [5,30,54] [] 0 0 (by decide)) u70 70),Z182⟩,⟨Z1220,(zp true [7,19,55] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨(R (R Z2048 u101 101) u111 111),(R (R (zp true [14,28,37] [] 0 0 (by decide)) u79 79) u93 93),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨(R Z2866 u64 64),(R (zp true [25,37,59] [] 0 0 (by decide)) u90 90),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z404 u80 80),(R (R (zp true [14,25] [32] 0 1 (by decide)) u79 79) u90 90),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R Z404 u80 80)⟩,⟨Z1403,(zp true [7,35,55] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3082,(R (zp true [28,37,41] [] 0 0 (by decide)) u93 93),Z3082,Z3082⟩⟩,⟨⟨Z960,(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),(zp false [20,54,57] [] 0 0 (by decide)),Z960⟩,⟨Z1577,(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),Z1577,Z1577⟩,⟨bk113.1.1.2.1.1,(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3432,(zp true [37,41,59] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨Z1097,(zp true [38,47] [32] 0 1 (by decide)),(zp false [27,51,54] [] 0 0 (by decide)),Z1097⟩,⟨Z1837,(zp true [11,55,59] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2677,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z2677,Z2677⟩,⟨Z3654,(zp false [3,27,39] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.2,(zb 42 4 (by decide)),(zp false [3,51,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1121,(zp true [59,62] [16] 1 0 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),Z1121⟩,⟨Z1876,(R (R (zp true [14,21,28] [] 0 0 (by decide)) u79 79) u93 93),Z1876,Z1876⟩,⟨Z2772,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z2772,Z2772⟩⟩,⟨⟨(R Z273 u14 14),(zp true [7,31] [16] 1 0 (by decide)),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R Z273 u14 14)⟩,⟨(R Z1251 u87 87),(R (zp true [7,22,37] [] 0 0 (by decide)) u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2068,(R (zp true [14,35,59] [] 0 0 (by decide)) u79 79),Z2068,Z2068⟩,⟨Z2893,(R (zp true [26,28,47] [] 0 0 (by decide)) u93 93),Z2893,Z2893⟩⟩,⟨⟨Z599,(R (zp true [14,62] [16] 1 0 (by decide)) u79 79),(zp false [18,24,27] [] 0 0 (by decide)),Z599⟩,⟨Z1426,(zp true [7,59,62] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk43.2.2.1.1.1,(R (zp true [19,28,59] [] 0 0 (by decide)) u93 93),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3237,(zp true [31,37,38] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z999,(R (zp true [28,47] [16] 1 0 (by decide)) u93 93),(zp false [23,30,33] [] 0 0 (by decide)),Z999⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),(zp true [11,26,47] [] 0 0 (by decide)),(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨bk113.1.2.1.2.2.1,(R (zp true [21,28,47] [] 0 0 (by decide)) u93 93),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3517,(zp true [47,55,62] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 51 0 (by decide)),(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),bk65.2.1.2.1.1⟩,⟨Z1155,(zp true [7,11,59] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1959,(R (R (zp true [14,22,38] [] 0 0 (by decide)) u79 79) u87 87),Z1959,Z1959⟩,⟨Z2801,(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),Z2801,Z2801⟩⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u87 87),(R (zp true [11,14] [16] 1 0 (by decide)) u79 79),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R (R (R Z352 u69 69) u79 79) u87 87)⟩,⟨Z1314,(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),Z1314,Z1314⟩,⟨Z2090,(R (zp true [14,47,59] [] 0 0 (by decide)) u79 79),Z2090,Z2090⟩,⟨(R u126 Z2978 126),(zp true [26,37,47] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u16 Z796 16),(zp true [21,37] [16] 1 0 (by decide)),(zp false [18,51,53] [] 0 0 (by decide)),(R u16 Z796 16)⟩,⟨Z1458,(zp true [11,19,21] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨bk45.1.2.2.1.2.1,(zp true [19,37,38] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R u128 (R u126 Z3306 126) 128),(zp true [31,47,59] [] 0 0 (by decide)),(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨Z1022,(zp true [31,41] [32] 0 1 (by decide)),(zp false [24,27,39] [] 0 0 (by decide)),Z1022⟩,⟨(R (R Z1672 u80 80) u94 94),(zp true [11,31,41] [] 0 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk113.2.1.1.2.2.2,(zp true [21,35,62] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3569,(zp false [3,17,18] [] 0 0 (by decide)),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z165,(zb 57 1 (by decide)),(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),Z165⟩,⟨Z1203,(R (zp true [7,14,62] [] 0 0 (by decide)) u79 79),Z1203,Z1203⟩,⟨Z2006,(R (R (zp true [14,25,62] [] 0 0 (by decide)) u79 79) u90 90),Z2006,Z2006⟩,⟨Z2844,(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),Z2844,Z2844⟩⟩,⟨⟨Z369,(zp true [11,55] [32] 0 1 (by decide)),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z369⟩,⟨Z1387,(zp true [7,31,35] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨(R Z2177 u10 10),(zp true [19,21,62] [] 0 0 (by decide)),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨bk107.2.2.2.2.2.1,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z907,(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z907⟩,⟨Z1520,(zp true [11,21,37] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk49.1.1.2.1.2.1,(zp true [19,59,62] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3353,(zp true [35,41,47] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨Z1044,(zp true [35,55] [32] 0 1 (by decide)),(zp false [27,30,33] [] 0 0 (by decide)),Z1044⟩,⟨Z1781,(zp true [11,37,62] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2654,(zp true [21,55,62] [] 0 0 (by decide)),Z2654,Z2654⟩,⟨Z3615,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z187,(zb 62 1 (by decide)),(zp false [6,17,18] [] 0 0 (by decide)),Z187⟩,⟨Z1224,(R (zp true [7,21,25] [] 0 0 (by decide)) u90 90),Z1224,Z1224⟩,⟨Z2052,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u79 79) u93 93),Z2052,Z2052⟩,⟨Z2870,(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),Z2870,Z2870⟩⟩,⟨⟨(R u78 (R u74 Z498 74) 78),(R (R (zp true [14,28] [32] 0 1 (by decide)) u79 79) u93 93),(zp false [17,30,53] [] 0 0 (by decide)),(R u78 (R u74 Z498 74) 78)⟩,⟨Z1409,(zp true [7,37,47] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk107.2.1.1.1.1,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u128 Z3089 128),(R (zp true [28,38,41] [] 0 0 (by decide)) u93 93),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z972,(R (zp true [25,59] [16] 1 0 (by decide)) u90 90),(zp false [23,24,51] [] 0 0 (by decide)),Z972⟩,⟨Z1581,(R (zp true [11,22,62] [] 0 0 (by decide)) u87 87),Z1581,Z1581⟩,⟨bk113.1.2.1.1.2.2,(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3460,(zp true [37,47,62] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨Z1101,(zp true [41,47] [32] 0 1 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z1101⟩,⟨Z1847,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u79 79) u87 87),Z1847,Z1847⟩,⟨Z2681,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u87 87) u93 93),Z2681,Z2681⟩,⟨Z3675,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
