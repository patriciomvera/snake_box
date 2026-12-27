import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s35170 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68727329366077) (lf 9445795918614033694780) (lf 57349)) (node (lf 1450121) (lf 113262784528412) (lf 1450121) (lf 1450121)) (node (lf 8412670170696942895236) (lf 1144009971319816220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 7674647250169005228040) (lf 1876131) (lf 1876131))) (node (node (lf 9731907717) (lf 17248952545) (lf 9731907717) (lf 9731907717)) (node (lf 34637770743847) (lf 1144026468625399884) (lf 34637770743847) (lf 34637770743847)) (node (lf 15906480325) (lf 837756396002263070) (lf 15906480325) (lf 15906480325)) (node (lf 16175145161) (lf 8560081965106489327636) (lf 16175145161) (lf 16175145161))) (node (node (lf 44531361898505) (lf 3522881) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031301390908245950482) (lf 95660598853656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8855378520966094717072) (lf 1144037459110920246) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203907735759) (lf 8707745998485074772004) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 999903581552459918) (lf 3408241) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389107765) (lf 1008908577555300376) (lf 8389107765) (lf 8389107765)) (node (lf 1007699) (lf 1098994318964588586) (lf 1007699) (lf 1007699)) (node (lf 9445818464107209818288) (lf 8707664940288851722288) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1204359) (lf 139104664527069) (lf 8781713142954398154832) (lf 1204359)) (node (lf 129205167055019) (lf 954870333990141982) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933166948361) (lf 138546787041308) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693637) (lf 8707800026287440527368) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476885643) (lf 3227925) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221927) (lf 900799095143333904) (lf 131403519221927) (lf 131403519221927)) (node (lf 8191291231262545068174) (lf 1135001672419278892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772246187) (lf 9002866873271107174420) (lf 15772246187) (lf 15772246187))) (node (node (lf 14027202705) (lf 3440975) (lf 14027202705) (lf 14027202705)) (node (lf 64325524299797) (lf 837756396002066456) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510330671253) (lf 8855446073854818779212) (lf 121510330671253) (lf 121510330671253)) (node (lf 1974385) (lf 6936741474914936373286) (lf 1974385) (lf 1974385))) (node (node (lf 204817) (lf 3506557) (lf 204817) (lf 204817)) (node (lf 4228341791) (lf 1080977167783411736) (lf 4228341791) (lf 4228341791)) (node (lf 2056395) (lf 855787288863948860) (lf 2056395) (lf 2056395)) (node (lf 13724904574675183108148) (lf 8707800048277673082928) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 10000343173) (lf 115457101795695841518534718) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723173) (lf 1008901984982138926) (lf 59927477723173) (lf 59927477723173)) (node (lf 7969930299079227113608) (lf 1144024264971190300) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 6936768483318561112078) (lf 1892455) (lf 1892455))) (node (node (lf 25840603766799) (lf 3326247) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781442908838841073806) (lf 927820693310242832) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843418185) (lf 9372026947921477763116) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873069) (lf 7010528450110397169700) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 83418980840616371454885892) (lf 3391835) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 94905178124558541550600218) (lf 954857684640038936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 974871) (lf 950352989795991572) (lf 974871) (lf 974871)) (node (lf 62129722499121) (lf 7674638261661448142890) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10773348927598900822020) (lf 107212987154456) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 140200551768223) (lf 86865042718748) (lf 140200551768223) (lf 140200551768223)) (node (lf 15101305037) (lf 1062965524495695952) (lf 15101305037) (lf 15101305037)) (node (lf 17114783975) (lf 8560136024794692288562) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10134610055) (lf 70927023743073) (lf 10134610055) (lf 10134610055)) (node (lf 15906250925) (lf 918841538850160698) (lf 15906250925) (lf 15906250925)) (node (lf 100344827939109294114947140) (lf 1080987063388209180) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 6936714443421567451156) (lf 1908841) (lf 1908841))) (node (node (lf 113810124972175) (lf 3424565) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702673) (lf 9298059812248247402512) (lf 11879702673) (lf 11879702673)) (node (lf 114912858284177) (lf 9298167915131978907694) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298240007368015970476) (lf 6936777502612443775012) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3959644171) (lf 3178857) (lf 3959644171) (lf 3959644171)) (node (lf 9224227824150620029098) (lf 113254932578328) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777753) (lf 1153037514090479652) (lf 1777753) (lf 1777753)) (node (lf 141303419363537) (lf 7674728333653995716650) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11879637157) (lf 138551552344088) (lf 11879637157) (lf 11879637157)) (node (lf 1441222253663977520) (lf 927836086473162780) (lf 1441222253663977520) (lf 1441222253663977520)) (node (lf 141302345474257) (lf 8560027915313891016712) (lf 141302345474257) (lf 141302345474257)) (node (lf 8523833403) (lf 7674728343549600366652) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 90119) (lf 114852675792889672121417788) (lf 7674728344649111994430) (lf 90119)) (node (lf 1044931881714614408) (lf 123158389325852) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6912860231) (lf 112155286732828) (lf 6912860231) (lf 6912860231)) (node (lf 1892515) (lf 8560136001704948105224) (lf 1892515) (lf 1892515))) (node (node (lf 900799099506311300) (lf 3252619) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 61026049810447) (lf 1135030264486920288) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806735) (lf 7822257243650597011486) (lf 61028331806735) (lf 61028331806735)) (node (lf 8255283307) (lf 6936777493816350752788) (lf 8255283307) (lf 8255283307))) (node (node (lf 3288473609) (lf 3227973) (lf 3288473609) (lf 3288473609)) (node (lf 133053390676130) (lf 109955994845208) (lf 133053390676130) (lf 133053390676130)) (node (lf 1728595) (lf 7600977402648716738632) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 8781587017975575740452) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 253981) (lf 3391859) (lf 253981) (lf 253981)) (node (lf 68723570810925) (lf 927851479636181016) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584825608356753915930) (lf 950362887279837232) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7852679219) (lf 7674692308155511570480) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1335435) (lf 9445872513900345131228) (lf 8781713156148537688168) (lf 1335435)) (node (lf 8633913990596238000266) (lf 94568939159596) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135164195684672269221896) (lf 927843783054671900) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6778560549) (lf 8707908112678497615880) (lf 6778560549) (lf 6778560549))) (node (node (lf 13758734475) (lf 3522845) (lf 13758734475) (lf 13758734475)) (node (lf 105015105904807) (lf 1008885487810838544) (lf 105015105904807) (lf 105015105904807)) (node (lf 1712209) (lf 8264979109117012951084) (lf 1712209) (lf 1712209)) (node (lf 68727060930637) (lf 9445669795834234535956) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10134659219) (lf 3375445) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 954849988058529816) (lf 34638307680295) (lf 34638307680295)) (node (lf 8117540287063797563540) (lf 9298240000213807661152) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946225) (lf 7010609516003201613862) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 303139) (lf 3408255) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 1080980466318344216) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 1004417078730031164) (lf 1810525) (lf 1810525)) (node (lf 139104664576213) (lf 8707908134668730171440) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1613957) (lf 140204578824383) (lf 1613957) (lf 1613957)) (node (lf 130304007577771) (lf 1135014320159031342) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443753096) (lf 1080976068271767580) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986798631) (lf 9445534684546878291982) (lf 7986798631) (lf 7986798631))) (node (node (lf 81604190059559036492267526) (lf 3260715) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3288719405) (lf 1134986279256293392) (lf 3288719405) (lf 3288719405)) (node (lf 62127843418129) (lf 1080959575597154350) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104396091621) (lf 9002776810074652622884) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 116558232961156) (lf 3375457) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001528627387) (lf 1144008871808172056) (lf 138001528627387) (lf 138001528627387)) (node (lf 1777863) (lf 1062965520469164052) (lf 1777863) (lf 1777863)) (node (lf 70926083956785) (lf 9002803834970951778346) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 15369281669) (lf 10939170840) (lf 15369281669) (lf 15369281669)) (node (lf 139650795946142) (lf 927828389891653660) (lf 139650795946142) (lf 139650795946142)) (node (lf 16980353229) (lf 1153051255569743955) (lf 16980353229) (lf 16980353229)) (node (lf 2023657) (lf 9002947954557074407474) (lf 2023657) (lf 2023657)))) (node (node (node (lf 13356032135) (lf 8658067569) (lf 13356032135) (lf 13356032135)) (node (lf 15906349229) (lf 1135014320964337722) (lf 15906349229) (lf 15906349229)) (node (lf 114912724082885) (lf 1144046255204073500) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621357445551800392) (lf 9002749779680795328532) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 96217938911367) (lf 3408183) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174686381) (lf 9298077826646756917264) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556937) (lf 9372080992216517935150) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574799) (lf 9445534696641506197540) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12550627475) (lf 3342697) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 139646432870424) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288969) (lf 1004406082137194534) (lf 6510288969) (lf 6510288969)) (node (lf 132507057856721) (lf 8707800044979138199594) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1450151) (lf 95668450738204) (lf 1450151) (lf 1450151)) (node (lf 1663171) (lf 1135001672419213340) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942032) (lf 6494019600652427411464) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 16980598971) (lf 9002893916859104002108) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 548875) (lf 139105067245805) (lf 8781713133058793504830) (lf 548875)) (node (lf 90068884532267570048622626) (lf 131954482479132) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13490512007) (lf 138546787024924) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 9445579717244617195528) (lf 1990851) (lf 1990851))) (node (node (lf 5033287691) (lf 3178761) (lf 5033287691) (lf 5033287691)) (node (lf 61027123585039) (lf 1144052856904466556) (lf 61027123585039) (lf 61027123585039)) (node (lf 100949364644900102929432590) (lf 8855364983772758523934) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040960235) (lf 9445534687845413175316) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956873) (lf 3424585) (lf 9731956873) (lf 9731956873)) (node (lf 33538661834789) (lf 123151744991256) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728707) (lf 8855365006862502707272) (lf 1728707) (lf 1728707)) (node (lf 131407143362735) (lf 8781695104366632828964) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (node (lf 12685099180) (lf 1144024264971190296) (lf 12685099180) (lf 12685099180)) (node (lf 2056413) (lf 1062965522348212272) (lf 2056413) (lf 2056413)) (node (lf 16443662515) (lf 9002857881465015205936) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 7158066364012550996100) (lf 9335178535360133824700) (lf 9445831971600308535400) (lf 7158066364012550996100)) (node (lf 33538393350187) (lf 878304193461829676) (lf 33538393350187) (lf 33538393350187)) (node (lf 110514274869385) (lf 1135009369000722460) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 6936714440123032567822) (lf 15638241445) (lf 15638241445))) (node (node (lf 13758734469) (lf 3260709) (lf 13758734469) (lf 13758734469)) (node (lf 131404458746027) (lf 711647907975233552) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535523155985) (lf 8265042159511796252716) (lf 44535523155985) (lf 44535523155985)) (node (lf 68726792233005) (lf 9445795896623801139220) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013756563) (lf 3490133) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 1144001175226662936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 729159) (lf 116009886015530) (lf 729159) (lf 729159)) (node (lf 70926084202577) (lf 8707709970787567370278) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1351843) (lf 3539327) (lf 1351843) (lf 1351843)) (node (lf 34638576148511) (lf 1135030259721961496) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321693) (lf 1062972120223285308) (lf 6510321693) (lf 6510321693)) (node (lf 139104664461525) (lf 8781713125362212110384) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1105927) (lf 9445881521099733975230) (lf 1105927) (lf 1105927)) (node (lf 12684992683) (lf 112161125400628) (lf 12684992683) (lf 12684992683)) (node (lf 13893214411) (lf 1008919572671741980) (lf 13893214411) (lf 13893214411)) (node (lf 15638257863) (lf 8707709957593427836942) (lf 15638257863) (lf 15638257863))) (node (node (lf 81605370723245044522893318) (lf 3178801) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 62125695688721) (lf 8264925050528321617936) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192721) (lf 7600959373956556062766) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091565) (lf 7010555471708161441828) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3691192343) (lf 3490145) (lf 3691192343) (lf 3691192343)) (node (lf 103916399583387) (lf 918829986595848216) (lf 103916399583387) (lf 103916399583387)) (node (lf 2023635) (lf 950356289404665892) (lf 2023635) (lf 2023635)) (node (lf 111225898279995991730552880) (lf 7010609518202224869418) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10847144912193109418018) (lf 107214866432024) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8657559613) (lf 1134993975837704220) (lf 8657559613) (lf 8657559613)) (node (lf 1040479) (lf 6936642379230459625480) (lf 1040479) (lf 1040479)) (node (lf 2007257) (lf 9445831941913494585394) (lf 2007257) (lf 2007257)))) (node (node (node (lf 9739988966106397196292) (lf 141304359002353) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 34637904994347) (lf 954873083104755784) (lf 34637904994347) (lf 34637904994347)) (node (lf 15906480331) (lf 8855211861385427648542) (lf 15906480331) (lf 15906480331)) (node (lf 15638257865) (lf 6494019607249497178132) (lf 15638257865) (lf 15638257865))) (node (node (lf 7600770206283894702214) (lf 3440955) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466419) (lf 8855446040869469945872) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 1135009369000722484) (lf 123709085556881) (lf 123709085556881)) (node (lf 110621361578709332567834702) (lf 8560136017098110894116) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10478164998020038606868) (lf 3309933) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094124061) (lf 123151745204248) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 950362886877184042) (lf 14564368585) (lf 14564368585)) (node (lf 132507057660081) (lf 8781713122063677227050) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1908903) (lf 13086670876) (lf 1908903) (lf 1908903)) (node (lf 97926681115941660810297348) (lf 837765192095219740) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 8560054936911655288840) (lf 942181) (lf 942181)) (node (lf 16846315707) (lf 8781587031169715273788) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1204357) (lf 141304224719037) (lf 8707908152260916215888) (lf 1204357)) (node (lf 102816082665643) (lf 139651063988252) (lf 102816082665643) (lf 102816082665643)) (node (lf 1646665) (lf 113254932594716) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 9445588724443871952904) (lf 7315726437) (lf 7315726437))) (node (node (lf 1663115) (lf 3326217) (lf 1663115) (lf 1663115)) (node (lf 97318524510351) (lf 783705503086870544) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967695) (lf 837764092583641132) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846282987) (lf 8707709960891962720276) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697059465) (lf 3457357) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412517) (lf 774706000279355416) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 9298239987019668127816) (lf 64327135043605) (lf 64327135043605)) (node (lf 8855513644349823500462) (lf 9003074047650059616292) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6509797401) (lf 3391869) (lf 6509797401) (lf 6509797401)) (node (lf 16912982188) (lf 1135019264605519896) (lf 16912982188) (lf 16912982188)) (node (lf 1826971) (lf 1153044111965552688) (lf 1826971) (lf 1826971)) (node (lf 2007157) (lf 7674728336952530599984) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483200005) (lf 115457138711704186634747998) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723179) (lf 1135014320024813612) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912455598217) (lf 954873077803057180) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 6936723447322287325198) (lf 16443547845) (lf 16443547845))) (node (node (lf 112161729937546) (lf 3211559) (lf 112161729937546) (lf 112161729937546)) (node (lf 131403384938639) (lf 79168461307920) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192783) (lf 8855446056262632734764) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016824868412175078228012) (lf 9445480653445977653284) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 46731190542357) (lf 3424599) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638710399019) (lf 837764092583575576) (lf 34638710399019) (lf 34638710399019)) (node (lf 974931) (lf 1004417075240370184) (lf 974931) (lf 974931)) (node (lf 62129722695761) (lf 9445831935316424818726) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1351717) (lf 878288798419763216) (lf 1351717) (lf 1351717)) (node (lf 69823216672799) (lf 1144052852273938456) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369933) (lf 1153037515701092412) (lf 8389369933) (lf 8389369933)) (node (lf 2023667) (lf 9445804919216218685488) (lf 2023667) (lf 2023667)))) (node (node (node (lf 9597689991) (lf 2105473) (lf 9597689991) (lf 9597689991)) (node (lf 11879686309) (lf 112163272884278) (lf 11879686309) (lf 11879686309)) (node (lf 13893197963) (lf 1008922871206674460) (lf 13893197963) (lf 13893197963)) (node (lf 16040911015) (lf 9445669792535699652622) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365063) (lf 3195187) (lf 87420906365063) (lf 87420906365063)) (node (lf 11216124826914795126800) (lf 7527172381168909221904) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178595533) (lf 8855364992568851546158) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127393965) (lf 8707655926492527198244) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1677893641) (lf 3195235) (lf 1677893641) (lf 1677893641)) (node (lf 138001528610987) (lf 1135002771930857496) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023623) (lf 1004406082002976804) (lf 2023623) (lf 2023623)) (node (lf 132507192107185) (lf 8707709972986590625834) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11745419399) (lf 116561319460888) (lf 11745419399) (lf 11745419399)) (node (lf 499761) (lf 94561624227868) (lf 499761) (lf 499761)) (node (lf 1826975) (lf 6493992579054663139336) (lf 1826975) (lf 1826975)) (node (lf 1153056760913527000) (lf 8707718990081450033212) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 9740205143287027277828) (lf 141304358904033) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 26941189316623) (lf 954875284275494988) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832771277) (lf 6862972508620426952734) (lf 14832771277) (lf 14832771277)) (node (lf 15638241481) (lf 6567833605142233874452) (lf 15638241481) (lf 15638241481))) (node (node (lf 7600842271574514024582) (lf 3375425) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 32439284424723) (lf 9372026932528314974224) (lf 32439284424723) (lf 32439284424723)) (node (lf 132505178546321) (lf 1135023662652096564) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192090799) (lf 9445579732637779984420) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 105014032031887) (lf 3244399) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860077) (lf 900822184887795736) (lf 68723570860077) (lf 68723570860077)) (node (lf 1777865) (lf 950373881993625642) (lf 1777865) (lf 1777865)) (node (lf 141303419117745) (lf 6936777509209513541680) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 15637815461) (lf 109964249595932) (lf 15637815461) (lf 15637815461)) (node (lf 125908377247941) (lf 954858784151683100) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 7674638242969750470664) (lf 1892581) (lf 1892581)) (node (lf 70926889558125) (lf 8781695117560772362300) (lf 70926889558125) (lf 70926889558125)))))) (node (node (node (node (node (lf 90117) (lf 114852675792889672658419804) (lf 9003083068043453907004) (lf 90117)) (node (lf 1908913) (lf 116559171977244) (lf 1908913) (lf 1908913)) (node (lf 8412670172895966150788) (lf 3624304668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 7010609499510527197192) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499205) (lf 1157564759124345056) (lf 110510650499205) (lf 110510650499205)) (node (lf 25841409253391) (lf 1008922877850550356) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906611405) (lf 1008893184392478750) (lf 15906611405) (lf 15906611405)) (node (lf 1908937) (lf 8707655917696434176020) (lf 1908937) (lf 1908937))) (node (node (lf 3288473615) (lf 3547567) (lf 3288473615) (lf 3288473615)) (node (lf 92487031319405306755432466) (lf 3489890328) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8855446076609906966672) (lf 1144052852273938486) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203907735727) (lf 9445615761434799013924) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 999903581552427150) (lf 3457393) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4094009373) (lf 1080966172666970136) (lf 4094009373) (lf 4094009373)) (node (lf 1007691) (lf 1153037514493132842) (lf 1007691) (lf 1007691)) (node (lf 9445818464106941382832) (lf 9445534703238575964208) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1335431) (lf 139104664527037) (lf 9003074071839315427408) (lf 1335431)) (node (lf 6862972516324592599178) (lf 1080971123556745246) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729259970569) (lf 139646432886812) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 8781587002582412951560) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3277077) (lf 13624500363) (lf 13624500363)) (node (lf 105015240155279) (lf 918813493921251344) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092566125297806) (lf 1144008871808237612) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224444023324234301610) (lf 9445615752638705991700) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936845489248256136) (lf 3457359) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64324987297813) (lf 900806791724777496) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206549) (lf 9298167931624653324364) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856946281) (lf 9445498668943998795814) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6509764625) (lf 3539325) (lf 6509764625) (lf 6509764625)) (node (lf 8523341883) (lf 1135020364117164056) (lf 8523341883) (lf 8523341883)) (node (lf 1663131) (lf 950367286131720252) (lf 1663131) (lf 1663131)) (node (lf 112434676543674628493180980) (lf 8781587024572645507120) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 13221568645) (lf 141304358985967) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 1008913530592428078) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560226109437932765320) (lf 927853678659469340) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 7674638246268285353998) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789811215) (lf 3162411) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715651726) (lf 954842291477118992) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388905489) (lf 9372080991117006307372) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127639757) (lf 7674611236765148987428) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10000416900) (lf 3490139) (lf 10000416900) (lf 10000416900)) (node (lf 105016045559987) (lf 1008900880973791256) (lf 105016045559987) (lf 105016045559987)) (node (lf 103367511432038938879508502) (lf 950356288330924052) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 70926084153425) (lf 8560081977201117233194) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 88255274414894044026257412) (lf 94568939094040) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105015844126878) (lf 837756396002066460) (lf 105015844126878) (lf 105015844126878)) (node (lf 16980386013) (lf 1153049062921994344) (lf 16980386013) (lf 16980386013)) (node (lf 2023669) (lf 8781496953679609561138) (lf 2023669) (lf 2023669)))) (node (node (node (lf 11208351879) (lf 8658083953) (lf 11208351879) (lf 11208351879)) (node (lf 12684992677) (lf 954870335869190202) (lf 12684992677) (lf 12684992677)) (node (lf 12249052440094493458500) (lf 1135030259721961500) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1621357445551800420) (lf 7674584206371291693076) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 113811198713999) (lf 3506485) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686383) (lf 7600977371862391160848) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353743) (lf 9371954891426951331886) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298226494919463764140) (lf 7674647265562168016932) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671579283) (lf 3211625) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150620029082) (lf 123151745187864) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288981) (lf 1153044111160246308) (lf 6510288981) (lf 6510288981)) (node (lf 141303419363505) (lf 8560172049193664806954) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1368229) (lf 139648916504600) (lf 1368229) (lf 1368229)) (node (lf 565315) (lf 954857684640038940) (lf 565315) (lf 565315)) (node (lf 9445746397716005191888) (lf 8707601867903835865096) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 17114833147) (lf 8560172059089269456956) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 155655) (lf 114852675792886373586534460) (lf 8560172060188781084734) (lf 155655)) (node (lf 1400875) (lf 131948911812636) (lf 1400875) (lf 1400875)) (node (lf 5302181895) (lf 113254932578332) (lf 5302181895) (lf 5302181895)) (node (lf 1990891) (lf 8707709954294892953608) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3293443) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 1144037463741677664) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465414) (lf 8264979101420431556638) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315742763) (lf 7674647256766074994708) (lf 7315742763) (lf 7315742763))) (node (node (lf 5435957257) (lf 3293509) (lf 5435957257) (lf 5435957257)) (node (lf 133052920774802) (lf 112155286536216) (lf 133052920774802) (lf 133052920774802)) (node (lf 696403) (lf 8265060189303468556360) (lf 696403) (lf 696403)) (node (lf 131407411798191) (lf 9002947946860493013028) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 6509813789) (lf 3228021) (lf 6509813789) (lf 6509813789)) (node (lf 68723570810909) (lf 1008916274136809496) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827037) (lf 1004406082808283184) (lf 1827037) (lf 1827037)) (node (lf 111830139851395719213236274) (lf 8560136023695180660784) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1597579) (lf 9445872513900345131196) (lf 9003074085033454960744) (lf 1597579)) (node (lf 8633913991695749628042) (lf 107213926858796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99135754527527676485877768) (lf 954865381221548060) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906709733) (lf 6936642382528994508814) (lf 15906709733) (lf 15906709733))) (node (node (lf 11611021445) (lf 3178789) (lf 11611021445) (lf 11611021445)) (node (lf 96218744414351) (lf 1080943082922508304) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523156041) (lf 8855274919476792344620) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727060930605) (lf 9003056024455457079316) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403094675) (lf 3391829) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 1008893184392282136) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406036) (lf 9372026976508780085344) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926084202601) (lf 7231970444888118886438) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 319523) (lf 3441023) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 1135023662652096536) (lf 4228243487) (lf 4228243487)) (node (lf 6510321749) (lf 1044951124644003900) (lf 6510321749) (lf 6510321749)) (node (lf 16980549861) (lf 8781695110963702595632) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11074183301) (lf 140204310388927) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059301) (lf 1144009973803499566) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 1135019264605519900) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 7231970431693979353102) (lf 6912794663) (lf 6912794663))) (node (node (lf 81605370651179753903570950) (lf 3309867) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 62125695688749) (lf 1143993478645252112) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 1135002771930906670) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823949) (lf 9445498667844487168036) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 116558232961156) (lf 3408225) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648939) (lf 95661001654296) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023641) (lf 1153044110086504468) (lf 2023641) (lf 2023641)) (node (lf 111225898279995991999184976) (lf 9445525692740786323498) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1026915284114751620) (lf 10939187224) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1144019321196232862) (lf 954849988058529820) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1135030266232471756) (lf 1153052361456877678) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17248985321) (lf 9445669812326908952626) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 7305658333200028598407) (lf 8658067553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709976289488486564) (lf 1144021520219095098) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027432139) (lf 1144052852273938460) (lf 14027432139) (lf 14027432139)) (node (lf 1621357445551784008) (lf 9445471637450629873684) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 113811198697607) (lf 3424567) (lf 113811198697607) (lf 113811198697607)) (node (lf 132503030833297) (lf 8265069165716397735952) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579145) (lf 900822184887795764) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574767) (lf 7010609514903689986084) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12550627467) (lf 3178861) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 102258474139672) (lf 1548349) (lf 1548349)) (node (lf 6510288921) (lf 950356289807319082) (lf 6510288921) (lf 6510288921)) (node (lf 132507057856689) (lf 8781587021274110623786) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11879637129) (lf 107214061027356) (lf 11879637129) (lf 11879637129)) (node (lf 1613893) (lf 1144008871808172060) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909264) (lf 6936741458422261956616) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 17114816755) (lf 9445615774628938547260) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139105067245757) (lf 8707800059272789360708) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 138549404860444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503843527) (lf 139646432870428) (lf 15503843527) (lf 15503843527)) (node (lf 1990819) (lf 7231979435594699227144) (lf 1990819) (lf 1990819))) (node (node (lf 1171595) (lf 3211529) (lf 1171595) (lf 1171595)) (node (lf 91277957943850287122169870) (lf 79166716444688) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644899552838074382) (lf 9298167906335885885470) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846266603) (lf 7010609506107596963860) (lf 16846266603) (lf 16846266603))) (node (node (lf 11879456911) (lf 3375437) (lf 11879456911) (lf 11879456911)) (node (lf 33538661834773) (lf 131948911755288) (lf 33538661834773) (lf 33538661834773)) (node (lf 1990867) (lf 8855446071655795523656) (lf 1990867) (lf 1990867)) (node (lf 140203773255855) (lf 9003056033251550101540) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 794655) (lf 3187075) (lf 794655) (lf 794655)) (node (lf 138551150198956) (lf 954875276826345496) (lf 138551150198956) (lf 138551150198956)) (node (lf 1810587) (lf 1062972119417978928) (lf 1810587) (lf 1810587)) (node (lf 16577880243) (lf 9445579739234849751088) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1089541) (lf 9445872510601273245884) (lf 9445804952201567518828) (lf 1089541)) (node (lf 59926672416811) (lf 1008900885470511148) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614601) (lf 1144016568389681180) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443613413) (lf 8560027918612425900046) (lf 16443613413) (lf 16443613413))) (node (node (lf 94567664795780) (lf 3309861) (lf 94567664795780) (lf 94567664795780)) (node (lf 131403384971407) (lf 774698303697944592) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412361) (lf 8265060173910305767468) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016824881924623630630988) (lf 9445804903823055896596) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7748434236364146507923) (lf 3539285) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 783720896249823256) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 974937) (lf 950352988990685192) (lf 974937) (lf 974937)) (node (lf 70926084202545) (lf 8781496947082539794470) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1368227) (lf 107212047581200) (lf 1368227) (lf 1368227)) (node (lf 69823216705591) (lf 1144037459110920216) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241820749) (lf 1071972722408276028) (lf 6241820749) (lf 6241820749)) (node (lf 1135041812513980628) (lf 9003074054247129382960) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1006706695) (lf 9445881521099197104318) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884139) (lf 123156241842228) (lf 130304812884139) (lf 130304812884139)) (node (lf 15772262603) (lf 1080977167783411740) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 8781496933888400261134) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365067) (lf 3211569) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583703085) (lf 8855220860888101011472) (lf 7583703085) (lf 7583703085)) (node (lf 101553901283135817486237712) (lf 8265042160611307880494) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057627309) (lf 7231916400593078714404) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671546515) (lf 3514795) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276715) (lf 927837185984806936) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728663) (lf 1004399484933111844) (lf 1728663) (lf 1728663)) (node (lf 132507192107241) (lf 7231970447087142141994) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10847144907794593103878) (lf 109964249595928) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 516145) (lf 1144001175226662940) (lf 516145) (lf 516145)) (node (lf 1843423) (lf 7674512142180183867400) (lf 1843423) (lf 1843423)) (node (lf 2105577) (lf 7231979464182001549372) (lf 2105577) (lf 2105577)))) (node (node (node (lf 9740205138888510980100) (lf 141304359002337) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941189349391) (lf 1135017068199903304) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510062301381) (lf 9297933719155262193694) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908967) (lf 6936741465019331723284) (lf 1908967) (lf 1908967))) (node (node (lf 7600842263877932630150) (lf 3522875) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 9298167898639304491024) (lf 32439284441139) (lf 32439284441139)) (node (lf 132505178579089) (lf 1008916274136809524) (lf 132505178579089) (lf 132505178579089)) (node (lf 110621361578709332567834670) (lf 8707709969688055742500) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1302559) (lf 3342701) (lf 1302559) (lf 1302559)) (node (lf 8389107771) (lf 131948911968280) (lf 8389107771) (lf 8389107771)) (node (lf 1777877) (lf 1004406082405629994) (lf 1777877) (lf 1777877)) (node (lf 141303419314385) (lf 9003074050948594499626) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 15637733513) (lf 102265520603164) (lf 15637733513) (lf 15637733513)) (node (lf 97926681115943859833552900) (lf 900815587817930780) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 8707628889501600137224) (lf 876647) (lf 876647)) (node (lf 16846250171) (lf 9002947960054632546364) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1335429) (lf 141304224653533) (lf 8781695128555888640080) (lf 1335429)) (node (lf 129204361732267) (lf 878297595452440606) (lf 129204361732267) (lf 129204361732267)) (node (lf 40136939708425) (lf 116553870131228) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 7674728314962298044424) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403045515) (lf 3162383) (lf 10403045515) (lf 10403045515)) (node (lf 131403519221931) (lf 79168327057424) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405532717199) (lf 954857684640104492) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943819) (lf 8781496937186935144468) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559503) (lf 3490125) (lf 114910844559503) (lf 114910844559503)) (node (lf 64324987412501) (lf 783713199668314136) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632900) (lf 9372081006510169096264) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372026984762365821102) (lf 9445795905419894161444) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 237585) (lf 3416479) (lf 237585) (lf 237585)) (node (lf 1564735) (lf 1144026463994478616) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 950362887414054962) (lf 1728715) (lf 1728715)) (node (lf 64329148440629) (lf 8560172052492199690288) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 4630683653) (lf 115457138711704186634616894) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350181) (lf 107214061092910) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668906181) (lf 1008916274136809500) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 6494019603950962294798) (lf 16443547813) (lf 16443547813))) (node (node (lf 112161729888388) (lf 3227943) (lf 112161729888388) (lf 112161729888388)) (node (lf 131404458745999) (lf 837748699420655632) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412305) (lf 9298167914032467279916) (lf 53331750412305) (lf 53331750412305)) (node (lf 110016824881924623227781164) (lf 6494019616045590200356) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 46730922074117) (lf 3473751) (lf 46730922074117) (lf 46730922074117)) (node (lf 33539064487979) (lf 900814488306286616) (lf 33539064487979) (lf 33539064487979)) (node (lf 679959) (lf 950352989393338382) (lf 679959) (lf 679959)) (node (lf 62129722695729) (lf 6567833617236861780010) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10773132750418740527108) (lf 878297594512916496) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 105015911243935) (lf 774706000279355420) (lf 105015911243935) (lf 105015911243935)) (node (lf 6241755165) (lf 1153024867290570812) (lf 6241755165) (lf 6241755165)) (node (lf 2089207) (lf 9445831940813982957616) (lf 2089207) (lf 2089207)))) (node (node (node (lf 10134560903) (lf 70927023841393) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577765) (lf 116559171977270) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634004080183119200394) (lf 1080980466318344220) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781927) (lf 6272631656766815633428) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387271) (lf 3227955) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702701) (lf 7600959357463881646096) (lf 11879702701) (lf 11879702701)) (node (lf 114912858316945) (lf 9298086850338686091310) (lf 114912858316945) (lf 114912858316945)) (node (lf 9298240007368016167116) (lf 8781442902787499622436) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10330573011789929414664) (lf 3228003) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 102816351084699) (lf 1144009971319816216) (lf 102816351084699) (lf 102816351084699)) (node (lf 1630359) (lf 1062965521542905892) (lf 1630359) (lf 1630359)) (node (lf 141303419363561) (lf 8781496949281563050026) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 15503581351) (lf 123156241842200) (lf 15503581351) (lf 15503581351)) (node (lf 8657543217) (lf 837764092583575580) (lf 8657543217) (lf 8657543217)) (node (lf 1843297) (lf 6936714436824497684488) (lf 1843297) (lf 1843297)) (node (lf 2056315) (lf 8781505966376422457404) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9731907719) (lf 17249050865) (lf 9731907719) (lf 9731907719)) (node (lf 61026184060967) (lf 1080976073842098252) (lf 61026184060967) (lf 61026184060967)) (node (lf 15906513101) (lf 86865042898974) (lf 15906513101) (lf 15906513101)) (node (lf 1908965) (lf 6936768486617095995412) (lf 1908965) (lf 1908965))) (node (node (lf 1187857) (lf 3408193) (lf 1187857) (lf 1187857)) (node (lf 63225878470707) (lf 9372080975723843518480) (lf 63225878470707) (lf 63225878470707)) (node (lf 132506252353681) (lf 1135030259721961524) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203907735783) (lf 8707718976887310499876) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 105014031999119) (lf 3285391) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570860061) (lf 918836583665713176) (lf 68723570860061) (lf 68723570860061)) (node (lf 1007709) (lf 1044951123436044330) (lf 1007709) (lf 1007709)) (node (lf 9445818464107210014928) (lf 7231925414389403238448) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1351817) (lf 112161125400604) (lf 1351817) (lf 1351817)) (node (lf 8412670172896167502018) (lf 1008901980485435420) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 8560081958509419560968) (lf 1925349) (lf 1925349)) (node (lf 70926889558077) (lf 9003056046445689634876) (lf 70926889558077) (lf 70926889558077)))))) (node (node (node (node (node (lf 155653) (lf 114852675792889672658419772) (lf 9445804925813288452156) (lf 155653)) (node (lf 15637815433) (lf 116561319460892) (lf 15637815433) (lf 15637815433)) (node (lf 1630279) (lf 102258474123292) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 7231970428395444469768) (lf 1990887) (lf 1990887))) (node (node (lf 13490004101) (lf 3187075) (lf 13490004101) (lf 13490004101)) (node (lf 61026049810471) (lf 1080987066810892384) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132676) (lf 1080950779504148510) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1925227) (lf 9002803822876323872788) (lf 1925227) (lf 1925227))) (node (node (lf 5435957263) (lf 3178821) (lf 5435957263) (lf 5435957263)) (node (lf 133603213598867) (lf 3624108056) (lf 133603213598867) (lf 133603213598867)) (node (lf 8855446076609906933904) (lf 8265096210403906191418) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507191861423) (lf 8560226089090658467876) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 8191210140077751713934) (lf 3482023) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 1135009369000722456) (lf 8389107757) (lf 8389107757)) (node (lf 614427) (lf 950357389721616432) (lf 614427) (lf 614427)) (node (lf 9445818463007429755056) (lf 7010609521500759752752) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1597575) (lf 139104664395965) (lf 9445804936808404729936) (lf 1597575)) (node (lf 8633913991695816810658) (lf 1135014319085289502) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 57729796874249) (lf 900822184887795740) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 9002947931467330224136) (lf 7852564549) (lf 7852564549))) (node (node (lf 11611021451) (lf 3293461) (lf 11611021451) (lf 11611021451)) (node (lf 131404458762415) (lf 927820693310210064) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781650092566125265038) (lf 1008900880973873196) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941613) (lf 8781587009179482718228) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3490127) (lf 1204243) (lf 1204243)) (node (lf 11363464594523139899412) (lf 918821190502694936) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 134704470204565) (lf 8855446074954330406990) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926084202605) (lf 6936768496512700645414) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 794649) (lf 3359103) (lf 794649) (lf 794649)) (node (lf 4228309039) (lf 1144027563506122776) (lf 4228309039) (lf 4228309039)) (node (lf 2056347) (lf 936852082156765244) (lf 2056347) (lf 2056347)) (node (lf 16980549875) (lf 9002947953457562779696) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1220741) (lf 141304358985919) (lf 1220741) (lf 1220741)) (node (lf 103915728511147) (lf 1080959579020197934) (lf 103915728511147) (lf 103915728511147)) (node (lf 8560262138234951729288) (lf 954875276826345500) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 8707655914397899292686) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863553039) (lf 3195179) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715618958) (lf 1008885487810871312) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 837765192095268910) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127639725) (lf 8560054952304818077732) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 116558232961156) (lf 3539291) (lf 116558232961156) (lf 116558232961156)) (node (lf 105016045559979) (lf 1080958476085461016) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777875) (lf 950357387842568212) (lf 1777875) (lf 1777875)) (node (lf 70926084153393) (lf 8707655929791062081578) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 11611185285) (lf 107213926793240) (lf 11611185285) (lf 11611185285)) (node (lf 139650796044462) (lf 900806791724777500) (lf 139650796044462) (lf 139650796044462)) (node (lf 14832804045) (lf 1099008065611399276) (lf 14832804045) (lf 14832804045)) (node (lf 17249001705) (lf 9002857882564526833714) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 13355835527) (lf 8658083937) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884133) (lf 1008913531397734458) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124504285802504266) (lf 1144037459110920220) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13282160193960349040712) (lf 8560027921910960783380) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96217938911371) (lf 3522869) (lf 96217938911371) (lf 96217938911371)) (node (lf 132503030849681) (lf 8265060158517142978576) (lf 132503030849681) (lf 132503030849681)) (node (lf 123709085573265) (lf 9298239972726016966702) (lf 123709085573265) (lf 123709085573265)) (node (lf 9298240007367613317292) (lf 8707664933691781955620) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671579275) (lf 3228009) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150619963546) (lf 131948911951896) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973385289) (lf 950352991003951142) (lf 5973385289) (lf 5973385289)) (node (lf 132507191877809) (lf 8707746001783609655338) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11208532105) (lf 89620801110044) (lf 11208532105) (lf 11208532105)) (node (lf 1614019) (lf 1008900880973791260) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 6936723444023752441864) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 16980599027) (lf 8707746011679214305340) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 548871) (lf 141304224768237) (lf 8560226103384309628990) (lf 548871)) (node (lf 32438747504683) (lf 131952334995484) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893181639) (lf 123151745187868) (lf 13893181639) (lf 13893181639)) (node (lf 1925315) (lf 8781496930589865377800) (lf 1925315) (lf 1925315))) (node (node (lf 1812062219) (lf 3350935) (lf 1812062219) (lf 1812062219)) (node (lf 61027123585063) (lf 1144046257687216240) (lf 61027123585063) (lf 61027123585063)) (node (lf 100948774286038799349235726) (lf 8855274911780210950174) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449960491) (lf 8707664924895688933396) (lf 7449960491) (lf 7449960491))) (node (node (lf 44533509398537) (lf 3342661) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089973376418857106) (lf 113254932381720) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 942163) (lf 8855355999663247949896) (lf 942163) (lf 942163)) (node (lf 140203773452495) (lf 9445669804630327558180) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 253977) (lf 3277173) (lf 253977) (lf 253977)) (node (lf 95509714816837451367415836) (lf 1080973869248479256) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1810643) (lf 950367285326413872) (lf 1810643) (lf 1810643)) (node (lf 16577896691) (lf 8707709976285125509168) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1335443) (lf 9445872513900345000124) (lf 9445795942803289505896) (lf 1335443)) (node (lf 1417261) (lf 94568939175980) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 1008908577555300380) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 9445399576558056931342) (lf 16443580645) (lf 16443580645))) (node (node (lf 13758505093) (lf 3195173) (lf 13758505093) (lf 13758505093)) (node (lf 131403384971431) (lf 1134986279256260624) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412365) (lf 9297996777246626889772) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722466349) (lf 9445777882225291624468) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013707411) (lf 3424597) (lf 12013707411) (lf 12013707411)) (node (lf 11437260579116744491030) (lf 1080950779503951896) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9002984002601856041108) (lf 9372081019704308629600) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856913489) (lf 7674692302657953431590) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 352291) (lf 3473791) (lf 352291) (lf 352291)) (node (lf 8523341871) (lf 1144030862041055256) (lf 8523341871) (lf 8523341871)) (node (lf 6510321741) (lf 1044957721713770556) (lf 6510321741) (lf 6510321741)) (node (lf 16980549845) (lf 9003056039848619868208) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13221666949) (lf 9445881521099734106334) (lf 13221666949) (lf 13221666949)) (node (lf 11611234469) (lf 1144021519413788718) (lf 11611234469) (lf 11611234469)) (node (lf 5302231115) (lf 1144026463994478620) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 7674692289463813898254) (lf 16040927463) (lf 16040927463))) (node (node (lf 81605370723237347941498886) (lf 3326251) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3288719377) (lf 8264852992934283558928) (lf 3288719377) (lf 3288719377)) (node (lf 53331750363153) (lf 837765192095285294) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057823917) (lf 6567833613938326896676) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14228299908) (lf 3440993) (lf 14228299908) (lf 14228299908)) (node (lf 103916399648923) (lf 95661135872024) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777815) (lf 950352990869733412) (lf 1777815) (lf 1777815)) (node (lf 111225898279995991999184944) (lf 6936777505910978658346) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1368103) (lf 13086670872) (lf 1368103) (lf 1368103)) (node (lf 4228358193) (lf 1008893184392282140) (lf 4228358193) (lf 4228358193)) (node (lf 794719) (lf 6936615357632695353352) (lf 794719) (lf 794719)) (node (lf 2105589) (lf 9003074055346641010738) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1122313) (lf 8657969249) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 918844288233209928) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 774706000816341022) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145191) (lf 6936723450620822208532) (lf 16175145191) (lf 16175145191))) (node (node (lf 113811198828687) (lf 3359035) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686353) (lf 8855364976076177129488) (lf 16174686353) (lf 16174686353)) (node (lf 114912724066449) (lf 1008908577555300404) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856700463) (lf 7231970443788607258660) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 837756402512576650) (lf 3195245) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094124085) (lf 112155286749208) (lf 4094124085) (lf 4094124085)) (node (lf 5973286937) (lf 1004399485335765034) (lf 5973286937) (lf 5973286937)) (node (lf 141303419347153) (lf 9445669807928862441514) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 15637815463) (lf 10939170844) (lf 15637815463) (lf 15637815463)) (node (lf 46734412161093) (lf 95661001654300) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 7231889363602151653384) (lf 843877) (lf 843877)) (node (lf 17114816747) (lf 8560226102284798001212) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1106053) (lf 139105067180221) (lf 8707908145663846449220) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 138551552344092) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893165191) (lf 102258474139676) (lf 13893165191) (lf 13893165191)) (node (lf 8929278100447367282850) (lf 7674701293364533772296) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1269899) (lf 3227913) (lf 1269899) (lf 1269899)) (node (lf 97318524510375) (lf 711647907975200784) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858300559) (lf 783720896652492844) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726091) (lf 7674692292762348781588) (lf 15906726091) (lf 15906726091))) (node (node (lf 14026940559) (lf 3391821) (lf 14026940559) (lf 14026940559)) (node (lf 64325524299827) (lf 138546786828312) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728659) (lf 9298167929425630068808) (lf 1728659) (lf 1728659)) (node (lf 9372026984762366017742) (lf 9445777891021384646692) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1946361873) (lf 3219847) (lf 1946361873) (lf 1946361873)) (node (lf 16912982202) (lf 1008918473160097816) (lf 16912982202) (lf 16912982202)) (node (lf 1827019) (lf 1098994319367241776) (lf 1827019) (lf 1827019)) (node (lf 16846315699) (lf 8707718983484380266544) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 2483101701) (lf 2089087) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898341) (lf 1008913530458210348) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311039013061) (lf 918844280247222300) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676933) (lf 8707601871202370748430) (lf 15906676933) (lf 15906676933))) (node (node (lf 112159850840196) (lf 3326245) (lf 112159850840196) (lf 112159850840196)) (node (lf 105015105872015) (lf 783705503086903312) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434569) (lf 8265069181109560524844) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016824881924623630630956) (lf 9445831925420820168724) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1220629) (lf 3359063) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 94561490010136) (lf 1531963) (lf 1531963)) (node (lf 729111) (lf 846751502306869256) (lf 729111) (lf 729111)) (node (lf 62129856716849) (lf 9445579733737291612198) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1400995) (lf 89619861569552) (lf 1400995) (lf 1400995)) (node (lf 69823216705567) (lf 1135039055815114776) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369941) (lf 1071979319478042684) (lf 8389369941) (lf 8389369941)) (node (lf 7986896951) (lf 9445795912016963928112) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 2617319431) (lf 9445881518900173848766) (lf 2617319431) (lf 2617319431)) (node (lf 15906218155) (lf 109962102112310) (lf 15906218155) (lf 15906218155)) (node (lf 13758980235) (lf 1135020364117164060) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 9445579720543152078862) (lf 16577847527) (lf 16577847527))) (node (node (lf 96216999387275) (lf 3244337) (lf 96216999387275) (lf 96216999387275)) (node (lf 62125695672337) (lf 9297942718657935556624) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912858317001) (lf 8855337970971087274030) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104127590605) (lf 7674638258362913259556) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671546503) (lf 3539297) (lf 10671546503) (lf 10671546503)) (node (lf 105015911276699) (lf 1008901980485435416) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827015) (lf 950357388916310052) (lf 1827015) (lf 1827015)) (node (lf 141303419363565) (lf 7674692304856976687146) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10847144912192639614982) (lf 112163272884248) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8657559601) (lf 783720896249823260) (lf 8657559601) (lf 8657559601)) (node (lf 1827023) (lf 9445399573259522048008) (lf 1827023) (lf 1827023)) (node (lf 2105561) (lf 7674701321951836094524) (lf 2105561) (lf 2105561)))) (node (node (node (lf 9740205143286557491204) (lf 17249067249) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026184060971) (lf 927853686511222860) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306155323589) (lf 783713200071098398) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145189) (lf 8707628896098669903892) (lf 16175145189) (lf 16175145189))) (node (node (lf 7600842271574581174410) (lf 3244349) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 63225610018867) (lf 9371954874934276915216) (lf 63225610018867) (lf 63225610018867)) (node (lf 132506252353737) (lf 1080973869248479284) (lf 132506252353737) (lf 132506252353737)) (node (lf 110620845065368920025317422) (lf 8781496945983028166692) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 4228112399) (lf 3162479) (lf 4228112399) (lf 4228112399)) (node (lf 33539064504349) (lf 138546787041304) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101272265) (lf 950363986388828202) (lf 15101272265) (lf 15101272265)) (node (lf 141303419314353) (lf 9445795908718429044778) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1450149) (lf 107214866432028) (lf 1450149) (lf 1450149)) (node (lf 117111747322053) (lf 918829986595848220) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 6936768480020026228744) (lf 942187) (lf 942187)) (node (lf 2072701) (lf 9445669817824467091516) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597573) (lf 141304224653501) (lf 9003056057440805912656) (lf 1597573)) (node (lf 102815948431499) (lf 878304192522305566) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729796874309) (lf 123151745204252) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 8707745983091911983112) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3244303) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155303) (lf 79168461275152) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405532684431) (lf 1008900880973856812) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943787) (lf 9002857866071852417044) (lf 16040943787) (lf 16040943787))) (node (node (lf 11879456905) (lf 3359055) (lf 11879456905) (lf 11879456905)) (node (lf 33538661720085) (lf 86864908501016) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762089264516544363790356) (lf 8265069198701746569292) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9372026984762097385646) (lf 9445804912619148918820) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6509797393) (lf 3441021) (lf 6509797393) (lf 6509797393)) (node (lf 4228341815) (lf 954876376337989656) (lf 4228341815) (lf 4228341815)) (node (lf 2056403) (lf 1062965522482430002) (lf 2056403) (lf 2056403)) (node (lf 68727329169461) (lf 8707746005082144538672) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630814725) (lf 115457138711704186097745982) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416805) (lf 900827139535339566) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035209) (lf 1080973869248479260) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 6936741461720796839950) (lf 15369543845) (lf 15369543845))) (node (node (lf 112161729937540) (lf 3260711) (lf 112161729937540) (lf 112161729937540)) (node (lf 7010555477762724118670) (lf 900799095143366672) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434513) (lf 9371954890327439704108) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091627) (lf 6567806592340562624548) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46732801155093) (lf 3490135) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576115755) (lf 918828887084204056) (lf 34638576115755) (lf 34638576115755)) (node (lf 974919) (lf 950373880114577422) (lf 974919) (lf 974919)) (node (lf 70926084186193) (lf 6936768498711723900970) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10773348927599370608674) (lf 10938974232) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 140200551866543) (lf 783713199668314140) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389369885) (lf 1153044112770859068) (lf 8389369885) (lf 8389369885)) (node (lf 2023655) (lf 7010609522600271380530) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11208302727) (lf 70927023841377) (lf 11208302727) (lf 11208302727)) (node (lf 12685025453) (lf 139651063988278) (lf 12685025453) (lf 12685025453)) (node (lf 1679437) (lf 1135023662652096540) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 6493992585651732906004) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431687) (lf 3277107) (lf 113809185431687) (lf 113809185431687)) (node (lf 97318524526737) (lf 8265042144118633463824) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709085573321) (lf 8265096203806836424750) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007368016167084) (lf 9002803831672416895012) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1269787) (lf 3309923) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 102258474123288) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023575) (lf 1062972118612672548) (lf 2023575) (lf 2023575)) (node (lf 132507192074449) (lf 9445579735936314867754) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 127005338427527) (lf 123158389325848) (lf 127005338427527) (lf 127005338427527)) (node (lf 1056829) (lf 900814488306286620) (lf 1056829) (lf 1056829)) (node (lf 8657838161) (lf 7231862342004387381256) (lf 8657838161) (lf 8657838161)) (node (lf 8523849851) (lf 9002866895261339729980) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 110510650499207) (lf 17249050849) (lf 110510650499207) (lf 110510650499207)) (node (lf 34637904994319) (lf 1135019267223158860) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960629957) (lf 1008893184392462366) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145161) (lf 7231916391796985692180) (lf 16175145161) (lf 16175145161))) (node (node (lf 1140973577) (lf 3473729) (lf 1140973577) (lf 1140973577)) (node (lf 92484965266054652776169490) (lf 86863432089624) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8855446076609906966728) (lf 1144016568389681206) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192058063) (lf 7674728330355460833316) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 999886538786652302) (lf 3342703) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074925) (lf 927843783054671896) (lf 4094074925) (lf 4094074925)) (node (lf 761883) (lf 1062965521945559082) (lf 761883) (lf 761883)) (node (lf 9445818464107210014896) (lf 7674647272159237783600) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1908901) (lf 112163272884252) (lf 1908901) (lf 1908901)) (node (lf 7822338331541218279556) (lf 1080959575597105180) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 8707655911099364409352) (lf 1990885) (lf 1990885)) (node (lf 70926889492541) (lf 9445777904215524180028) (lf 70926889492541) (lf 70926889492541)))))) (node (node (node (node (node (lf 548869) (lf 114852675792889672658288700) (lf 9445831947411052724284) (lf 548869)) (node (lf 1908873) (lf 123156241842204) (lf 1908873) (lf 1908873)) (node (lf 5302198343) (lf 109955995041820) (lf 5302198343) (lf 5302198343)) (node (lf 1892547) (lf 7674692286165279014920) (lf 1892547) (lf 1892547))) (node (node (lf 13490069641) (lf 3219847) (lf 13490069641) (lf 13490069641)) (node (lf 61027123585067) (lf 1080987068958376032) (lf 61027123585067) (lf 61027123585067)) (node (lf 1695823) (lf 1144001175226859550) (lf 1695823) (lf 1695823)) (node (lf 7449976939) (lf 9445525680646158417940) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398543) (lf 3195205) (lf 44533509398543) (lf 44533509398543)) (node (lf 102266595197074) (lf 102258473926680) (lf 102266595197074) (lf 102266595197074)) (node (lf 8855446076609772716176) (lf 9298167921729048674362) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140203773485263) (lf 8707800041680603316260) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2080612377) (lf 3506545) (lf 2080612377) (lf 2080612377)) (node (lf 8389107741) (lf 1144016568389681176) (lf 8389107741) (lf 8389107741)) (node (lf 1007643) (lf 846773492539424816) (lf 1007643) (lf 1007643)) (node (lf 1990771) (lf 7231970450385677025328) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1204363) (lf 139104127525053) (lf 9445831958406169002064) (lf 1204363)) (node (lf 8633859947400709554314) (lf 1144021518340046878) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485877828) (lf 918836583665713180) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564517) (lf 9445669789237164769288) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758505099) (lf 3424537) (lf 13758505099) (lf 13758505099)) (node (lf 131403519221903) (lf 954842291477086224) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092016033906830) (lf 1135001672419295276) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68726792478797) (lf 9002947938064399990804) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3422724115) (lf 3244369) (lf 3422724115) (lf 3422724115)) (node (lf 11363716799950764785684) (lf 927828389891653656) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9003002018649834406084) (lf 9372081009808703979598) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946257) (lf 6936777503711955402790) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 794641) (lf 3383707) (lf 794641) (lf 794641)) (node (lf 4228309023) (lf 1008922871206674456) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956932425629850) (lf 950373883201585212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16443662549) (lf 9445669811227397324848) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1351813) (lf 141304358887615) (lf 1351813) (lf 1351813)) (node (lf 11879686315) (lf 1080971124630487086) (lf 11879686315) (lf 11879686315)) (node (lf 8560262142083443769480) (lf 1008918473160097820) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 6936777490517815869454) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863667727) (lf 3244331) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 1080943082922541072) (lf 1450033) (lf 1450033)) (node (lf 53331750395921) (lf 954858784151732270) (lf 53331750395921) (lf 53331750395921)) (node (lf 130307900154029) (lf 8707628904894762926116) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14228299922) (lf 3318163) (lf 14228299922) (lf 14228299922)) (node (lf 105016045559963) (lf 1135001672419213336) (lf 105016045559963) (lf 105016045559963)) (node (lf 1827033) (lf 950362885400789012) (lf 1827033) (lf 1827033)) (node (lf 62129454063665) (lf 8781442906086034505770) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15369347237) (lf 107214061027352) (lf 15369347237) (lf 15369347237)) (node (lf 139650796044446) (lf 918821190502694940) (lf 139650796044446) (lf 139650796044446)) (node (lf 16980353237) (lf 1099008066416705644) (lf 16980353237) (lf 16980353237)) (node (lf 2105591) (lf 9445579740334361378866) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208417415) (lf 70926889525345) (lf 11208417415) (lf 11208417415)) (node (lf 15906218149) (lf 1080971125435793466) (lf 15906218149) (lf 15906218149)) (node (lf 12249124504285802504260) (lf 1135039055815114780) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1621353597059760200) (lf 8707601874500905631764) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 113811198697611) (lf 3359031) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879686289) (lf 8855355968876922372112) (lf 11879686289) (lf 11879686289)) (node (lf 132505178595473) (lf 9372026949020989390894) (lf 132505178595473) (lf 132505178595473)) (node (lf 1957999) (lf 9002812838871671652388) (lf 1957999) (lf 1957999))) (node (node (lf 12550660251) (lf 3309929) (lf 12550660251) (lf 12550660251)) (node (lf 9224218816401005428890) (lf 138546787024920) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973385241) (lf 950362886608748582) (lf 5973385241) (lf 5973385241)) (node (lf 141303419347177) (lf 8560226092389193351210) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15637733541) (lf 107212987154460) (lf 15637733541) (lf 15637733541)) (node (lf 1630403) (lf 1080958476085461020) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942040) (lf 7674593206973476683784) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 16980599019) (lf 8781532987974186729532) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 155659) (lf 141304224768189) (lf 9445669818923978719294) (lf 155659)) (node (lf 90067113590792198824411146) (lf 131948912074780) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15503794375) (lf 131948911951900) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 9002857859474782650376) (lf 1925283) (lf 1925283))) (node (node (lf 2885804043) (lf 3514795) (lf 2885804043) (lf 2885804043)) (node (lf 61026049777679) (lf 1144046259834699888) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 9371783745845017919518) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7181262891) (lf 9002812830075578630164) (lf 7181262891) (lf 7181262891))) (node (node (lf 5436219409) (lf 3408201) (lf 5436219409) (lf 5436219409)) (node (lf 1089973376418857106) (lf 116553869918232) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1745107) (lf 8265069196502723313736) (lf 1745107) (lf 1745107)) (node (lf 140203773452463) (lf 8707908128071660404772) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6509813785) (lf 3252619) (lf 6509813785) (lf 6509813785)) (node (lf 139100906021037) (lf 1135017065582231576) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810635) (lf 936845485086998576) (lf 1810635) (lf 1810635)) (node (lf 16846332147) (lf 8781496952580097933360) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1597587) (lf 9445872513899808129212) (lf 9445804950002544263272) (lf 1597587)) (node (lf 26941055131685) (lf 837764099630121004) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 1080966172666970140) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 6272631653468280750094) (lf 15638241477) (lf 15638241477))) (node (node (lf 13758734481) (lf 3227941) (lf 13758734481) (lf 13758734481)) (node (lf 105015105904783) (lf 1143993478645219344) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843434573) (lf 9371783753541599313964) (lf 62127843434573) (lf 62127843434573)) (node (lf 68726792429645) (lf 9003074038853966594068) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12013723795) (lf 3473749) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 1134993975837704216) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002017000365523092) (lf 9372081028500401651824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856913457) (lf 8560136018197622521894) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 417827) (lf 3506559) (lf 417827) (lf 417827)) (node (lf 8523341855) (lf 1080987063388209176) (lf 8523341855) (lf 8523341855)) (node (lf 8389402717) (lf 1062965523153518652) (lf 8389402717) (lf 8389402717)) (node (lf 16443547861) (lf 9445777897618454413360) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221798021) (lf 9445881521099734106302) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 109962102112308) (lf 130303739125925) (lf 130303739125925)) (node (lf 5167996939) (lf 954876376337989660) (lf 5167996939) (lf 5167996939)) (node (lf 16577798375) (lf 8560136005003482988558) (lf 16577798375) (lf 16577798375))) (node (node (lf 81605370723245044590043142) (lf 3457327) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7583703087) (lf 774698304234946576) (lf 7583703087) (lf 7583703087)) (node (lf 62127843385361) (lf 1008901980485500974) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104396091597) (lf 6936768495413189017636) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1237015) (lf 3473761) (lf 1237015) (lf 1237015)) (node (lf 138001394393267) (lf 837765192095219736) (lf 138001394393267) (lf 138001394393267)) (node (lf 1728711) (lf 1004396186398179364) (lf 1728711) (lf 1728711)) (node (lf 111225898279995991998988336) (lf 8707664936990316838954) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10846928735012479320070) (lf 102265520603160) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 516157) (lf 1080950779503951900) (lf 516157) (lf 516157)) (node (lf 778319) (lf 7674485120582419595272) (lf 778319) (lf 778319)) (node (lf 2007273) (lf 9445795913116475555890) (lf 2007273) (lf 2007273)))) (node (node (node (lf 40133852274697) (lf 17249067261) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941189349415) (lf 927851487487967304) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980293) (lf 8264916051025648255006) (lf 13758980293) (lf 13758980293)) (node (lf 16175145191) (lf 9445480644649884631060) (lf 16175145191) (lf 16175145191))) (node (node (lf 6420178585566483398790) (lf 3391803) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1080961229026328720) (lf 9298113855443775946768) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132506252353741) (lf 1080966172666970164) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438094895) (lf 7674692301558441803812) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 4093878293) (lf 3244397) (lf 4093878293) (lf 4093878293)) (node (lf 4094124077) (lf 113254932594712) (lf 4094124077) (lf 4094124077)) (node (lf 15101272277) (lf 950357389318963242) (lf 15101272277) (lf 15101272277)) (node (lf 141303419347121) (lf 8707908131370195288106) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1368201) (lf 10939187228) (lf 1368201) (lf 1368201)) (node (lf 97926681079912863791333380) (lf 95661135872028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 7674611221371986198536) (lf 876645) (lf 876645)) (node (lf 17114816699) (lf 8707800054874742849596) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1138821) (lf 141304224719085) (lf 8781713136357328388164) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 139648916504604) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8486430125394151096454) (lf 112155286749212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 8560145008904202862600) (lf 1876069) (lf 1876069))) (node (node (lf 1400971) (lf 3293449) (lf 1400971) (lf 1400971)) (node (lf 105015240155307) (lf 774698303697911824) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405666967751) (lf 9371729710346070769708) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726059) (lf 8560136008302017871892) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316511015049) (lf 3440973) (lf 97316511015049) (lf 97316511015049)) (node (lf 29140480991253) (lf 139646432673816) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 9371954905720602493000) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017710) (lf 8781713118765142343716) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 237593) (lf 3375485) (lf 237593) (lf 237593)) (node (lf 138551150198956) (lf 1080976068271767576) (lf 138551150198956) (lf 138551150198956)) (node (lf 2056415) (lf 1153037514895786032) (lf 2056415) (lf 2056415)) (node (lf 9224480056519836713138) (lf 9445588746434104508464) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630585349) (lf 70927023726655) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964965) (lf 1135001675037114412) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 927851479636181020) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 9445471634152094990350) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891648376964) (lf 3162407) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 131404458746023) (lf 79168327090192) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523123217) (lf 8265096202707324796972) (lf 44535523123217) (lf 44535523123217)) (node (lf 110016382146554406048989228) (lf 6936723459416915230756) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 29139004497941) (lf 3408215) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638710399027) (lf 94561624227864) (lf 34638710399027) (lf 34638710399027)) (node (lf 680007) (lf 950373879711924232) (lf 680007) (lf 680007)) (node (lf 70926084186217) (lf 8781713119864653971494) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1466531) (lf 107212047613968) (lf 1466531) (lf 1466531)) (node (lf 69823216672815) (lf 1144046255204073496) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241820701) (lf 1153024867290472508) (lf 6241820701) (lf 6241820701)) (node (lf 8523800631) (lf 9003083061446384140336) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2617368583) (lf 9408965512754617893054) (lf 2617368583) (lf 2617368583)) (node (lf 103915728511141) (lf 112161125400630) (lf 103915728511141) (lf 103915728511141)) (node (lf 15772278987) (lf 1144027563506122780) (lf 15772278987) (lf 15772278987)) (node (lf 16040911047) (lf 9445615749340171108366) (lf 16040911047) (lf 16040911047))) (node (node (lf 113809185431691) (lf 3162419) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583703057) (lf 1008885487811067920) (lf 7583703057) (lf 7583703057)) (node (lf 123709085573325) (lf 8265060175009817395246) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104127590573) (lf 8560081973902582349860) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86871553228934) (lf 3162467) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911211163) (lf 1080959575597105176) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826967) (lf 950362886474530852) (lf 1826967) (lf 1826967)) (node (lf 132507192107217) (lf 8560136020396645777450) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88859811120685952352403462) (lf 113262784528408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1056831) (lf 94561490010140) (lf 1056831) (lf 1056831)) (node (lf 2089183) (lf 6272631650169745866760) (lf 2089183) (lf 2089183)) (node (lf 1908953) (lf 8560145037491505184828) (lf 1908953) (lf 1908953)))) (node (node (node (lf 9740205143287027277830) (lf 17249067233) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 34637904994343) (lf 954875282128011340) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027432133) (lf 783713200205316126) (lf 14027432133) (lf 14027432133)) (node (lf 16175145189) (lf 9445498659048394145812) (lf 16175145189) (lf 16175145189))) (node (node (lf 7600842271574581174406) (lf 3350935) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 63225878454323) (lf 9298239956233342550032) (lf 63225878454323) (lf 63225878454323)) (node (lf 123709085524113) (lf 1135017065582231604) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203907735787) (lf 9002857874867945439268) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 87421577519247) (lf 3211631) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860085) (lf 139646432886808) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843417) (lf 950367284923760682) (lf 1843417) (lf 1843417)) (node (lf 132506789224625) (lf 9445831937515448074282) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879620745) (lf 109962102112284) (lf 11879620745) (lf 11879620745)) (node (lf 125908377215173) (lf 927837185984806940) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 7231916385199915925512) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926889607277) (lf 8707908141265799938108) (lf 70926889607277) (lf 70926889607277))))) (node (node (node (node (lf 1138823) (lf 141304224522429) (lf 9445777915210640457808) (lf 1138823)) (node (lf 129205167038635) (lf 918841536971112478) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120437257) (lf 131948911968284) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 8560226073697495678984) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3293455) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 837748699420622864) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125297862) (lf 1080958476085526572) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250155) (lf 9445579723841686962196) (lf 16846250155) (lf 16846250155))) (node (node (lf 14026940553) (lf 3408207) (lf 14026940553) (lf 14026940553)) (node (lf 64325524299813) (lf 86865042718744) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726248130400632852) (lf 8855365009061525962828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372022478413690945710) (lf 9445831934216913190948) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 794653) (lf 3473789) (lf 794653) (lf 794653)) (node (lf 4228341807) (lf 1008919572671741976) (lf 4228341807) (lf 4228341807)) (node (lf 1728667) (lf 1062972119552196658) (lf 1728667) (lf 1728667)) (node (lf 13724936101522781798452) (lf 8560226095687728234544) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1122437) (lf 115457138711701987074490430) (lf 1122437) (lf 1122437)) (node (lf 59927477755949) (lf 918841538044854318) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262142083443769540) (lf 1135017065582231580) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041038983332) (lf 8707628892800135020558) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171471) (lf 3309863) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 918813493921284112) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750395977) (lf 9298239971626505338924) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873101) (lf 6936741473815424745508) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46732801187861) (lf 3359067) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665754) (lf 927836086473162776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 581655) (lf 950349691261059092) (lf 581655) (lf 581655)) (node (lf 70926084186161) (lf 7010555475006696325162) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10773348923200854310916) (lf 13086457880) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140200551866527) (lf 86864908501020) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305045) (lf 1062965523690389572) (lf 15101305045) (lf 15101305045)) (node (lf 17114783987) (lf 7674692309255023198258) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13355786375) (lf 8658083965) (lf 13355786375) (lf 13355786375)) (node (lf 130304812916909) (lf 900827140340645946) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928820162629) (lf 1144030862041055260) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 6567779561946705330196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938927759) (lf 3375413) (lf 96217938927759) (lf 96217938927759)) (node (lf 132503030849709) (lf 8855337954478412857360) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595529) (lf 8855446057362144362542) (lf 132505178595529) (lf 132505178595529)) (node (lf 8855504637150434525356) (lf 9445525689442251440164) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3959660571) (lf 3342691) (lf 3959660571) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 112155286732824) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9076798002143725928598) (lf 1098994318561935396) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 132507192074417) (lf 8707718980185845383210) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1035923583015338118) (lf 131954482479128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1056817) (lf 918828887084204060) (lf 1056817) (lf 1056817)) (node (lf 106390194929471084095537232) (lf 7674584199774221926408) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8389615675) (lf 9445588753031174275132) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13490004103) (lf 141304224686305) (lf 13490004103) (lf 13490004103)) (node (lf 61026184060943) (lf 1135019269370642508) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832738501) (lf 1080950779504132126) (lf 14832738501) (lf 14832738501)) (node (lf 1974505) (lf 7674638249566820237332) (lf 1974505) (lf 1974505))) (node (node (lf 26939175854089) (lf 3506497) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031319406406334308386) (lf 94560953008152) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8265082710607389065360) (lf 1135030259721961526) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192058031) (lf 8560172045895129923620) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 999903581552459926) (lf 3375473) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074909) (lf 954865381221548056) (lf 4094074909) (lf 4094074909)) (node (lf 680011) (lf 1071972721200316458) (lf 680011) (lf 680011)) (node (lf 8892402629997261095088) (lf 8560090987698906873904) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15637717129) (lf 113260637044764) (lf 15637717129) (lf 15637717129)) (node (lf 8412634141899923931268) (lf 1135002771930857500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 6936777487219280986120) (lf 1876163) (lf 1876163)) (node (lf 68727329366109) (lf 8781713131959281877052) (lf 68727329366109) (lf 68727329366109)))))))
set_option maxRecDepth 524288 in
private def p35170 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22e486a800d03ea37e4662834521a143de0bd80eea1ab06ac13681d103a60ca402b8e15055e373a857c00d03ea37e40d8822d21e217ec31886370c76387c7108e25046608fc6f78e07012e089c114826d066a43541a28e011c2a06bc3c481e31bce191419490aea1eb190c3978662a1e71a7c2d350f1845a431a877c1b1039520564138815207d43b628b85191c3643ae1f290e98902100a873c3e30c4a14641f9447d88fa11b42d350e59326235a871c847078943863d1845d21c120ce15b8e14905720ac2c88832a1c3145c28c84031c3543361f28402a18b01a42af50b5908e1c5a846c97b131940f64b6899511a50bde3e68e26801b43340d8800d0c764312006ce25001a4234700400d83fa387c30d81e31bce191486690b5001a07d40d882f705e60c6c6e9804b039618dc31e8e211c360f8c81e8def210e1a2c0e885f7117226544ac503da07a42d400690dd866a06c404b8228a11b433485a800d066a06c484650cda16a00340d890dd1c02433419a8309060e1e440968e250642374a86ec24d1bde42d400690d9867643361318e06911b22344b950c1932622da85ac1ab216907263e78e1e801b438412690e1219a07f470f81e31bce191486c81c91c0237bc86090bf05ea231444388b903a600348718e210c324372871c26721c3011c8705097a12e22da870d0cd03fa387c0f18de70c8a43640e48e0103ea37e40d881cb0bf6185c31b863d0c76388470d8e250e760f8c3c483151c0e43746f78097045202cc1a280fb1c2a0b6419488d503a2437e44488baa1bb434c34588cd12bf17dc446895ea19b07d46fc81b1045a43748668deea1bb08b40fe8e1f03c6379c32290d9039238040fa8df90362025c86e8e23008e072c2fd86170c6e18f431d82291c42386c712823f0d0e0f8c3c48e070bee0d144ac8e15110e0ca445c81d0a1bb025c11681e31bce43640e48e0103621a7411382b30562373c70a80570652073c45b888512c243140fe8e1f03c6379c32281f51bf2185c31b8e2121b71cec33150d983ea43640f19086a1b309b40fa8df90362078c6f3827b04f2388c6e7869d013a435e1268226a16b078c6f341c9836207246e9804b216a072c2fe9038a1ab08cc11f909ba13637ba869c68b042142d60e48dd303ea37e40d890b51bde078c0fe8de7210e387c85f86452072231446387870f22221c4448e251172256c30d81d3001a17dc3458e2104ca43461ec8e06a19f1b6c861c6930d2a169a85fc22d217d43066f7822d03ea430285ac1c91ba604b40d883070496381c0fa90c31bf10c3645b899311a107260fa8df9039237bc186824b1c0e0c8471290b521870d4c1e68e14a16b1e440d88308861b06c485a85fb0bfa18ec71283211c0e0d2c1868027045142d60d881cb002e006485a830d0c1608a285ac34b1c0e0c848618e24a1330d2c85a41c983ea37e40d89099039243361198e212197011c848c6370395072684c81fd1c3e082c0fa81e3210e37e40d890c70bfa18dc0e490910616388422e80270d161cec10888c3016e221407d90c991a20b62863c1b1218b011c0e550c3836218ec3c881cb00320c2a84cc20b03ea37e411681e303fa379c8438e1f0c8a099c710868b0c321cec84c8210a183078c0fe8de7210e387c32281d11172221c46290bf84221a2c1338e20a17b265446242fd824e0bf285dc8230db9423e0d8908ea1730f94027863d07fd42de1f2804f0c7a100285ac697045142ce2b9852ca163264c46150af83a20bfc856c8b9132a2362484c98f121142ae3c8830ca1530a5c11150a784b2429602380b2a14725bc850c98f115d427e31180390385427635080a30451426e1a58e06a133230c84bc88512c2198a84ac27904f6373c711809d21271a7411350918c2e18dc710868b0e76084435b88c3132625aa847c343211b0c1c18480190bfa072a372c5bf0ade1792370c6e10bf61b9207bc1ad00ae0a0c0e940f581ea007c07b508b9bbe381c18e8dd295b72b6c846908b098212ac5764adba11e422c56f84af15b5423e8478d0d09623442847c4c9097a3422846c4cf098612dc68f508b95c62b9c25a8ad89ccb422c73283211de1422e18f83231d2d422602a864503a5421e6f38df904de37ba842c5d30aea13dc2f2508385ae0b345ab50818ba6143c2b7855ea0ff174c2bb88810bcd41962ea9064a0fb025c12380b288770ab483d442f887610bc2af507b8d3a1c6283cc69f044d41de1b390758fe61fc430a5073a0a60614224c1650061075632281d4888711242a48442a0e30f942928639080541be34d86990b4d19ae4cd892a8cd319ac2f68668a0db266c4a5506b889a118a492c459094d223e4478924a0d31754206845109aa1282833c7e904320e3c1b25065881a1292831c40d0ba6137425050618fde214a82fc5d309d217042f1505d8fd220c282dc45109091c7634e822a8e371c74301871aa0b3057c1ba833e86c31a842d3435f86c216941af50578d161ad282ac6430d1a1bd2829c15302c60612828c2b903bd413e36186d50c2941368268c2d06de2f92826c371070632a2825c6c50dae1852824c16702fd411e1ce82f306614116179836d064d410e39687271fed41067118e210e5237e281fc0950132169a81ec60f0bf6012c0e5503b835a0a1c19c8210a07304b41855037835206fa81ac0450169) (ReplayFast.packedGroup 6 0x38943c890ed1c42188c87481bca1db06dc3c8800b1bbe06a429281bb21d340e484545258c66002c6ef8033007a00e470d8dd307ca149487450e18352189c18f81bc91b71a1c35a43b19bce37e40db800b1bbe0ec418390ff0016377c19a81a921f610be46188b70422083c2f9800903a50ec64618de71bf206dc0058ddf0352009c00c802f024a04c4097812d1ba600e446d90fd061217f430587870f261e4471286270646070445788b1131e25ec4b7898d22020ec411490e11c0e094c710842f0f461fd41ca442f8016377c3138d371a72145c28c8e1b0802100c217845d1c3e1cec35b50e18016377c191862704aa388440090e10d71438e70d8c6d88fa100a1d8c00b1bbe00e40d483230c4e0704458897b131a228c46188b71bf237bc6628211042619143238009011e387c71181cf1b9e0ec46368e0704d643b43d1837b028131b60058ddf007206a41918627038222bc4c7896f04d238846369057073a1fe470a8e270576438a636c73f0fa6389a1d8cd39192a0aec70a83b102fe31b2880c00b1bbe08b411782291bdd43f60058ddf21fa43fe11d822f213543f619a800b1bbe06a410890fa91b7002c6ef88c3116e379c6fc81a90be607440e9800900ae373c46d8335215e43ee6f7835321b30d2c1e68e14a15f06a4117820e91b7002c09780271bf206dc18486050f2642bc71088db041142be342868b215e43461158dee91b71a1469b8d3921a208ac6f7868d1c461d4c38c849d11b543460058ddf03521a1485f8def0d1a08bc711820f05760e7470a50bf84aa08a285ac7210db542be34586871bde0acc71150918c4e187c0e48e24a11f188c81b4cef8c3e07224b2c5710abd236e3eb855e9113187c81b4885910a386a443c65d0abd22160058ddf062e0c646e98e250be30134838433b8366002c6ef8e0721160c4418f8e011c4a1e4481c400b83c6002a008c213002217da17ec98f12c9072e34886dc801f05ac0b48030801707d46fc90d104c6002c84781f51bf200361e98e148017379c0fe8e1f0c8a0bf40fa90871bde06b40068e01001e23144638887111222e446d81d103a603dc194800b1b9e38540e585f50d1a0c0c711833b0576381c1318cee839738040e582fd03ea421c6f781ad1bce07f470f86451c02003c46288871172074c00588c71112236c461888512c200346fc82631c0e0cec18185f10f1238943e686630e8a389a0e5c2fd03ea421c857800d192a379c17e8def035a07d484381fd1c3e191400788c5110e22e40e883291c2a03dc6e781d300a225dc461888511a2072c8578df90576388c39782d90dea03ec24380f107760f6484a400f9bce07f470f864505fa07d48438def215e0034848800f066a0cec84ac3911c0d003e0d68211041e17d4004800f03a642b4181509185fa37bc0d690d9217d33160d688b71186074c004821284cb172441641cb998a38041328027002e06c40e58ccb8bfa0c2a662c2650116005c17e81f5210e37bc0d690af0362331445c8887118a084c34590911c413316045909504ca331400b82fd03ea421c6f38def035a42bc0068df9036207440e980f70652002c6e78e1501ca07f415d8e1f1c461cbc3468213118a231c443888912ee236c3798835078e0cd41818789039618ec71242659bce42d417e81f5210e022c6658e0104ca231c44488db118a221c4bb88b9118622144b08cc51bce37bc0d6800d1bf207440e980f70652002c6e78e1501ca07f415d8e1f1c461cbc34686f3106a0f1c19a83030be2198a132c2fd1bde06b485790bf04260cec3458e0704ca388287cc8c721be03da84ad0b51bcd331666290951997009c17e81f5210e37bc0d681b1199642fc19a83069997379c0fe8e1f0c8a0bf46f788c5110e22e407b80931b9d33166f381fd1c3e191484a808b05fa07d48438def035a42bc0068e0104c6381c19d8cc5041e05ac46188c5118e0d9c442888711121fa44b088b911b6332c0e9800b060617c43c48e250f9a198c4348e26a1bb1a3471150cb8c161c5a85ac64503fa387a84ac1f505fa421c677d0af001a3252664c2ab00c6089c30181de993319343ad90b485fb093464c869d21ba0bf264cc1fd1c3e07d46fc8e230e5e0bf419a90af001a06c41268c9f0efe18dc34b81cb002e08a246bc7911c490bf60f18de705fa326446b824f1991326617e81fd1c3e07d46fc8e230e5e003464c824f04321dfc6774c9983fa387c0fa8df905fa388c39790af001a06c464f90cb0efd0bf617e8e0103c6379c857800d03ea37e484a82b11c2a093464c834b079b0f3470350d78d3a06c404e82b321ad33260fa8df903fa387c710873b03c6379c0068e230efe09ec66442fd83c6379c0fe8e1f0c8a0bf444288b721aa425612688d7a15e00340fa8df90362425464a42fd83c6379c17e83291c2a07f470f90af001a07d46fc81b111ae011c04b81cb0bf618dc1138e2105621cec3bf8c9e91af25840f18de703fa387c32281f521f637e217ec8d703c6379c0d5800d03620bfc17e87891ba63894025863b049a072a46bc1fd1c3e078c6f38645035607d46fc88d9110e22e446b8e1504ee0ca40e848d783c6379c0fe8e1f0c8a236444388b921aa235c442896103ea37e40d890f904f209ec6e78e23013a1a7411390fb849e388439d86190cc543e60f18de703fa387c32288d9110e)) (q (ReplayFast.packedGroup 6 0xbbc400872120ad0d5685888aa85cb002c6ef812511ae38943138309066a00440d488a505ca05ac1a6835b02ce0d547038def1c2a213c11a88331216070c455899311860f341078e23011e373c1308113054e02cc00a80ee9217002c6ef8033007a386c24082610175235e0db87910615229609281b70f2a0c2a172cd371a72050417248a3928e242a450c299044d0b96008826105c9213e0db800b1bbe0c7c46b830a904f262c3cf42e5836e0b9434b8827012e089a413c697024a00440db82e319961b7a40ad0c111550b960928309002206dc0058ddf1a6e37bc40a8017109e08d47038343009201141858e151c36374c2fe860b0f2220cc37186df1c4a209c1918519017214bc1728cc6909f20540198def06120cd4008800b1bbe06a44278365114607a46f388a11156264c46188a505de10bc14181131b9d22960058ddf035209b415290dd0421228609281b7114a387c31588a09147002c6ef81a90ed61d6470f8e23114a1a344558993118608441428338909f04941848011036e0d0c1858e150bfa182c3c988330dc61b7c40e87591c4e213c711883705c6325a40ac125036e34dc69c80bb11460c2c2fe860b102a1b8a451c0bb011637bc1848335002206dc0058ddf0352381c11a88a30dc21dac3ac8e1f1c46187c3468643042a231c4c788af12b6229400380390bee374c3c39038914b002c4448dde9147381c05d8d371a7240fc40d83dd1c4d228636f860b06150496184800b1bbe34dc69c8027003204c4092822d1142381c1a5834f1bde08dc1e88e20914308b4184800b1bbe34dc69c8235048237bc710835d07a302ec0a0c4710906169a092c00b1bbe04b46e9803906120c140988125005e006419a8011036e06a469b8d39131a381c84583d11c4205bc4518e250c6622943fa87e9071a23d44c788af1142070c0a086290a2e438a452c00b1bbe00e40d487b30f9e145c70f81410c3e22940e189471165228e0058ddf007206a431381c3116225ec45181410a2e14644ab8e1b0d2618d420086150af2080c3fec40f088d0f46096800b131a422c7038dd306120cd46ef81a9213e22bc4c788f507a23894400816f07190f46096800b131a422c6ef81a91ba6427c457898f12de381c0058ddf0c460c243e787cd1c3e389c39b87fd20ae0f446f783531c2926360058ddf025a374c01c8309066a00440d4909106960d0c6f78e15106626341918e25192a388486988c7131e22bc0df4c9584be31b64118398931b002c6ef81a9038622ac4c988c321a608441078e210d1a023c12f8e231b9e0a9c64a49579a6e34e428b85191c3618d4636483385020ce60f48de6861300440db800b1bbe06a44ab8309060e17f430887870f2200640968e251ba6189c01c8323038622bc458898f12f625bc4c683391c0e0e441ca824504be1fd46f78e210f461a2c28b85190d7220cc70d43398022002c6ef81b706121e447128307025a374c1918957067142565df8b03031e3032843c12d18eb01140a14957802206dc0058ddf045a1e846f7823521291e8611690950016377c1208e21012e1a5c3d048db80ae075a419c45d08051fee20c86668f43091c11443b18e46236a19dc41100610ce63c3860b0bfa002c6ef81a90c4e00e40e188b112f626343cf87a10fea1fec40085191c4e388470d876f09021b6a128c3e30a320fc2008cdf9036e002c6ef81a90762094419a833b04da43446f7822f106631d419c8e0703e242441a78e1f210e18443c383050f22389486c88ab1326230c4ab90af0022023c71182b91b9d43660058ddf035234dc69c81bd037e0c8c019803d1ba600c470d903f0a42052a843c00b1bbe08bc13681b7035240e48438dd31c4600e415c81bf1b9e22ac04789931186083a63ac00b1bbe181432c86531c46387c30f908690670cd400a802100c631d46e7879110663892868cdf90762094419d82a921b10cee19a81b70016377c19d8c7503be07c432c8e1f1c46187c87d9087836e002c6ef81a9045e09d43468211118e263c45781bf007240e46e94c75836e0084185433b866a06dc69c8605060a1e440ef8e25002a019c0318dcf106637bc1a5835306b60cec70a818504fa05d463a48338016377c31381a904e608bc047820f118e263c45781bd0646050c6e94251876206dc128903b0c0a20cc0ef503b836e0c2263dc1b70c06182c0ef8021061d20ce010830684a337e41d89087036e002c6ef81a91a7207c470f861f04a237bc1178309060e1e1c3c88131025e04b47128dd300720c8c0dd88ab1326230c4ab80111c460adc15c8e15030a373c04790af07420e7463d40118d1a190c00843398016377c11781b721c222ac4c988c30672023c6e79051056a388c70a83cd8d1a40ea128cdf9076220cc1548e15079a06dc184860b04a208a2419c1b7004e0c1a19cc00b1bbe08ec0d48213215e1a3419c88331c45421e0db826d210e426600f802703be1814187508784da06dc84381df0042018c1878dcf0c1609cc868508784da180c32c822b1c4609d46f743b19bf206dc6f383b104da09e4843827b04ee373c7118e15013a1a741a9822a876337e40058ddf03520ec44c988ab21c2381c84c9091037e00cc01c8dd3025a050a848c00b2122377a84cc1b70016377c116822f047a37bc7108097213143860db800b1bbe06a41b5823b21c2) (q (ReplayFast.packedGroup 6 0x6ee3de8886801b011405d4007812e02ca002c0051bf2001c00641258c561b7a002c0071c2a09b40088e010016377c0d481c91c4a0c643138789024a0cd419e8def036a0a6414a829b1b9e379c71180570652191c0eb88b71172264c4ca88ab11b20c0400287a10385049619c81d11bde004470081c91c4a1e240058ddf0632001c70a826d03520ca417f88dd12f622f446481251b9e0a9c711868d0c8e06ea092c08f00ae049410b41d1802238040e48e250f12002c6ef8319000e385413681a905320a5414d8dcf1bce388c19480570c8e0bfc85681d68393002c6ef81d119de07220e8c0071c2a09b40088e010016377c0d486850be607446f3832903aa388c14d82a704be37bc6e78e21067a015c04786330eb2075c45c8995118a083c172822d2176381a0eac0111c02001c70a868d0d0e37bc71081d5066a0cdc1298e0683ab09b40058ddf035207446f385f3002238040038e1506521a346f782991b9e015c0eb88b9132a23643438e21049217d417f831118da381a0e8c295054243746f741c983a2072471182a1068e379a0e4c643039107460e88e2104be0754711425f800e385413680111c02002c6ef81a905360a841538def1bce373c17b832900ae231c86f81d683ab074471080071c2a09b40088e010016377c0d4825f132a231417b8def05320a546e78de700ae0ca40eb88bb131e25e40ea42f783520cf411b90d284bf074471080071c2a09b44bb81d58f9a389c41b87250de507460038e1504da0044700800b1bbe06a429286330f9e387c1a48e0704be208c0ea8def067a07446f382a1053e388c6e7808f042e23144ca897705ee20dc39586f283a3001c70a80111c0218cc3e78e1f0a4a0d24703825f104607546f7833d04da002c6ef81a90652074445b88b91326265445588c50382085c18b808b011e374c6e78045085f044c05941d5800e385413680111c02002c6ef81a905320a5414d86971b9e379c71186dd00ae0ca4390876f03aa389c1e6c8bb106e263c4bc86f28693001c70a80111c02002c6ef81a906220d2411a8def05320a546e78de700ae0ca40ea881503810d260088e010016377c18880071c2a0cdc13681a9038622ac4c988b7118608444858def1bce0a6419488db1b9d06ee0eb8009042d001e0088e010016377c0d480071bce0a7415482b7056a37e46f78e231b9e08bc346884f118e23344c788f7115e25cc0dd83191c4a33bc0088e010016377c0dd83191c4a0c5c6e981a9037e00cc01e85251c363884820907108ba1ada003c26d002238040058ddf035222146f780071c42188c3458237079a0c64712834905e610bc4c788c70426000c00481bf102a073a217c1a9115e22ec0df8001039d0d260058ddf046e188c0d490d3085e231c4c9898f115622ec0df800103a60d1e32281c8800f20cc70388851bde09b40058ddf0352001c19a8347045e37e415182a51b9e388c047868d0c8e43e410b43479066381c0038349068e0cd44428def04da0044700800b1bbe06a41e6842f062e0c644c98dd31c4a22ac47a8525037d20ce4428def002238040058ddf062208d41e64007802238040058ddf000e0f3418c8e2510460e521e6c8851bde002c6ef81bb106622ac6e7899305760f347114007910a37bc0088e010016377c0d4822d045e37e415182a51b9e388c346864701ee22dc45c8993132a22ac4ac8c97192a389431387890382001c2fb4c97802238040058ddf06320e4c4118e24910b0044700800b1bbe06d414b82b11bf2388c32390d5116e264c4b588ab110a08ec11e8e071c420d144c648859c460044700800b1bbe06a40dd831906223894703834504a6388482086230d0e1adc0df845d007a2212129c253192b208c1c941bb8016377c0d481bb037a00cc01e80390c46189c70d8dd31c4238942409070931b1a5c04b90be9143194c45048f58016377c69b8d3911e9262e05085a692b7025c8544957836e426205ec633105902e605c80170179242e136829505ca37ba47ac6290c46386c710804d08fa41c2450c06303bd0f3634683cc909f1a34144808f042520ce02b8283035220cc0e985ed0be606f41aa8402906706a445b88b91326265445588c5037a17bc20148278c9a1c5a201c08f0506084a1e6c2850c8e33121c6c5bf0a550c2604e88a085cb002c6ef823503520f341078e23011e0a9c6e741258be6075a008c3090016377c1728e210022090411b909a80230b94710800b1bbe049446b8e250c4e0c2419a80110352100c12e82471c0e37bc42788010d16209c0e188ab115e264c4c788c312de23d410a86b9071a022c047845d1b9e044c05a804502de374a413c2e51c42004420182471bde1a2c09288d71c4a09747038801109e002c6ef862706120cd40db81a9000600e410a8dd3118e40e44c78787104d100e1728e21024a235c7128309036e002c6ef8d371a7220cc019803d0072386c6e983e5207217f43ca890b1c0e213c4008ca1106217242e3840292170d341cc814b0b8e22962d3903f114920ce09288d71c4a002c6ef8833064631d46e948a588de02ea419c00b1bbe049446b8e250c4e0c240d481c3106637bc1a583531c0e0f3c70a4833915e263c4b788ab1326230c1728e210016377c09288d71c4a189c1848335002206a434590d3042a09b4419808f1c2a373c1a181131c0e) (ReplayFast.packedGroup 6 0x25b6336909887ef143c1fb49698bb241ca0e4c1b7039125762ea909e837f18a40df42f78b7a0bda4adc5d91929254e0da8cc8876318641d84903848e256a201c1ab0805177e0d690d2839f06ac0e74303836641420d7c1af0605074e0d581d2842706b4109420f835a083a10ac1ad042908460d68210842f06b410b43ef87c60fba1f8c3e307e10fce1f183f2837b06a40de41c38352070a246c5cf0919147e285851e8a37142c28d45cd8b9a177a41dc5d1107520f62e8883c9073174441c48418ba22102249c5cf092512462e784908917173c245448f8b9e123a0e0c1a9038123ce48188f291cb240c472494192a6250249ec953127922564c78894928726544a14907932a241a456c995115925664ca896c9233261448c4939932224e2470c99111c11e2e4cd878a9277266c49d49159336245249fc9a7127d23b64d388ec91ef23dc4be494791ee25a2486c8f71219227e4a3889e912f251c44b4945932625d244dc99311351e2e4c4878a8bef25742fb494392b217da2c4c9450b1125064a18588927f24fc2c4493b928216222a1c93b0a8524e649c8542927b24f42a14937926e150a856c5cd2159439e3c890bf825e0c2a1fac5710b8a0fd241fc5d1107d0cf62eb833ca117174c84550ab90fe42fa662c1b7198941e601d90e6914306cc450484f835a213a184c1b50611097e0da825ea0c306dc855443b8cb210ea700c1b520f1377e2eb9060924b1754492471d836a1c721fdc3e507f510061f284008f2f144c3cb41338a2a04ca0efc1b303bd088e0da82228bd3174c2f445e58ba617922f1c5d30bc514be287852e8a53143c294452d8a1e14b222dc3e908b50ff61f283fc87ff0f941ff44a18baa12822f5c5d30bd5105e1f38416845706d41154225836a0892114c1b50451089e0da822689471754251449f8baa127a252c5d50949129e2ea84a690af175c42b484d8bae2132429c5d710a5002e0058dde80230044700430f836e0c3a185c1b706150c1e0db8306a07306dc81c41838bb2060a0bec5d902f905fe2ec817e90a3175c42848558bae215248bc575122d44163f191049c471efc711498d836a263284ec1b52139417e2ba905ea0a7176482945e78ba615d42f3513d8ba615dc2f341858bb2061289dc40f0abd44e620684e1088d44de2bc887b226b19f43ec513381be44be0b383bb030317640c0433d8f820cf2895c6bd21a9243e2ec890e925b14646ca48b78f3a22da48bc5d3225514762e98579110244ba0b7c5650a1616f435483ed02de1474233c92d1322245c233416f8b7a05bc40484672263268448dc953123522de28585bd071622da84dc5d3213520ce203906b085220cc48a48b7900e04fc45b4885910a109a897c4f50bd544b606980d9006144ae2e084e90bc944a62e084d70909449e0cb8b44a24b065c5a4512385fe0f82890c7e70fca185288fc4db090944762c985a5106124464c88910a237185419b87b90fb1446636491189153240c4544a978336065c54b50bf8b8642fa88cc6bd0c29445e2e985c310fe179a4d2c9a70ba2269441d50b38ba642ca477c7e10ba20ecc3db883a868f0d1c47751158fc20ecc82c50bf8ba642fa889c0ad0061149e285851c87ef149c1fa83f70dbd222e2e985e68857101c215452b8ae614aa009c013128e222a888c0e320c524c64a98930923b269c48e510f807e02ca485c1b5121514ae287852a87eb143c1fa5103833e440a4c1c985130544362e486cf1051442e3de866d0fb144262e48828a20f1fa41df91058bae21bc3dd88508a571eb429550498bb24122881c1971685440643d88d8a1ff172441750fd89be4192467c985119d43ee45d88faa1db11442d350e991d2438e4cd88eea1c3142c1f6851aa1bb00fc05b48e7934e239a86cc70921a924d64d389350a8543563df87c10c2924064818900a1a326b4491c985124542fe27d85e8a0b30bcc82c50bb8bb20efc82450b38b86179a856c5690996177a854c5130b4d427e27384a4a137170427785e2a13319d430a90938d7a1f9c414452b8b8e14aa848c0e320d10e36287838ca117170427885e4a0e30c7c774506d866223ae4c888ea914f264445350418f7a1ee430a42ff85fe2692713c7ed0fd61852712c0270175388e28987eb0f2d387e28790b29c370a247c74de78bae1fbc1df88569b9f143c2e2852a9a73143c29543f587ea149a69bc62b0db933be287852692a3254c4a84ccb8d221d4c0924cc5825a0c1a64bc5d707821c0c42a4c9582aa10442af4c6d8b8620b24ccc7090e1e18524b9c8750f76175c3d287ab0fc625ca4bdc62d0f6525de1798fbc92e72134495c6f70df61852487c16501a605f2485c697044d23d64a488dd934e269246dc7e911b31724367882e85ef0e1c17b48c98ba21edc1d4883a918b059c2ec904906c6054c18548c38f6e0ea429243018ba60c0245ec40d088d22ee4cd8998916f2674372851e915f24b440389911339221e1798326910b24ac419c99b121d1e86179833e8dcb264449645258ba21f7442f82f710760d264cc8347933626a2180c57706010cf6326884c867341b44cc43378f4a1eac30a43018b8621f42f342ff934e23e217bc85f0fba201a172c5d30dc906fe01e81be84bf025c156909284a701cc0ebc8b7132622420eac69d0e2d074630d86628393235c3c8802f0c29)))) (q (q (ReplayFast.packedGroup 6 0x20e4299853d0b9a46942454531935a26bc4918951091614c42e6519b8dd226543db919aa557025c11552a98d2e18dc12786dea54f093402380baa54b0a6c11352a39306253a950c5c70b92433294fc01b0052172405d529d8c6a18e4415529b803202d294cd2991eae3bc41178f8aa5334a64118823b1d894a6676b82351e854a5e34e91daa52b172436a882ea527044c09084a09e77005c79d4ed18056007405d4a2d945a3b4477d823f1dd53b4611d823d1fb128b67688f9504823e12514ca29145a0bcc517529189ae178a947c01b01653b267648f1904663b727c0c3191d693d3e34e82249d7b3af47a78f81045e3b927a7c233046e3b3279dc02702953af67a78f3b047a3af2946d03f24a202ca945c0e10e314a26022814a82e316ec0b843038cb20c0a943c5bf0ade222a942c19d16051f0642988550f82389a941c5ad0b994a062d684c50b9949fe2d684bf0b9949f6024927b812602d293cc097016949de3c284990ef949d60d981b1041149ce025804f0a5149c6303860d0e3149be2fd8718a4db077c3e0865910ad47be2b891ee8cdf19bc37f8782a4d7160c245526599de499469c5269a0761e543c98850a4cf34e4677812d24cb01340a152638b22164c1b2526189f21a04223525f83b6197a92ec0150169496e0dd81dea4b3414c92b818512d2168c20a84a0a4af156c0aa84a124ab116401852538ae2111a928c045009214a28a7c6ef080e11348a78840a25b48dc896519786ca465c1af524f8c560822926c1d9057944b68968449a46e060c0c081550891492e86a885481ab035406d8030a493020403d8030a3f3011c8fc48078fbe201a923c09301e5436642890d910a549160438122a4871994920c947116948fe2d08484a47b059c0c0523b882a03742505239810e482a91bc16302a605fa91ac7b7066148ce8e483ee8267058c09952318b921b64417522f8cca48b6039922b912e259a8abc4f922ad48a688a834711dd489e0b185a6a44b12642815223807e02d2910c44d091d487e368882ea43b04fc74e521b84320d7a8a6c1690615451e0aa9146932b130422684071329427e260844d213e453290ac5c1242905be260816ea4331c0c3be52178aea13dc2f5521589e217a2909c7df0d522022908c57509ea17aa750c60b0dbd25063ce8ea088cf16cc1f68466910f25044d043278a3e221c193520f8d622022906c88706ed482e34084f9088548262a6888aa40f08bc11e823b1eb1481611a82371f19480e02592018c7643ba47ac0e30245194641f88f50b99193e328864f0abd47fe38a82c0a3fb128415d849ea3cb18b48f241ad835a08bc0df5071846a08ec7a54931926247f48388fc6a3fb0c5418c8ef892633c7c4989006a3f71b3c36880b6829b05342e651f98c6e099c87743cb8bb2175c1e551f787da149a107c08f04e6083a8fac4e30bd147ce12a890a92630c447e848e384320d9210fc21f0c29221e49888e286ef0ddc443506d91de0ecc0a882f30f6e41b44d550e985e60ecc3db911521d20cc28f8d0bd11a547be20684df088d475e8eb843ea3db223435b49a58e0621520a6c9a51291051e0a68019028d47ae2bc867d087d47a62b2914ca3cf1bac41f4953813a254a8f2c62b1055478e07684a6916f1f7445b51e18d06141a8efc7710bc5477627187050f05476e04b8226a3b3136425151d7808643328eac3e90b4d474e5198972a3a31c0424f51cf8c9a389a8e6c6910c29472e3f78362a393243445a51c78e1a1c1c30a51c58c6a0ffa8e1c4170abd146e376874e88cf119c28d51c18c720fea4d1c8f3134546fe04980b2a37b103424f51bb8b0611928c5c6a92316118283dc2b320f544ae364912aa373113449f51b78d9e13cc3c251b580920ff28d9c0490c7210028d8c407199146be0c280e581ca03a4018430380c60c0a82dc4d920b546b643787e323571eec426483b8f6e20ea8d4c67b0c29469e31e90cca34b248c4a751a3895a33228d0c40d0a05467e3878709066d467634886dea337248c4d6883ea33301241ff51978f2a40e28cac5d102a21edc49e89af1071464e24590d11071464604980b6a31f15740bf518d8aea17928c5c583100546262da813d0f3a147a8c3c059011146161df9180a30700840a151818fde21428bfc9ab02a224e28bed1210b4d45ee23d80b6a2f31bac41e5177890a01242005175808a02ca8b9c583107126162b78984a2e31adc8b7c95912c545b61ae85a6a2d7059c0c25169804e050a8b3c03f016e459600f8088893741bc24d845aa2c71034250510ba2164586890882ca2bf101c246515d8cc6250c4b1515b80860ff28acc6330db9455e17680870d02048c2218049012602ea8aac577110217aa8a9c577211545462bb887d0bc544e604385790d0644e28a7d0d1091545361f6852708c22464497514b8922434441e514987824412442c5b307da22142934987911e261a8a3c153006120ee3ee883aa28b060c8a1c17d02ce0f128a0c6a90e9d44fe31c83fe8bef1134246413382a604ca009c0130bed434e31783fea13f1c8c2455099812e02ea839c04f0c7a43ba828c7e310993326226848a992b01341ff49a788a212824cdc6eb076e20fa4cac6e90915264e3418442932301040218528931f017c2af498987f233ba4c2c5bf0bc525f625786a912eb1184245891d1225) (ReplayFast.packedGroup 6 0x4f2694e83faa78f024c07753c58c02183c36f53c39a9e40fa9e0c56f071a44fc964536d8e264db29dfc0a304553a862fe8ea0a77b08ec78d53bb8d2e08a206dc0db03b20b02869c43721a54ee60968362a76f18d434a86daa76b180c36d53b3882201fc22253b1975a0fb45c853af84ce1b829d6c247272d4eae31c804921994ea613086e08a8f151c2d353a78bae427404b85a70fda08a29d2c5fd0c161b6a9d1c44d095a1bbc9d0c531107d4e7e2088446a73b1a5c112539b895a4a0a9ccc63721dd4e5e04b80b6a72b3d747a5823b1d954e4e07184a2a723027416240eb81d600c29c7c91508c54e363608614a7171ac423251a1888a46842215389881a035a9c3c4a3094e10342834adf897e2b7a9c2c07d08854bc6106834087ef15c41fb4cfd930623f2647c3a7074233f2643d2f1190e323a910c3e121f620124c3c6ed2442261c3a7514189921bb49108987228148863769220a707005400b80eea70315d426e88bca37715ec8dd4f4586da0dcc1b78ca09c7f3b643c58f449c6b394471a82351c7d47fe30481b50c1e47fa9bfc2290bf643ba9bec6ad0e9d4dee97a84ad186d4de64f3819314114dde05280ab00614bd625584bf18a13dce97992f49d933b247a4cf49047a08bc7b94f499f6608dc7a453759f0e3b4c1208f9ca647036c2089322a6e73e1c7c885191cf5321e1d08c86a6e3111c2208aeb8c5e4332502c7e30e0621c44264a03899213142578aea93e326a4871833e9277142c2d9893a93df280c502803080f327c44f7803080ef01dc0008078a6df1ba441f90d124414db60738924a6d70eec82452098302060c2c99208a2c713848b1536986de0b4c1f053678aea13742f25365830606042a685930bc94d8e1d1839d18454d8637484af0e9d491627c9244a6bf13942f285490a9a12849aec5a302f947de2d991f6990f0e741d18c86a6b706849acc1a51589484e2dc9212813f163c04f48858aca22120eec1b303b934466848d10a57312e495c499b8f6e266a902c15302f91e2e11792048a1b14343c553318b564cc2464c7dd11914a462e09290a57f019c95f52a58d3a4a92953c097254d46262b39188837f06a40df4903836a240a3c9c7930c16181438c879510ad4b262b792c8a2a3170c8a8526b8dd249ac41e5255894a128c20a925492cb143c4b2449b8b4e027e04f849a92eb11344ba497d889a16e44be535782ce17643f485c90b4d4d560b3817c891b113424653538f76157a956c7e12559371e1b992129b3f3da47d082311fdd22be6cf8d5d0632371a28fc79d115e147a894c3e507d244a29a8c56f0b7e33ba9a5c3e90c1a0f9c30384e5269612829a7c3e507d217042788484a69b15dc2e0888aa03740647cf872920354d2e0718717093d4d2638b84a6a68f169441753458dde291a9a1c6ed0dd229329a0c18f031626fa99fd27123550d5e1ab85a694eb4aac1354a6f9f0e392c1398f5294db29b425684bf14dd29b653a84b314d94cf627391d187d20f9c8e851eb87ca0f9c8f5533990da4ce299dc5730a514ce630a933793ba4cd60cb8a0881af035c22c84a0a66721d48d5509fa56e1b6c349884c8a4f101c2dd856d07da04e429388851252247484f53318ac617328a0c4c922814b262df85289193217c46451a9877a46026b9c6732351202e32686990c292016402857b101535b6355874e9ab3027434e92c89aa710042424d4f9aa635646b9823b1a9d35661188d589aa7362c6a982351ad94c6e00f80b29b274c6c998823b0482364a998cd53047e3572875c0490c6a43aa997cd631b7a08ec6cc532d8dfe1be430a532b8b32165c2eb85d907920d948f9c09723e54ca60db81b506cd4c9e3cb8614a64b063458452c580ae4b12844c1ab21114c8e0ec806aa643047c059531fa482198a6acc22f1ab14c7600d80baa63736c46c5823d1ab14c660f8877ea62f025c1115315831a31ba989c197033e2caa0d7c789035d4c4665d886519854c3e44a88c6a61b01cc985c89711654c2630186de9a5f226c0664bbb831a2eea694cd2f10ca34a2983c48915d9324e64981871761077630381dd00614c1602e805905814c0e45590b1109d4c06345821299b71ba466d52ff8d0e1ada97ec48920a94bee435885f19c54be640a92dea5ef10ec1044acd833e066c56652f5979a069c55852f3832206240c98ac48f3f189c3c4879ea5e30ebc1d483a319014bbe2cc85970bae17641e383c904320d9a976c05525b534b6436886310d234b2975c4250cc94ba608f8502a5cf1a3410952e58e5e4b8e3218664a5c303ec05a52df80ae0a3c96d52dd8c86198a96dc64703a54b6639092b6a5af027438e52d583a64b4e3328941928e23022a0c05901e10cbe09f8940865b0cbc2a0832ca5a302741558226a59f08bc966c035206d0c2634b824906114b2e85186b6a58f015c96352c98566089a963c645258b09e4186c2d9061a074a961c5ed0be61ada960c073121a226253cc6ef1079123620384b3091929de53c8a7700614afe2ae884d10a24af632c82b703bd4aee01f811124f534466888d0d0966347a684c4c51a114ae625784b51a15342625c84cb1a11344625684bf1a214ade34886daa56b15cc2e387ad19dd45f62e4917c88cf159423352b38c5618cc3ec409b8256026c01852b18b5e1732957c06324d94ab625c86e90a62)) (q (ReplayFast.packedGroup 6 0x3bcc1198ebea96b05940be53f584f61bd2561c5c3158520e648e88dd199214f441c53cb8b824fd2020c04102954bc61a4921286730ce494149f185e627c4477512ba2561d6482843798fbe0de4978433f8fbe0dec0af833ea2f31f748bc45318dde11342988a78a0cf059c8334ac395864542833c3bb20cd126e24d885695871f8c3dd93cb12e620a2553caa7032e2b0a9b4d36911dd52ce8008ef9046e3d72a58c7e9071e20ba365c6cb0c2946e6256928323722522a57c73703a143e687c8402a95b1eec42a52f9908e0aec38d51438c5e10027e2c45f083e0fba773c43707f53b8611686de89a71c9c24484d29d3b21ac65c42158d160852747d2f9038139a68a183c89cbf05f41e34acda5e62b347b94315862a3f1474e831f06223a3a18ac3151cbe3bdc18d8ee09cbf0c4c1908ee6862b397c73083151cd13a767e28e8906323a727e2c323063a0c5c7e254ab86e20e1c65654a98e524bfaa53c11d007e41f2a52c627064600e40e0530b806e4c2c03954a3819a227c46554a18c3e0702466c8c1119a527e0e98009042552762d28184a937217ca27549989ee15d42f143b98772466aa4bc6a9059e261aa4ac059248d4d7e272935ea6df12bc9b74aa9833e066c5544acf966a068456751a1a91a46842835493a926525473583131dd1525618e83111d21524e77c8e9f062e3f1aa48ce1108463faaa47c639233152362bc85770a0d522e22b84a6a9131cbc39d9032a43b1e7490e530ba61606fa691c5bb0b7a348aa43c09d0455521602e81dea9070efc0b391811bbe15746ac8184a9030274111547f8a2a143c0a5501fa03e3ebc3968fa6a03f1cd4397901ea8fb1e4481d547b8c32191421287390cc951e630e908928ef0fbca3ac9071171516e31488ad120e516c0e05391844a4e4411452af82ce1fbc6f38d5906c949b693692af02aa0612a39c69f0451124648e88dd092151c638087e3266551be99d87b2a8db015c13c81d2a38706ec8e1546b8fc6170c439882ca8d31a7c112546785be4cb43be51b98b9e16b48dc54658f6e21940a654638b8e1f8c41453b1a7622e6aa30c12b0285479e28785130f6545ce1d691e689231244247853d22e541fe3dd907f22aa16443b2884ca6bf03849af858f0b261284a2fc55b02f9434641f90d1092551763f7884ca8b704f41f8545988460fba9dfc3530e394ede183903b004218140ef535b89f645525eac57710ee222a292c5330a491a86350822696672f540cb8b32a64725cca0c4d1b90d6346a4c4c7af0ae62622647c0872645321e6478c86a55b065c9ad4dc790d2371a04fc5a3013d11b623693b6a3ef15948fb520582c6481263dc6a1277d255e154835312ae31ec115528d8a1e4a324b6c87b12d9453e255914ea4af054c92b4833895620ca462d41b1189218643092ac8a4f12bc2934dc78b72371a338c6710fb1515e3c887b2a8ab21944368af8a7ab15e433e93d50fb1346e4328d1aa8a71c0c99954518c661ecaa27c7dd101144063f49100a89b1454289830aa4d720fc29e926aa89721d4a24c7bb288f19fc3ec54458fba20f2a21c413094141a683482a709a94e262709388a883011c9f251d58a224752876c70121d94f2e3b693caa87f1b3c2758484a87b038ca1dc4db2813114425151d98fbe1aaca0450ed88a24762075c5d521d9039e07380eaa87319941f79437920e258a26ac45109aa46f2a1ac3bd21b142a630a9075215150ce209895ca863104c2af53a38b5a4e8aa09c9211222504aa17c4b5091550b600d802d028550ae81f80baa85334e429785712171509e31a90cc87570e9c1d554258a921282a11c8f7118144fe294913f1a7150861d383af1845323e1d78c8ea83f0b9c091524585da4912a0ecc13027a317aa0dc1b7036a0d7aa0cc8710fc64432a0bc0e30e0a2572a0ac59110a1504e20384ab0851504631a863319dd503e428884d0e060f0a9eac5590a961a049ea49a789b6269aa06c6030db9147e2da851ea817183c36e540986f220229edc5b527b5501e02c8030a31716e48c542178512085a577cc5d187e0fb46254ae995de2b841f68ae8a80b11dc8da506389e20b92666c58f20c50eae1d58ccca807063458954018b8213bc2f240ef80c603ba9ffd2510169118623093dd100547d68fa870109c6163c2c8849f0ab221328d8c4ab2361420e8418a99059e2aaa9fec18d16054fee0c68b0aa7f306340c9818916214fde16783e0a7eb135c2f246a389ee0b92110c6150d7e114c11086a2a7e723dc45a53f186fe30c25c4d3f1097a133c5c453f1954212d455253ef971a2e8425b8aaa9adb0b4c6b653ed892e157a2c1c5b91012160c230499f9306267a47fc4f90f09223e44788fea7d712bc62a53e98d5231829f3c36d07c14f961269396a7c718d41fd50fba1f60f829b4c2ff26d1483e2dc8385241d4f86169937ca7bf15d426e85e2a7831a8422d521f8bf21c621c6c56f071911062ba840d09ba110219dc3e7067521fe43f921ea70315bc92893c0a3af1374206857523ae4e028fac87923e94f761f5879926a14f6e09e851ea7b308bc77c493b889a24ea9ebc1d904114f5604384468a6f113448e893f0a6e33229e9c1df0826196425353b58bf24ed28ffc1b323fd4d2630383e70c1a0fa49a453d1802a02da9e7c093279b016407751a7809e469a9e5c7571099) (q (ReplayFast.packedGroup 6 0x2f7c64d85e103422acc43b8beb17d21aa4390935f17c212bc37490210e3644cc5ed839706e63fba64dd2170a7131ce639851d17cd31ce28e912698e31f74637c7b7076e453a5ecc691243e46725a2d27324012d062e08bd4967f43148e14b398a2a489a567c8f10dca47da51cc43d0a0d0d1e3db87e1222a0d1c420436186c20da251bc8e7208d09963f282651d4128d604990349467428c0df4a31806e5162517c7bb295a473c4284a2b8b222f524e1c75d298923ce7928e4105063cf2419c3ed1065239602683fc86ef4ad43d685c7253a442a09bca2f06ee239451588f30722216409b8bd717b62fac1ce836d05e649a47de413786ee239451588f3072215dc42c8a33220a52b43dd9269295628c442888690fd6270c0a38a351d2604dc59a8139193528d61bb910511ca21641d2839d1666546c65541379d263ef409b82f3167128ce6518caf06fe0e741798fbd198a2d2409b8e929463330c6568ca1295649a44bbc39d12ed23ce42c94ed11e528be59b819717b128ae42f8a2994520c045f44a29860227160cb8b46938744144e28f4507260e747de8a2905e628ac4e18c9e938b28c45178cab1387512c3d7892a91e744945f548e591ca270c0d295191385239647988e518e62cd2479c8f3197621b465f48f390d23a72472c859159e0ddc3dd918124d20e4ca56870316662394479886b07022d0c6528a33196e0e943ce8fdc91e7329c65683a51e8a25da472cacf06ee2164a56870316661eec42887eb230215cca2587af11ca21ac51c8a37125523965a18a33197514e60d08ab286ef271429c88f306ee069465d4377938a31c44798acf0a722164434886b197232746528a35289615342b98cb7027a1e748c4818d126631bc47290bb06ee32a251aca33077e4c52519c799193a0e046528a33146a0e4c65482f3167e32dc09e920d23112cfe13687af0f4e24ac81d91ab1f8651a47a6828504ea2c6679381e91ef12b3e988886b10be32f2479c53911e62c6442f8cc091e723cc6508869193e4d6c56748f38a7223cc58cc19717d123ce29c886911e6065c5f348f3870214e442c913d0b7e0e640a38cb510b20f7c83f8e7a8b131e9c495453b8b22222a29cc859166a2d1c434886b10be2d145a18b490a7247d459f45398aee426c59e85b9166e173c22685391632062457f453987360efc59c8aff0fbe0bcc19f815f11e223cc2c488eb0a7614e482349c599660c044e1c9c513862cd45a1886d10ca2d145a49323235a1eec4b98b3d0dce1c04a259137167e15cc59d8b4129e204fc57f4cb399662194180951899670c046594cb5827a04dc5f14cb3aa3a32cc4369518996732cc8e991ad0e0243a2659ccb3034a32d2659d1d3235a1b9c65951d3834a32f2659ccb321d3069465c4cb3a1d2506465950e9834a28d48e94cb38f76512c89b8cb3034a32c2659c573034a43a465994f1196d54761808c73834a3272638cc73060231cc5998c71168654660cb8be4a1d304d409e852b196d31c6436886518e206945a44c71a35a1c0c5a2818f18e131ce599951d168e328465381512a32330c0c68c73077632b48748be8aa3b2164434886b10be547465e8b4307824c52a8ed51d1692546c5a2551d831a31c4a8d8cc1832e2faa638cc7107823302a8dc7bb0aee19fc171909b0e0646ac3be869325661b8aa8cc3c1031a31caa8bc62b0ea61b72a8ac053084601cc9158668aa270d0c81d55118506015c07b80c9113e22faa87c6910eb21b7aa86ccdf10d6219467291ad19cd542e23b90d2aa13048423b80b8914b012445255078c5e4662a82c9470cd1540e321866512c243041429088a5ab1914332894101ed4b4e4a286f484a3191421180370c4251e484486ad25a500ee01d8250835f191402b92d4824f049c0d7442f812610ba092c76b0249516e4b1896728b6225c03a55018c8a3d82a7fc043238953f64358ae4a9f715643ec54f9883202228e4cc4d032e2e6a1f8c62907e247240df54f7832e3032a78d4f123ed53d60ca8b62a9e7451c2af514b8dde452a9c5c44d271511f62e3850f0a561eb495a8829009a11f48e254f1925224748d854ef90ee53b63dd9180983f49448964b7396e6065c60f449ba1760efc3f7855d09360602a75d131101153a60b385a6a2db0d6c8b654e79ae61f62a72c7bb2309538e01f808929c3007c05a54df8d06533aa6ec7bb10ee4612a6dc5c70b4d53662c6855ea33f467c8d654d790ca0eb49d154d590ee46a2a69c62f0fb153462fc864d0f661f62298c5ad095a14c2a67c579088d533623b927ca997126438d54158f7650545ea54598c3a5162a4fc1670fde0efc1b24cd58c8e1a34142949e8807430485880f70be6100a668ccd1098212ac66c4cd199aa12bc66850979eae3cbc1418e4e9ec3425c0e94def9ec2108c6f754c988463bf2a63c62b0db553162bb85eaa98740147ae82851e6953061e080ed10ae16842d284a70ab6061242ec85d159552fe07282af246d323684e8697131608a2642c64519031a2c87c4c7f836e06d41b44c7998fe32341798c8498ef0c841f0488f911e0f821d5c3ab18f232041cf8c7698f30e741d28c7887570e841d5540d8bf25032a5ec1b3036a0b02a5dc77905dd52e62b98400a08752e48218fed0e463fbaa5ccff11ff21ce47ff54b7822605f23c5d4b7240e1e2c79e54b79d9e) (ReplayFast.packedGroup 6 0x279e4f394f51819279e94289e18346066455b49df862e0c6c78f49d78aa605f24eac5d90b4e154c0bf49d3895a2bb24e8c1b5002e00ac04e844882cb52041118165030127365b68b0b16f648a45cd49c18c464b324dfcaf103322b1a4dcc4b1271526de15992d693674fe49898afd034a2f324a8d0630b82245c6a9488790d20eb48bc460d8e265302303c4f126c916ee30685ff137116062a590508923171c87444639bce157485d414da362247c48a85bb089a0fb4231402f829a221c2c08a1d0922275c3068607136e254438a8a2713ce26dc4d98a2310c61ba430685ff005e21f451283870b7a2cec50f89b994fe4d3a017c01d005e27045008eb3144126de9ad89e71367066c4dc4987870e230a4a8c4910c1a181c3dd887728ba535438c45cd877a53ba2c0c18924d514c63748863107d12362da8381243d05360a683b7876e066c8e743b79366065c4db414d829a221c4eb83b7091a1244180935b0a6244cc2c086e9268914c641a8a6714d214c44fa458186024d6c41a8581148e29244f58531a41a16e4298458186024d6c2c08197142a284442f87dd095e0b3c354883912fe4d822c0c9bf0b7620d44ef89e1241a14c61c38b3a8a4f046ca624491829a4cda246d3370aee422c4fe819713a90ede0a683b7091a2a2c8a98a80891b0534443848d14ca2d0453043b7829a221c4eb83b7091a29944e8935b10ee2804533921713ea298c2938a5e876f11740a6888713ae183430385ff004a2a2c5358a5d26b62a3c38a83012266077c257920d15221b6c52693430d520b3c1d290332042261c79b90110bc20a0c84d83591ee105365419125029a0edc8fa848da26649c21dbc887076d0536443814d076f067c4fa414d93de2a0c892853113ae219425685ad089a12444e687b727421edc24883b7095a16b42e786e9091a15ac0a885cd029a25242c08935080e44cc4a8448d89220edc4e98569080e12b42d685cf0b9a05344a4894d0b0224742468939017e053c8b583bb138d274e4ef912713a527361db9133147512461cd83b7095a16b4899923d138e02fc2b585cd12922474248848d0dd2254698a8a3c876f12b4377857b27460e6c1db923d017e12444a4939b0ad627322bdc4ad0b5a14cc29e85cd234a3322298c88713ae29842bd913314b249c451f8a810dde0edc3db88650a6220fc4d789510b9a15ac4ea457b93ae12e4536912714f514c62ed85a90af616bc87485309d67051409c8eb2885701b4330842aa3d71eec43a945c950747ac54153358af211124f7d1eb13de2a0a8f5c1a323d54c8e99c8a10a3531eec43a91a893df221c4f789f5110e27bc0cc89d0a62b449c52349ef93de44969a0819f13cd27e63dd91a893df275c89992710bb627bc1f4851126ae0074017802b004a44940cf89f9143201e41d487dd28ca15ac4df52718f762a249388de6a24b28544f085db22494c461c3949a95131eec43a918494ff02bc36e4531951229fc2988a90a4e73d547a0823b1d8544564319114a3ab06948ea4b378fbe173c2268b36a39f473c4df526b831a26fa1a4c349293549a67ae8f930466400292ec2b901e547ae0ce89be93f312cc25c89f9224e2842541c9b3033226da4f7c9ef141216f42db8a8293df16bc4f7510b8b4a20a24ecc7bb281d221e8f5910b110e276290fc79d118527664ee89df26b626fc0cd89b2910f47ac88589d70b9e27742bb8a01137e27640af850b0b6e487c4d9908b060227544f0844d0fbe221a90fc19b137d483643188691521221e4438dc6a22b0e8c88a49ef8b6216ac4f751f5833e28628f5d10b23ab067c4df51d387da159ca7891b102b2504a8e7c1a1136d470e2bb9400a24f13e48f5510ba24e442a88ac7e10dd220f2885d10b032e2854180911495070f94541510b803a00bc0158025032e2864885857700f223244d481a1117626dc9ad908b1422371c4fe5127a24e06340cb89e695072a2495a8a8293df0f9400e802f005600944f792b51429449e8939114a29f1eec43a8c96a24f21dc0cb81a117aa50544db859107824d6c99f512583322a2288ac1a52669442e0d28a0894030f9400e802f02864b224ebca0113ad43a63f4909a9403065c50050a38ace0e049ed509b8bb2059c8ea50358d0e188c35a90a325993d1634b92d09d3b164c9a34e938b8e33ba712c5c10bc53366366938c9987170c2f14cc18c36108c01d4cbf8aee21dc3ec497d880e0fb44be4cbd810e507a65dc63b28ad32e623b80b4996f163c2534cb59bea32ce0818dcc995f024c92e9246995b2fcc5fa83ed17f132ae04993d1248d0dde1bb83e52569257e33f877c926f173c25584070a1616cc1f68937122a41aa1bbc57306ed06ae0d5864712bd32a626584b319b1329e74f81591c2132962e480ea99470bb433f87849943069457f4c9f876e4e8a64ec9ad124646c264dccfd0e9d31ce254915097d3168c2424bdb90f247d25a4c4fb05c927164e28be8968f237448e86e9097a49aa59ec2a705dd2cee25786a90fba526c3748839132d2cde4439212872f0e5c59d819717b92a5e076912e872f31cc1cb8aff166e170c8428a96966f245c59e8aff0b762d1c1c386a917b6326c5a4949b132e23744648b36993721dc90b4bdb952e2bfa1cbc397210a065c29c439798e6065c1cb4ab3808a38940a2439797761c8448b85c30dc2))))) (q (q (q (ReplayFast.packedGroup 6 0x40cc6bf45f580ea08b483f42d1806a06f4459889720a234ec45a89471156430430f92e51afe2e246b280550c8a422403982d10cc90e4e6998035037217d46b581bd116622d444b894719e60e4c6bd861f0ede414469d820917124b946bf507f88ba11dc4fa8d7687270e4c02a8fc4872735ac0848035037a22cc44b807102b20e4a819c035037a22ac8608cf91f8b07c46b24cf984f64bb2679c035037a22d44a3858d0a8a35e42f1912b0f471d1c21286688beb34cc01a807504060b6c17381e9037a35ec6b288b500aa19144a385f51af251ec3b145f58f4600d40de88b5128e22cc44b861f0bea01d41308d7d0ede167c2ce859b0b1a1994039872301fa35fc69d849925f2275407a47a3806a06f445a89470c3e01d46c186630e6e1d8e1308d7c8beb00d439087a31afa188c2fa8d7b037a22d44a38cf30ec61de46bf8d790c864baa679c5f51af61e8c6be86230e4216342a285e30eca4b746bf45f58b1a15143ba87770bc506f603a822d206e189c30f8d810f9e35ea093c64d21d101d60938075006a438203accf3037a049c3e98d7b19f201d4177820103d209b46998d65211222e445685f5294101d603a8cf3024e16342a287790bc933e603a81270b1a151409085e48edf143c83f40758ede34cc0de8627006a01d42fa81c10fea22c484691408edf080409340418a1e1454020407599e6049c3e98d7b0ede01d46bc8d7d0e723f140de862719f101d603a8cf3024e153c3bc88830092048423b82ef016e4db428140758ede35f40938cf30fa635ec7e281bd0c4e35dc03a90e50d5a33e698f8cf88edf049c67987d31af61dbc44186e108ba40cc6bb90e5824e3f140de862721ca228c4b3866708464382872ca3121c30804699503399e6049c3b786e121c23f140de86270b3a154431a84750dba35e43488d7f10ae1cb43318963115a070418f83191ae240cc6b74fc58c8a35d60f48d6499f352941c94cf3837a154409387990a8a080c3ec4a8b88462a2a3d1c58d0a8a1dbc8ef41bd9b0206f431991e70602049c0de90e11b021f3c28787cd1b06208c87582011aee35ec30f854f0a8a34cc22284230f46070467988b510da54123d1d1271ae106f66c081bd1f8a35c409387a31436167c2a98cb1a96e26ca3d1c5450732206485941bd837a360203acd77007a35ec093854f0a8a40dc10081e9116634cc2228d65112e108c02a8cb1034a01d2093cd6b2252049c6c088231afa08f40dec1370f9a360a093cd6b037a08f46be85f5024d0e4e6b68d40824f438431391290a26070445588b121ca42343d187f51ada0e4c6a08335024e35bc1e995131ae91e8e28790eb1aee144c6b68d410a321e8c67c8789103a35bc6c1951307aa35d28a0c5130a2a1e7c1858d6e837b04dc6c185f5037a44ae3e98d7a8beb0c64a268d6e837b189c6b581bd116a251c44688b1211a04dc6c191292256271440e8d7d0a1e1cec35a86bb0be617d422e86650f4610641f691b51aed44ae3fa839922530f646b851278a2a0c4418f8d6f11ae3602892c7d31b0543a628985110c564732870c50f007a43ac6bb50c581fa01ca84dc087017141fe20c8423084a35dca028d78a0a3014c07f80729adb0114a3f4823904635b2819c5130a2a0d0c1875011807e144428a8093280d3f1612082351af9151e2a2854689a7040422f84d29e6f191c96f8eb3a8461bd2710c643006a109492190369adb18cc8f34d538bf217ec38b4d0d899a13446864d238aca4382685cd0b0992131456e4d0b95b213446854cc98b1e127a569c41923892aa60df908f1fc9249e2e085c3256d0d66569886910da2b542e18ad086af0d641ab44d39502107c484892709a5290e44187cb106128fe15a93b694374ab45548b11034e2a4a4f5c41d13e9271e4e38fab0e6e3ec24e3c7250e563ea22ddc16723950fee1fd91c129a506768e391ac832b00bc2dd89c7032a290c273819c832b06544e38a43005e0fa41f384a101c2286a4e3c02f0b7626ee27191548b7700bc66489bb138e28fc26b85c10bd221cc2dd8194938f11744dd8cc9005e00740158877298a139405a49bb9992297c0cac9bb138e06544f54cc99486067c4f54cbf8846388250dca1b031627aa0cec9bb033a27aa5c4c093022a1264031925c8763186432183b122de19925a0c76524492b0e3f7943490f321e45614ad790e244aa548c3bf255d2a2e01b9478948f0b4452349f5807a27d24dcc5b913712a0e2de931086ef21ec1bb434787660d1a1f8c03d07e12a063108fc48f3f0c643cf4a7f90c645ca53dc745291129b643b907e943b18a450e49e78466279a535c7bb197d049e18d812694d31a44a8b4a6790ee5052532c1152999189608893ce8077189401d4a6385624efa2d8c5b11a4529869a4802e94bf4d2c017409f8b36027a051c0a327811a8605186a0931317144c44a5da3a200ba52cd33d005d2936894802e949313e49ea45378b9e14da523c0c5228128f64348d6c94772e249f74a278bb64dea512c5b323d1288e2e4943e9443021c930487f8b8621fa50fc5bf2701287601e83f2942b0f2c0ef80672189280601f91be93fb00fc04b932093eb18a491981be93df0124875848124a647124f3c273011e4c024dfc34d026241820d1c1a315e22ebc0ca8c608347068c555819d1625068e0d189be93c3279c56b89e11535) (ReplayFast.packedGroup 6 0x492a0c3c18717862c72641cf5d05023cd263ec56f24c931e68df8015248d2f0e0cc8c7c831700548c14187830e062c5b14339898a0ce49094bc1a50e051a5b5c01722d118b62b9862d0f5e1f625b0c18f17a118b6317862d19dd2d3e0c58b2e96330e747ef4329865228ac58c8b03033e2d8a58cc32914560694a7b48f196be2cdc5b0484583762852196c0570c8a09e47b043298b222f544d983290b222f543f7832d0fb730b42b0c1a5160d0cb63f787eb20760ca467a83810fc60e54196886b034a15844bb8b048ac321147e382f316090cb63f787eb20760ca42c88bd519ea0e043f183950fda30744bb82f3108a21241e08fc31f8e2fec1ef8d3116310ca619481970b222f543f7819f17010ca62c88bd5065233d41c087e30fde0e543f585612076065c0cf832d12ee2dc2196c59117aa065c0cf87ef0fd640ec1c087ed10920f043ed833f1f8623c44758b71065a34c45aa47db8b222f541798b708ac316445ea89b28a3f04f458843a18cae105a194c39b06520e7c1d087e30fde0e5467a83810fd640ec4bb85a50b222f5428f85610302037c50d456197de2d340cc8cce8a3f2f040cf8c82865316445ea832887af21dc943432999ea0e045b5851f0fb62d3c3f787eb20760e6c3f183950b4a16440bf8181246e157493287cd17860ca41eb856097870f5c7e34b4f87421fbc5a78bc28fb70e843f787db178628ac5a7c19f19151f6e5b5839b0b4a16440c08bd50fde1f6c6158d0503322dfa3edc3a519ea1fbc3ed8a1b07ae037c8518b4e8a3f0e6c2d2854d02fe147a2b0c8550a970c0c79a451f8b4a1fbc67a8381074234cc2b0854b07361f6c1d58bc3191216f409f879d0a3e0c9c42c8869134a31e2699c54d073615bc0bf89b296d71fbc60a819716d50e863f783a70742062460a4cf599ea34cc3f1859117aa35026b5c28305123cca6b2c197165d3536792828f1f1d35060cf8c929a7718dc9274d3399ea1fbc3f18d33032e2e12699ccf50fde1fac81d87e319e60e5469982f3032e2dd2699c7e3032e2dd43f687e30fde1f6c1ce90591f7a23c442483c111d63f0c1968b591a630a3c1428e47290e3d3267ac7e30b2233d467bc1a5162933d65ea8c6299e70db49f84ceb870e0dcc6024ce789ae11448bb483b8752448c41d4cc18d522f7a4b8c4e511e924d61dd91ae91630abca404823855652023d1c3a50752339a3cfc62f1dcd1dbe13f82d88ec7217c63445f59a92371428c8dbe8a231f3c416450989321d8497c404184ea4b9a01dc03b1a9a07ec01d8d4d03fa01046bd42d1914625c44b392c30cc901060208d6b1a6600ec6a682d1008e098c3b791f91ada43bc900907303c635f46a086171b0235dc6b2873b1982191421fd4370cc9100639093ae85a3167c2ce85130a2a0b44185836685a3144c28a830f1ade35c401d8d4d0a1e011c168831302923502168c2d11a6600ec6a691f91afa35c40208d6b03fa35ec200873b0ede33d467583db06e6360c43d8cf68803143c2a78545088a111c23b91a685a300ec0fd8d4c808300ec0fa8d4c807700ec6a0804105a106f63b686da807714246bd82d1007200ec69d84011ad606f445590c100ea1d8a200c20105a101d6322946c8077100401d8d81007214246bd861f05a201d40dc81bd116a251c10081ef1ad63594322843f1046436c6be443f84d611ec95d440188021424168854f0a8a10fc01f82d10222461a200c2d10072080416881bd08021d8a0e1c043284d00ee2fa8075045a00e42848d7b0c3e0c8c0e188b311460b443cf85111aee00ec20e811f1af1144616880750a2214542008d65036601749bb479f8bea047416845f580ea08b401c85091af6187c19181c305a217d46bb879f1aca0804200c5091af619141688043116a251c45590c10a1e35aca368d3b0f46100420c84390e961d1c6bc47a38c0240423cfc1ef05a11d8e0f78d648e97187c32286648beb01d411680390a1235ec30f8323038622cc45188ab21820b4401d8419040207bc6b58d650c8a51b469d803f230d142610382d0872722cc451907885a30b446b582031a6635ec3b78d7b1a6600d40de88b5128e187c1688d6b00ea14246bc83931afe190c33287230ec514266998035037a22d44a382d11ad601d41308d7d28f635d21c9cd7b0a1234cc1c980fd1a750e4e1688d6b0eca35ec28480fb072617d491245099a6600d40de88b3112e0b446b585090ede34ca284c07300aa35d2168cd33006a06f445588b52182251c1688d790a1235fc67c8d6503e235ec30f842525c9142669982d11af200d40de88b5128e14243d18d7a8c97069403b45099a660b446bc810d006a06f445988970a1e193428490e90366006c6b2805500e6106420f91431aed142669982d11af200d40de88b311460e4c03a850f0a9e15146be8a811aee18bc024840126e202bc50d42d19a6600d40de88ad11a622cc44b88b1211a22ac86084a905a21dbc6bd8cf3206634ec02980ff00e215b47e28d7b00ea08b4698850928da09e43258649039e0b640a8893512fe1d2c6be873f22491d2e6bd864d0dce1a94874874b0f9e06dc4348d810f3e35ba819cd3305a21dbc6bd8cf30eba10641c98499022a1412679cd3305a21dbc6798d7a85a334cc01a81bd1166225c8288d3b072604541688d7b0bea40cc83fc75d244940ce6bd8d3319e7)) (q (ReplayFast.packedGroup 6 0x2de41b8815f0b6e145c2858147072a3a7c09f88f116cd2de65c18b8516fa2de44be8b7a865f1d34197819f032e1eec42c91851aca46b48a48baf16aa0b3c5b88b810a2e051c5b1813f05e6442498883072076054c0b186050c164a2c0be531185ce39e2884c37122063d3c1c8820d1ce52d0e305871886f31b64884432f833e1d340cb8baf065e0de45d8886f235a45249888b55059e2e0428b8b4305ce051c7434b4386e2440c7a7820d07223d721bccb8116860de2989c0e128752d0e3ef837102be16dc2858b37173e05bc89c8b8a86f32dc45c0839d26262d541bc8b43015e2e52989cb8106e2057c3dd85b70a160f043068b9f166e2e544ed89dd015a44b2197c74d22660cba988c13f16c50cbe0cb83bf16e22d541d2910717621eec8c28517028e2d8c3e6832ea61303844d3474d8e9a065c4d9857710ee38940c48b24a5f30dc41c38b849c4b13c4712474d8e9a4be48d686e7032e0624596886d1656454427b84e516462c9ca78813f16394be60cb8189165e21a45964d65975e21a45d8474d8e9a33ce18089b291fb13143a7474d833e4be498481891aca1eec1c38197165a2cac167887729de51741cd86e707c21aa447d88fd1176260c7b08cf30e994c2697c819f0312065c58d85cd16554bfe354874ca5f3067c2db850b0312065c5908b2f165a2cac0af8371166e21dc9388b26a5e321dc3898ccf0b4246aa52bc37f14ad4bae45d89150d523d8428c8582a5cf1b3433b87849937326c1f052dd81b201aa96bc3bf24794abe8609088a4f349e4135529b8126048a942c01529c149ce26e85eaa4e31394a62526b8f76427e959909e993f1edc64f525da70e140a929c58f0b4220b2925c72d1f150de60af85bd06f1483ea3491aaa32b21ec8db5193807e02221bcd1d913460de28b4c32926651b2e35f86caa28b08dc7da42ff85fe266a889d1f31c7d349e253802e90af1eec42b4c45814e444a5c9cb93032e3112679c7990cc229aa4dcc9b92262483a678c0a306ad15fe8c9857f2329118637487dd0b721aa422688391226265c2304cdb99b6349c3768ce899b71bac66d4ceb8be6084a59acb350da22d9a3cac5d906160c1ca26879529d129f6185831494ef1bf4a194a73836e06c418a4a71870233ca52dcceb18220dc46784a5796ce0e1c581442981c2139c214801b0ca12956632885f18c5294e19b882a8853139c070842914a2156c8b485a123a2492c2d19329249e1c1438083c503012946070924f0e0a1c048a24a4f94a6067c4f6442981c2139c29e84290ca1278e01f81228ca347441769249024516c691d8451003d14f6380924e8853006c07084e70bb210a4091825d0a7a154c2ad91690b1e1684228942a8a7b4d541c84429a49e1c14070935f24a615342ad855d22d2163c2d1845103020f1492e84290a53276c0cb8a068853491437389e30c0246641cd806d0c26081c93085b1285a51bc29487d914a221645278569097e4a0c328894d0a7a1edc488842907da296a4f1c1a513c5293e5398a71149e123452a4a518036008c53e8a7714a2123452b5261834a26f292ec38f2305494e927870501c24512927c0e109ce128c4ae85a328bd492e070803124ae4d7491d52438b260d9a76ece5d06423b72838c50f24a250aa763d27320e208d47635071a0e23bba6afcd3f1aaa0c6c6af52338d921b3c95a9041009a44dc8e2522fa7324804415521f93de110a906c035240d007e00a801f0175481e02a8645245d47d66fa82351bd147c67188ecf04e63afa8f4cf5b04fe38f28e0c3670b46470400751df8fd20d9a8ebc0372a2947461f491c0a39f46bc15f45ed8bda17bc37a5071a4e608c476a4ec79eaa08bc7c44e3fa72a38fc9ec8f929c7f41c41188ede893f0f9c1f4849f005d1e2e3c58e3f239e08c411f8ec6a39f3b6411c8eba9c7f1e2c90382411c7d45de04b9176a39b025c11451cb8a9253ea691c5b31a451ea62e387e50f5220b28e0c3e722d200ba8d7c705005e4cb28c1c029263924ee2e7893aa2f3009c00c80baa25744ac72e5177807e02ea84ac2791e41061e0c39094a2e7143ca6d516f9d9644d476f516989ce1282663c01b005a052a5a5c0e5089104e66638bed02722d2a8a5c22329024506050817c8a5f171c2974b45968a33ba89ac22f04663c6a413c6910ea6209a1e8c01902620f42895ce5b0466399a894c027003202ca741c63b218d39d611b8e829cb739d4738823d1cb528962268a248b03160485951278e36354c8eb5125804e4a6a865c6052195447e3dd8850a1ef1eec1948850a1d317142b98ceea1cb03148a550e18aee179286dc8ef06f64bc2846c451223d41e63f1886f105d40ce3f78368844b089c350822502d6169a808d03f00193f1e2bc87bb10ea44d27e2c7912a2532569a88c9507193d863548869100916ee1df85ba9e9b1c8c97f4ee7813a03ca0ebc07103ae4bb26dfc0e11365360e0ac80709b032c442628b129aff2c4c58086ed161935f662381a5161535ee2fc93089af31e943cb4d778226491a6bacce519be35c64348ce09adf21b45204d418fa65312531c1b514c64c9a699c5730abd018603090f699cb21ac4368ce49a6308cc07f827313ce34168f882d88b0b16142c394eb08c933d695d8e10999f13949c9433990ce0ce2645c26b0f1604da644d265028d2f0e3f587ed1332) (q (ReplayFast.packedGroup 6 0x2ea44348baa91fb14aca16847d8a561eb42e3850f0bb2059c3f4847d105a20a41c790c324660fda478c55d03e21f62454d2ab19152106250802e8a5b379c1df8399293e16ec54886a10d3a089c829801716d60c2c29685fd0f26458c1ff45b78fa608222c3c6a911f91496336878288fb17640b387e908f9109e0d981b505790dc6376942e865f430c36e43278a9a05f20b8c32f0bc9035601780d482df1ef43dc8cd8827f04fc0b7819713664d6c213414da35e0fa48f1802e827f05bc09f8577222e05bc09f814d02e2065c1b8935b23860c9c0cd89bb153a2ab458d8aa511921f740af8b7c86e34d6c2924171832e05bc09f81710a3a470c9ad832711e217449ad850b0fba066c4dd8a9d15422a9446487b70aca31bc20389ab153224e40a7936a864f066c5514171832e05bc09f935b029a149209fc16f029a33fc0b8819f032e2e041b885b716e20c9c0cb8b710b0e2e546818b8107461f8443d8a1b16c6292409f9059159e2e2a2c3c19717020dc42db8b710b0e0c9e3cc832716c5161e2e489db13ba21ec88685a50fca25b450d91b7015a029c8a394b682e305bc67f814d1a06065c0cf8b6306fe04fc28b814710f62dc41d48d4d172a286c5c28b5512ea05c48ab8b8a82e31edc8fb89291266237445481710b0e21046378d2a92eb0e3c17589749a9b21ec3678a1b09e6328a696c83d14f234ae373924f173d340e0cb8d0299ff33fc0cb819f16e1340e0cf8bb299ff05340cb819f17662ec42468b6296a733fc5a94d0195f621ac57a4cff90be219467f4b539a0621ac680416f82de0c045a94ce788d602e25aec51716b92d4e5a98ccc85ff0eb443182cf05fd2d4e5a9814d032e067c5d98b5516c62dc46958863059e266c1bf912299b7266c4d88901059e0eb41f04b5382de0c045a98ccd832e067c5d74b85a266286a5a9c16f029a2d4c180886310da065c5d94b5382de0c045a9814d032e067c5c08bb316e22dee9148b6296a705bc595c3011647286c590d13313652c6e0cb8a9e9243170467348e3999a4f7a17fc2ff07c114960cd8aae82df14940b789208a4b05bc292819b11c6065c54e48e3832e123454d452582de05340cd8197155d0bde0b383bb11c505be17b8b2b0aee2d4c0cb818925f205bc5da8b85165e057c66d416f8aee422c0c481970b6e1f74590815f02de2cb45cb935f17422dcc49d89a9119105be0af885f0fba15dc8458189032e17442db850b0a4a2c9459d921302de2c9c4cb8b2311ba24fc443844b22222c6a292c3a30a4a16dc9af8b5f90be2dec5af4b2197062d645904cdb8fc24d7c5d1908b222a2e645bec93b13512dee59d90db16dd2d6642f935f16fa422c59d8b7a96a72cac2bb82f7029a16dc285819703124be45c38bb9176e2cc40af886926be2e948458b3723912cae17b814d032e067c5d88bb317020e8c2928b6285ef053417b48b7913e0322292c85f070e16dc3ce8525116d2c7e3e98442938b448c44342f78312065c595857721160bdc5978b7517722ed45cc935f22660ea43db88630e36336c5d18b5914fe466c25782cf135a2e3c4c184f726fa3e8c17389c485ef15dc84585b7070e34b458f935f22660bdc5b9848d16c90bde1c385b716a2221c4d488bb05ee2a0c3ce86a916bd2d4642f8b5116762d4a695c3ad07522d3258fcb2d163e34ac5924d2d8a2e2edc5988b9b10d24d7c89986a9174a1c6c5ad84af0dda0b3ca4b874f12fa02fc4c08b9126aa4bac27b815325123a92595c189033e065c6948b7117662ec45958baf11920ea41c3913313622d5448093f69a57232435483489a5334b4694886b10be34aa2fbc407095624742fb48ff8d0223fa5bcc70121f9221620384ab11092d9e17492e696bb04fc09c4b4b87822d7491b802f16952d761e0860d01da15740c14b3590a61fb4a43499f933e379a58ece411c363cf24e7cd4d1c81215642a88530aba52724e5c3c1058527268c2899f877e15748b54369877e059c1b449759d3e0f7c73d49738e3a26dc8a0438388d611e42d3414d829a25d40c4819712e60e0c2bb944b0f324d6c0cd85b715362a741938a9e92e70ca499986e723862f6c43a87bb230a147458e8b23164e267c592438386524ccc380802f10ea0dac1c1837f070e295c59a89c912e620aa4bac14d1686065c4ba832926661c0401785b716ba2d9c3cc89731392273c19389ca96cf0ca499987010dce3f1ca0c819f16c62e7c5c5899f17292d762db8b5d0f32067c5b18b71064e2e025aec3950a2e051c0cf8b63243a2d72193c13f064d2d760cb8bb0968721d451bc7bb230a26ca4cfc13f29e1266639e8f8891bf18145a145358e2600bc4cc45339c4e46aa193c2f3208a0c9c46f85350a6628da3a6cf2f0e6e3cc2197c59302f905360a6832f032e1d340cd8aaa8e9b065c3a684278336109a3a6c3010e9925d61b8837f16b91d363a688691243065c478c19b15591d3618081970e9a420ca6e887703362f54a628aad153e16442e084a923562a8c37386a91b8e267c3a7474d8782299a213c18915290cbe50d814d8b6e1d3419794dd060215dc43b935f242e38942f58bd5095216448d586e7032e0534478886917462e3c5cc91b1080e15941f6892112ea244439b842691e321dc2bb8e250bd612a45ea859123561b9c0cb88f1029b2e845c6814d172d23c643b91ab0dce) (ReplayFast.packedGroup 6 0x31c55a40c18182030c5fb4b7599e62dd25c5cbc7178a0fb45e54b8798d230043768c568a9709bc13982750a952e0e4c5822a87570eac1e18fde9703335479a4b778f7615dc5bb83fb20023fac3548aee96ff1eeca46909e96eb2dd45c089b3179e2f1c5bf8bd097032dd40c693f9162a2c4c5858b7f8d522ddc8004b7b95b614047fa4b778f7615dc84f4b7593662dbc943921716ee2f3c5e38bd117962dd45e24b77831a2c5458b8b131616531440384e516192dd635483ed20024f8c7f54b718b72513a5b7cb6d1562068457e4b6d832206345494b698dc21ac48004b65820604245b1ccf51ca92d7e56586eb15692d6e58086eb162d1ac65ad8be718921ac46334b5b96b628a43568c4a96b71aac6604b598e5e3ff253ac26b14ea2d5663d90f296a3318c9f48c4696831864a804b3ba256396c1178e74966f050ca3093b8966300fc8b280b2965f16245534b2d845a0e62594d411065d16263ee8588964f09bc7374b258166025c04a836495af08b405c4aaf845a470c05c4aab85023cf2225c50f08952a8e27b8122953f1eb40a3421fa0ea087a54ec2191dcd2a6e25a857e953304a4932457f8ada1edc2bf4461895e11822bfc6e9080e15fa2a5d0050a96395254ac45109b648ec6224a839f060c5c76f4a81805e03848e88a6094ff1a3402a8647050a074ca1186f294bb00a49474a5b817217149464a57875214c20d5c1ab1181288666c86cd1403076c8e749f1859e29fc1d69122843f087c1b248fb895e23ea1d8c723076127760248cb8900f16e440349db8c8e4fd23d1c7e10f45273624f925491e3153447849a385da23fa4c3ca7114b521ce30c8f4c89a700dc269411b82362d022dec72d0b7905361f3814c86d31fbc1b4458190e616024a8c035111124d63dc8d7892670444500492b806e2a022cac0492a15027e2ca809e91fb46b437b86fb28e200bc19b48fb90d2525a447c4f112a1215601c945a900f217c59d47a3876627c233ac08f2a2106be30f81ae84cb099441545bd85124bf22dbc1b5297d16262b393da8a5b16fc2b7826b012e4ffa24dc33b088d112e81f93fe844341d4996822087eb12241478f36870f1cec7fe437f8f7e503a1b8c3c101d50d1e8a38934867f059c24d419f889a2eba0a6c5ff0c2205320cdcad70ee229720cbc3c10e06037c42a413f87ce0fa469340eb97864362040c13f03360204075888126b64a1c55340eb8102067c0cb813f1366286c5d389dd13b603ac19f8347176214ac95a887b009a23f41e2912c868f065c0cf8b71033e065c4d98b55067e2ecc1c3885f0fba0eb450d8d2d135222ec54186a5136224042b989db13ba1edc1a3867f05da1dfc3738b7b07c22e041649103015e2e541b88b9f089a2a445c59245144202fc20290d086e303849aa89e324ad0d1e27984f909ce2e545c58c6f173d0cfe2b989db13ba16220c4c8750f7619d43d3892b22d103ae0cf8197027e2e9c50d89b30102453c5c28bb316e203ac1a38bb081d7067c0cb89b30102453c5d98b8517022dc442f8b7a810306240cd8197027e03ac040415fa7ba3d82075c30101d616fc94382e517aa2164254815f152a2cb45978b3120c613945928461164d057e0af928710b216fc5ea833f176e2dcc5c1922916c90cfe94388590b7e2f5419f8a9f153a2abc9148a9a867f0c0417284a9250e21642df8bd522a61a8c1b88b77170e0e7419f4371a2a64d7c97c83f522a64d7c2bb85bd16b22d7c91489cd08c22dba19fcbb916d22ddc5cd8b8705e6371c4d1833e82bf4a1c42c85bf17aa0c040af837116ae2edc5b987a315562ed49af91530d461f745d08b9715222e321b8c15f0b7e2f541808a5706e22a7454c82ff155d0dc61808a57250e21642df8bd526be454c351837106fe0fd65518b7486ff16f45a88887135222ec54186a905fe2db21b8cb7716b62e945cd8b91059e0e94376888f2361057e2df8bd5060244cc1dd8aad153a2abc91b85bd130e1e6463e40eb86022ea45948bab154e24cc1c385bd26be454c5ce8b930d522cec5d694dd10ee2f545bf859102be2cdc8d589271b9102060cf8197174e33340cf819716e202045d98b6310c626cc0cf819706fe48a417f8b81170a2d52040c7bb032e067c5b8857313b6277450d89b3199a307c5aa82cf074a2d8c194833d06fe2ec46b285bd07c223e447d891d11760dc40758b951b8e2e040b383bf29ca14b4936912d05ce02040e285b686e32ec43cc880717021f34a7240eb8b8a143c2ec926507ea373c0b181291716169c075855f08962e7c2028370983f037c1e081810b26307a64ec881250d31fe1949452924f21dc3dd85772566249a19ed2b507ca14ac3d685c70ae61eec88291ad0fc621bca31862d0fb220b4348833d18fe35e4a16861498ff0d0c66245898f7621d48b4944b0cea16223d7c02f09ce127a33ac5730f5e19d43ec4baf8956457a5d1c3c7190e3f7a5ccc35f229a0d925c7c2ad0e3d2dee0cb8b7a926b059c1dd8c7f12692df695a83e50a561eb42e390932466257a58dc86d10d62bda29ace230a692b3e3809332954b03ac3f99075208250c2551cba317322e3c550c3a923350d1e95a83e50a561eb42e3942d17022d8c914834710b2218c3738baf212619fc17692330ef910a606b842895231bbc64e8a7892eb1bbc2bd94d692db143ca0890ce9267)))) (q (q (ReplayFast.packedGroup 6 0x83e2448c5281e7384407980c71b7236f41078b690fea170c3f4882d145250ac4178633008e085636f86971c7d083e07880f31f26085494391b51fd6045472a84e5018e0cd411683ab1eba09cc10788c72142177c8008267035a3be22efc0f3018e0cd42ef43ab818e0864656827904fe3cd421d9004842b26147fa91b51fd6107c61e87470e6a1d047fe9005200218ac34891510db503ce07880f316d2170c09085e881e70b9c078c2151f260eac56287f10bc608547c983ab158a2d8c7fa80b9140e28240638e1101fe395404980b5002a011c4728c3b09be1a0454e80f301e2082413582f703b61b3483a48e580de2c422f1c3ab158a08547c982d718c10eae05c83ab042a3e4c0638335045a239455f85e30e42288427a8ff52576285472a8f5d041e09cc6824a21a9c60eaa2f1c8e5157e08b41d582151f26031c19a8ac714422e5c5c08f5d2576099c72a8ef9041e09cc4638ab52142178c21c81bf1fd52e0647280c7158e08547c9821917012e5e11682151f26031c19a8b9704323d7495d803f04ce39548e28ef9041e3fac1aa81be91cb08547c983ab0fe34aec47243ab817238441d592110fe1285610e8255016a40040248a148fe338441d58419045a08547c980c7066a2e8455f8ac70fe209b410c8f5d1442099c77c803516f6395493e8feb037e4c2c4558009216242ba5bdd051261e083a510d0010d522b242e194b08bc715d47fa85e3095e163c9318ac1081a47f23f8ce1117422b1c10a8b811f250eae1d58b7b042a3e4c5ce84e3005e031c04980b5002a006c023924701e2086417b83bb04d61fc45104b7b842a3e4c11680c7066a2dec2438ba1157e2af45cb826d04323d745d18e55012649f405a8feb008a0fb450f8aa69747014c107808f29452e8610a81091f252e764c28ff5236a2d8c7f58abf157a0fb45534b97958e2e061678ab496b309cc7ae421581720ba450d8215017111060fa8ef8842b0984063833516b2091c0fa8b651c223d7480082db045a3be44e088ab21620854045808f016a395400a8049088235da5acc25916f6031c19a824716ca38445ac8b651c223d74800822d1df227045c088ab1166401485888a3042a022c04780b51caa012424c8feb12563fd25b2d0011eba1a2c116820503d63ff479a92bb0c8a43e472a4b59958e30f40378b12942b117c7f54937926e3ff22efcf5d045a1a942ef826b118e078c0fe81fb21be3cd47fe90891c2124de03a8f3484fb159449b4163893241ea063c0c704fa058a4adcbf517ee12ac5f9427da6b6484494383ab04fa2d647c9885385d202e21d5d2871caa2e8413ecabf15262af455383ed1fd6456c5d14163818e0eac429827d01be2fec06c82ed1f26152c7ae9487136e058a13ece5510a630b406383ab05da3e4c13e819718ca2e5c60e427d9b722fec13e827304fe09e47ef8f5d200a3cd44b986590a9a157450a4853958a214c7c9895b16b3042467a495b90a63e4c56288e582063952429c0b905d2031a3cfd0c121910a8e02c803f248e137c8c3420d99ae334c1f68cdc82c7180c80281df04f63cd2063c3ab041a0a8c90b92870f3e4d7c0638b9d01be212c42991ff11ca058c6268c271616305c6218c350fc22a6a472d35f005e15340aa815321664ddc5b44163805e243c0be8163249238448da92891fd63a7c0ac8b0516124ec48cd8b0c90a70b741808b68818f0a8c90b92870f3e149c063479f989230f462d83ed1fd6456c4728ca71625149e06f83c12411031e1519217250e4d7c2938f93059e2fd45f98bf919a20fb47fa8feb018e1e7c5ac452792b6149c429817c92b7153485982e716d1214e2c98bd490974d8c61983a918290a8e1518f9310962d94563484b85463e4c425885312b60f4c7ef495b81da2dec15d90050e5e1a0c7fe48539f263954904810307822b2c55d85e795262ae48368ab68547256c4258ba516f615d42f390b30b222da4116885317560a8c7ef9363160e068455d4bab84da05cc72a9209054a0a5c14e90051eba3cd4047884f00ae232c44f80d101921ba45d3c1a1162d214e1e09209054e214a5d2c0ed17492d6e5ad8bf1073a2fba5bbd4911ff92d6e1cf83a51829212e425895b958e240e0d08b129097212c7c988fb859e0b5c55a484b96b62dec5ce85750bce42cc2c88593120602fc5cf88fb1096463c42848fb957e2b0447d8ac890972e744ad884b2009256e0d08d7e909736e4425895b1aed240e72a920902fa2e7c95f8f350506240c7ae4b5b974a2ddc1e28fdf173e2d6c80289b70606320a5adcb5f03422d6a5bbcba5174e2ddc7fa8bab0992130455e4b77974e12642c08b7717572c2c5d4c1a1157d2dde9438b76974f15d49394ba5a50e39544718ba1157e2a4c5538abd07da3fac1008ba391ca329a5d0c0fd29c638425cfcb0103422ad25cec71b200a2e6e5c386e90dd62fda106c3ab188e286c616820d183a0e747ef83c118ca2e5e588906d181908366168c6117f60b3c7c9820d05ce2f92106c22d041a1ab47ae939d20012e5634f9486970308b412c82611df240044e0872311563ff486090b103da2e025c8d2b91a1e130468e4b8d89822b925bac203040207d40f48ffd1c223be479a861f259a49043a543ab96ea0eac63f8ba28a7715dc29d945296c7041c0868b62818f2fd45808bf723a62fca061c0c11582) (ReplayFast.packedGroup 6 0x3cc0908113023a3fd472a8e11018e4a9c0fc8f5d1ffa186439c842525aa078479a40c79c223be4063822d046e3d7404b92a50176401402484d31fd503ce045900100fa02e41238b650172096477c82471eba08b42ed8e11018e00d47fa89c1115622cc858889701e63954029884f200a1d942838419218903ce05c822d04b23be44e088b5128e22ac85890c10c46091c7ae927d02363fac80288bd19aa141c79a841903da28547fe408b811603cc08f90011f263fd43a0807d040e1e146248087097e30f2079c08b007e01f405c80b5012e03cc135408b9f26400403e8e110d1e4a9c0238f5d24d21a2c0458a211fea1d040f38ffd0c32109454e8a3983c63cd20f3d0011f2601f4708868f254e3d749348047011628847fa874101f6079c79a805504de2b7c16c841911aa234444a90b100e6000c9804a2181f6045472a805313ce023c13988cb113e064c064408b80fa176c05a808b0126395407f805313ce09cc465889f019205cc7b9468f9c223e4c800807d1df200d411e89c11166225c34780fb147203ec51084190c9528e608a8e5500a60694038468f9c2240047c98ef9047a270445a89471166225c451803500fa176c05c826b012e02d40248feb12563fd4347900514723ff439d94910e96414479a8b891ca928e63ae907f0a0e395420c90508d1f384411e89c1116a251c45590c10c4633e479a81f11ffa524450a43f18c3e19143a5896112c6430445681d3000240da05bcef91f2600fc35285db0952047c3479397016e3d7471f808b012628e472a900504e61d5c8ce85070dc24a7420c83f08d1f176c08f84a90d4a08b412a8f5d147240143ab92250a0e395420c843904e6023c1f8cfeb035a0fc44fa88ab0b564cc4858894b042624543478464947328e47fe861f16ea106421c92e51fd6258c45681ac96eb09d451c8ffd0e5e13fca7f84871fd641549f981ac94731da451c4b6989123cda56cd2a32501257601b861d20a248ac97248e59df2187c70880531f2600d47f5949120a24c2c44888991c7e43044a3807525ca1ffe79a825f200917be77c8f930c561da42ca86df233a3fac34b90050c523d7471f9303259d0026455800904aa42c40208f5c889f187c01a88b3116a225c4a3905125ca39543ff9004887b3be430f8e111f2600d42838757200a178c7f5949125ca25844b18967218222b444b81bf20a208b471f8e551e8a33e479a42159df23e4c3158769087a08b410a443d8b2a3fac31485db0ed2141c20c84a9006a1a9496683f113ea22ac45985ab2662430485888971296414448a8e5508ca1ffc2279005008233e47ae8f35055647ca079d0011f26176c0798ff50e8200fc9f28f5d24d21a2c21e841903fe3ff430c8a9d11c910f62ed80f31fea020c0ff878481e73e4c01f9001023e4f947ae926901e6106421e8ad91ffa395439d808f020617ba079c03f023e4f947ae8f932002141c27f80f31caa07fc4f38ffd12ba231a041c08315cf131c6864adfa1720eac7f58037258224aa4e9c9d315cd2b668008ffd0c323e4c39d80470126045405b824d1eba1a2c54e8f35171240143be92e50c8609d42818961090e4b4a54ec26f0c8a19944a388cc94ef33e4a1189da8edf03fc3b74a219f263fd41d5810d0c95285639192e2917b1c843bb87651ffa401421192e2818f3be450a8feb009212a43118e11006a270445988b5112e223406388bd0c5e3ff4212873916e922f60248e112332433420c857100e6014402980551caa3cd40f6829f117a35da063c0fb098e13449d680c70d6d285677c8e11083e281e22f89f48bdf281c16c88d511a20bf485882130bde17cc3324a0784de23924aed0df00ea23960f28f348fff1d5c91247f199aa07ac79a4457880622ac0df4125883a0fba079c1ff24ed03c60f88f34818f1a2c7ae40838106131456f408395ce132c56c407d81e2020c043807d01e2020c27c812501e6281c50480c708ae1a0491c878321d618d402489ef0d22103c208861520ea003c3d486e304aa4ddc182836688af01f407889a3010701f409280f3140e311c50480f1018e30ec22b811f022200fc7fa92f514ee020c8e28feb083a3ff4315875320ea25744e6805f22f2095466c83052381020e7fa90010f0a117c041445781e630ec03e8e1107563fd422b87691ffa52442f1c6352331115e7088457200203cc62380f100fa30ec70883ab1fea139c628844d024a3ff43be949108461b9c8cc948f23624a74803891f18c61ffc9c7445781e203cc61d807d07563fd408a8e55024a3e4c063875d200a09fc22b8bfa8757109420f8ffd0107541c7f5407d824a3e4c0798a07188e282407880c718c2178c1d58ff50e821d1c25787350fe240047fe8c51200a01f4041862b0c9a4e2495b8031233a41d4825830512690eae1d58f928fe338442f1841901e631840928f93188e03c406383350e821d1c257873520023ff462890050c564674116825504ce3d7477c803516f636fc72a45e381e631840928f93188e03c40638c3b09823fd41d5c1150756115e89789b2824b03c417680f102423fd408e811301e6311c6dc8dbd18c213042578c3b18a2458c2c785a10b46115c2f18261024a229422145e381e640044178b508bbf152c7ae43ab98c20b3c5fd40f381e203cc27d94c481e703cc078811f298903ce078921701e5)) (q (ReplayFast.packedGroup 6 0x39520d7c049085d063e0f4807c812338440488fea81e3400403e808b1ffa03c40c781f71c21063e078900500121174439896f12120bf44b590c100fa36e46de8a311fd6063c79a947b21124b7c7fa826d29860a3472a846908e6090c7ef83572901063e0f0807c81e34014004845d10e625bc850896b2162430403e8ef912a2384407887f11eb903c6004845d10e625bc8508ef912a238444b590c100fa03c479a92df1caa091c49940f19df2254470881eb00f9033e12391da81970814708408b840601f60c7807d01e23fd40458f9300123be40658ffd0e8e083c1168e3f04be356424091f31e6a39547f5826d083a06ba03ec0f11fea022c03e8009019e07ec11690051f2611746dc8dbd1df238fc2408feb007a18a413b8ffd083a0fbca1b92e484ef120c238898d06ae47cc0f989330589033e0788ff51f26401439a808b00fa002410780cf1ffa09dc7ae868d09023fac0f2841d0c3a2a7479a427781e2401410780cf0f06022c7fa8f930e6a093c5f3420f81e23fd4045800908ba3be40658ffd090227ac7f5418f83f601f2078c0c9011701f40fd808a819f07fc03e408b9df23e4c065808b0f0a40047fa8741047a01f4004845d01e23cd40678e550222063a0e7c68b04de47b4466418f821e2b1a0b1c659055a077a078c1ef00f9033e3a0810704f24b1416c903d2585032e103807c818f5024107408ba0023e4c77c823d0c4601f4004845d08ee3fac01e82071ffa1cec84788b5111a251c961866280fb3e4c0048e1100fa022c0648ff5021a12047f58037083e07f47fe87470c3a031a064c47b0011022e800807d1c22022c116926901963fd4064929704be09b479a81fd1ffa42244a0947a8193401483980c881973844004845d08ee3fac0649005252e097c1368f35151607f47fe40c99fd61884708800908ba07f47fe8091a922023651894371429022e8008f93011a3fd43a0809101162f9a048cf931c2202347fa810d20021d0400480af158e022e0458784811b400403e8e111f26002422e84771fd618840fe8ffd0e7652441688a30811707f403ece11001201f47c98ef9006a117423d84811fea3fac0868629083e27d41f7822d1c7e243444c905100e6395402a8f451e6901f6004845d1f26400477c8623047a384401a908f116a2234a549005115a234c45988a31b7236f403e8ff50e82043449586b705b23fac342868b04da11fc2378f5d25564a5c1ab80af1fbe2b1c13b80f10f0901f6004845d1f26400477c8623047a384401a908f116a2234a5490051166228c455889b216243046db8dbb095211dc7f583ef0842106c03e808b1caa03fc02989e71eba097c94b8f3504da0ac4a3681cf1fbe192419583a70a86032406789230122122a045cef91f2608f47088035211e22ac85890c11ab22e247ae8f350d16015413782111666073c15d8b1880fb002422e8f9320023be4311823d006a423c45a888d2952401445988a308ee3fac5188ffd0c9a01f41f78419143a225c45590c104d602bc34e81631caa03fc029807101162b1426b8719087609b410c82b11e6a073c58c8aba8117002422e88b5111a01f42548db71b76176c2d593310a0a25244a584870cd6022c048808d127e1a2435c9189156d022e455889b031e032a03ec7210eba1adc3439004801301f404580b70011096e0d28b0c816f098408e80b880fb00240fd8f93016e3fd45b18ef90012022c95d8e5504b63ff430f874700fa106484d822d04aa3d74139808f05b2235446882fd216233ac332407d9f263fd47fe874700124aec72a808b00fa53fc7f5841d186a30f451387830e0a47cc5ac8bf284b7081c00440b78012022c05b807c8013022c00483ab0c6e096ca879005254e011c0fc82151eba10bc0f08ffd1fea1a3472a8f351ad61cb45b443ab887a3fd47088ef9006a00240458261017203ec0898e5500a60eac20c844f1ffa110c03980490c6a224405d950f128a025c80285bd1eb9113e72a8ff5011601f43b58ccb200a41942448c43098a314a1d5c08b0012098405c843d1fea384403e83ab186a13141768c3c887b002404582158242098405c4009801247e404540099c220854004843d08323be403e844f1ffa110c02485df045a426471f45df81f6254445988970c95113e045862b089e08b471f918322f2007c76880970d2e00c436f80492471113e20c8ef9006a113c96686270f9e401a227c0fb1166225c039805501e110f620c808b1f263be401a81151caa41444488893113243044568947087a3ff430f895100ea4b9411687ff1c7d10f677c85950bde3fac11681be801310f47fa8e111f26022c03e83ab186a13145138c3d00121e0c38291f30bbe2fca004c43d1fea38441d5807d186a131461e8a271f263be410a80fb01161d4c80280091c7e23d48f940098116178c7f58bdd037e0024985443d842a022c03e85db01f6384477c85e3022a3fac72a8053087a3ff4a4888e5045a4c2a21ec0530bc63fac7c98ef90ed217bc27e822d04aa121c0df8f5d1156023c1398d2e842b3e4c708808b00fa02e4116843d083208547fa8b63157e12b42628ac1158e1034340921e842b3be47c985db042a3ff42278950887b3e4c708808b00fa10f47fa8b6307562af221ece110bb6085421e8ffc83cf07dc77c40f3845a43ba063d2071471022e800807d0116) (q (ReplayFast.packedGroup 6 0x41e2239cac510ba2b22210caf910be2bda1f9ca5510d6219463543ab8012217c6348275865246aa0e8c5490fb103268588cd4818f0424659409ba3d209d41398e52811b08f47fb407d8012023421e8f8d1f1e37d4392807d045a026c06487811f120fbc06340c9845a27f4645409b807e4264645407d887a3e340048f8f0e4a3b3c3118687011a37d409b83f3093e1e047c4807d08ba02bc35b896f214206fc8478f87007211bc23f8e7b018e00fc7c687251b12362c6458097036a0164064809b1f0a169c41b832918d101f67c68f8f0e4a1a1c76792bb1c820fd4792807d03e63e2a03ecf8d1f1e1c94311864307563e1c03e896303a228547c88419291d01f67c68f8f0e4a188c4568959211e01f401c85f11cf50fce004808d087a37d401f8f8d1f1e1c943438ecf1916025c08f80b50c46117423b86b714663e1a1f7c22d12650f360878fee81930d5c06443ab883a281a121c629007a0fbca1b874a81930abc06493cc83d709ec96d41a9915a234c08182d88123190c3238f2e811b0024048808d0f0206a47c48f8d1f1e1c9c12181ea818f031c7204243801248542ee8c6083d711747678f8d1f1e3e24393868705a208b40f58243237e31e402484d51f0e107c61e42439f1a1a1c64582ab07563c920f5cf8d1f1e3e243938e41020207aa0d4c08d0f020244004824303523fc4210810d026e02bc56341a98012090c04687810122322c0d48137079a0fcc7798eef0d0e07c475b827b07ea2ff41d58e3087e700246458091011a1e0412181a9026e0f3422e8035047a3fbc08683f3015a07c4798805519f209ec0f388bf17fa3f9444b943d00e6314c20c84b32286261463043f3811a00240488781048606a409b823d1fde043456341eb83d6502498341a988ba08b40578ac7021a3bbc7f7868705a10236048845d08ee10f47678f8d1f1e3e1c31181a91f16108c04641a9887a0024048846b08f23e3c22e8ecf1f1a1a1c39282d108e6390423b8f8707c6188c01a81a903e23c9432392df1d1e22e44ac890712861acc1f987870f361fd428b897b1f2111ce1168f8d0e4a1a1c6c48d8b1916025c08a80ef1e4a0eac70093170b4e0d5c592816727050b4631192cb138109de21189f481df208c96880ef02ce43ca064c17914e902460048c8b01220b4409b827720860f347c48ecf1f1a3e3c7c58425006a188c50a896312ce241c44b892b1f0e01249cb80fb240e01cc064805312a639021e6d04308420f347798ef11dde1a1c30c8643084a4b944b090c1128a33e406489531c6209fc24486f4879b00d411e8fef1fee0434212861f25ca481c4b380c9112e41444a981ea84ef322c04b83df1d9e3e347c78f8b006a188c05c81151c82014c13b83cd12cd09de3218a15295e106421182771f2111a620c83fe8883108c4ae443f884a187c4a8924125c903be15580ee85a30024048822d087a3b3c7c68f8f1f16271c311903513821fe445a8f91128e285420c842304ef523c7c340918012322c04b82d10f0209dc04884411f123e347c78727087d110600482d104ee024409b80550f02090c2108cf9117e225c234823d0d0e3bbc1fa84411c6111a67f78ef3021a00d4039844f8832107ca838fe4888309ec004813719161a1c1d58bfc812308b42208f891d9e3e347c787270121110602a824308823ffc7f88ef5021a00d44e088b31146225c49580731fce1064a83444199f209ec45c90c1115a234416c810d1dde27047f7443f81763124024845f1f0d106e08680ff1c990b460048c8b012e09dc02a843d1d9e3e3c01a82d1083510f61ef800888433ffc11e8ef4883703c472092df117e0f3644b80b9001a03ec6c18e7a8757191c13682af25da0f3451643a78c8e3acc976432b836a41d4a3942d18b2a08b41ef8ecf1f1a3e3c01a8aa90c461c9445a888d0f9e01f2064c0c91d6d09de00481f107be3c92121c73f0e663ffa102cac7059a2ff20f5ce41047a3942078c11501710326792823d1e61024681a808b8ff21f3c7c8407d9f1a3e3c7c886870ff21ad2004c07d03ea022c03e8009019238440488f5d03d63cd477c82431caa08147fe864501e251d407b424384c224ca0c7c6910eb2092414d939d044a1fa43f78d530db9032677c808b0012063c79a80c91fea015401a845d09023fac314841f07de04964868899021601ca048c08b012201f414d91f281930324045c00900fa0244800808b1ffa11040658f5d0d1608dc09282011c21049630c845d12a222cc45a88a3111a28c435b8feb0e7211dc7fa40cb85361a74067409180fa00248028091019607dc0928ffd0c86384422e847b09023fd47f594910e5a1874107c43f1461049603e81f9019503c630f845d08f612047fa8feb007a0492065d00501963ff43218ef90c3e0244004845d08f612047fa8feb0e5a00f420e943881973be4048900500fa002422e81ed1e6a03c4a61847b09023fd47f580cb03cf18a401e8055083e51dc96d40f180fa0244078876b0d2e34dc00485c900fa02441848e55200a36e46de847b08e226347fa940926ae0d5c2448fdf02ea2f220d7c05302020332078c09104c201f2048c07d200203c404894a71eba08dc0f34091835e02420f0c4252a0506be0fa807c812303c4116900520021a1c03e800908ba3be4311818f1e6a022c7fe8723012211dc0d78ff507ea) (ReplayFast.packedGroup 6 0xa0c30f8deb0202109490647f19bb6382c3dac2371bd51e6e75f8eb7050638c23aec2f51fdd1c2e525886514811c1e7a88eeb046e3f6237ec6430a011bee6ef8b348d7747ac5ca91aa8d672134a2e94688cf347ac907466581163cc231dcef1046e3d5a2a1c50d1ca114b668d875d10be345a286ce31046e38f2280c61f263e2542146d2fb19c2219467442878a1e34ca140c28d050e3ccc1408f5a851b3d447ed82851e510a1e14682871e4113be253933509fd104e20984fe887b3bd41478e30876b3cb46f281011c710ec61d88f331e420a2471c43b1876235ac1428e5287633d6c1478e3c87573bb411b8f5285eb3d5411b8eee82af3fc41478e4c81173adc11b8f2080fb150c17a9215001210f47c6807d1152022c2a185c3105e0bd452685011f161cdc1d887e30d663a746c48d8b0b4220ac0ab863b22fa1c44629905f187a2b1c25b8f8908ee0eac7c341578116150c2e1882f0fd20ec4004807d087a3e3445482f5149a14047c58737185e1f8c63486b31d3a322c04b82b30562055c1da8f8485eb002403e843d0a86022c1d885c3105e1f943f1882b1f1a22a4286863b09de3e2c39b8c4905ea526461e90b91f0e117c211890d1f110bd621e807d0116150c2e1882f1056143431d800911520ec47c687e30fca13bc7c587371422448432c8f250c820bd2277c80b005613ba286c00900fa10f42a1808b0762170c41787e30fd23a747c688a919161e6c04b82b305623e1427785011f161cdc6348c2f02ae0ed61da8185179d14063f291e5101513be00e8a5f01690bd602392a7017202d479e822d01261a2c87c8e408117150c9a6808b076210f47c6800909de3e2c39b86191416283c6248c670d4e1fdc3fc885f18d243dc607839b03c63c94322915d16262dcc0a887b505ea1434474833089df07f4045c543269a0024645809700fa0ec42a1843d1f1a022c7c5873702ae02d4277843b11ca5312277c4e5130a1bf20abc015007e058c104408b811601f40048c8b0d3a0ec42a1864d02ae224c38c415782ae49c42a1415780fa193404583b1087a3e342a186b1045a3b3c31180091916025c34e80b5002a006401f80491bea3e1c96688b3114624ac7c481570a021c6433c883682af10f43dd85430aee36246c5807d00121c4c24b879b0abe53740ab408b80120ec421e8f8d01163e2c39b87f08117002421e83b10a8601f4645869d0c9a075438a87ff24e2541c7c38f8d0d6214b40458aee8763150c21e807d001219947c5878509f613bc1d886bb0df61c0c6458097016a005401f86f583be08221d8c43d0a8619943c284ef001201f427d84e307623e2c35dc047254e02d40498f8d0c321c840f186ba8ccb150c4e1807c8a8710f47c680090cca150c7c587370dea20ac3d686fd90ba316a37ac009087a3e342a18f8b0e6e199441145438dea199421e8f8d001222a403e864d0dfa20ac3d587ad0f4a226c83c8c8b0b921a0c8d38f870a861c1c99191c68dfb01f437a8665087a3e3400486fd10461cf47c487130d0614140fe88728dfb07f403e86f50dfa002237ac665087a3e3400488e300fa193437a8665087a3e3400488a90d0619ec484882b0f5a1e9444d88bd191620bc85b85c91f0e150c38593230c29150e27e89990a8524263328d2900111bd6332843d1f1a002437a88e39f161cdc630889990ca31a242ecc0f1626051c09e8e7a8deb002442e8665801222a403e86650dfe1c1438186f9005e294c1f94665913210f4332800900fa1bec37b88a90e0200bc52986f50cfe1e144d9832921ee078c6c48d8b008e19244798909012605e41c180b491331994004807d0dfb28dc3cd4665801201f421e88e307e619947c6867f1f1620ac3d687ab0fea1c8430c8649218e3cf4116905712de0bf43348663083219148d98f251f0e07942118df48ccb20ac3d687f519161e6c44c91010dfa1992490d1d71be9223632286628ebb346c68a46bb9c823c9447986b580ae5402332c7211f1a322c76792972756188c1168f87037e22d444689470d761ad422f85f31f121d747c586650832108c27f890d823e37d2484c649022a23ca47dc1011c810ec664583b1012e488c10448e5823e0822471ca0910ca286245ec6990fca4c8c89048a9836206d4645489b90561e948f2864d036a1a749918899836a1a7452948938562299a439c7090e2627e46458837012e19e411480af09f9217603e864d03aa07f464548378e2600bc0da82b1145d208e633886b18c11ffe34e82b311c61c523f8c76318cd1e6e645869d1151081647d82048147028c6788b828f0f2b2442f8aca8e974a1c3d946f597f621ac5ff46b9831a2f422ded3390b791ade302865529a11ace82f871b1aa6135c4c289208d1f2c6c57846898c3a5402325c5d929e519261269296830b451c0c246278c4e38f41378e388c4f09cc84a45df9b9a09cc6f5448b9c62391c18b8e2a8837106c70381071b990ec634e8659171d0eae21185de80fb01f49a6807d12be10f47c68f8f00121c942458c6080fb257c21e8f8d00123e3c392807d0756319a03ec95f087a3e340048f8f0e4a312403e87f510561eb48d38c5b1f0e0fb461e8e830d0608b41d88f8a8bdf21944358c69235a319a2efc1fb1be916f65478865150d150e27e8f891a22117c69044d5977a030455a448b90d621946338c690b92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4eec9b589b282330ec4067878300ca01f4015824f0c6e1a5c08c847b0dc50466032807d0056093c31b83b10d2e06d426c8017003a242c9dd9041010a4dac56640cf83ea00ae1d8807d0056033c23d87828057019403e8255019e00ac03e80650d2e1b8c2398065019e0ec4398820880570ec403e80650d2e06d436486d1019e1e0c104802b0f5e04648208085029a4d544d9414da72208a448783c6810b15342ad85ef0fb100ae03e86d104121e0c3648697036a00ac3f4828d013a242c1578acd029a48dc07280ed010a13fa146c13f20820a3419b87d9226e20b42a48cb709fd0a3632f8433082500ae0da939104524274458801700560a3482084330bde44da067c07d00ca1a5c17180ce858b0d5c162477b8d9e1b4484c4731812e4372288c5c90a211b7e30885bc8763019403e862b0cfe19cc12a8d290d2e06d436f82650b7a413a140c28107611cae133809322f5150e13a8d288a5b02041f944d98da248ba032c07d23f2019224fc08110c621b463243b19f1e1cac7c542818e661d147fc40658762019424f852d022208243eb86830ce61f244d9852d0bb2037c07080d905a2105c14084d902f6150c2af449f8cfe23943c144739a7618ac08f87828547037c4d9406584ea0192146c08909fe017c25340e995a221ac56a4065851a0ec403280e905a20f7c26c4065851a34a41d8852d00fa1b6423d86c30daa04dc132849f1d8e0a8c45490410c2a35cc32f8209081e01948c942a38e621d247c740e987620afc146852d0126488c10487d70d0619cc3e48507159a176407680e902f62b6c20b8da70abd0a363bd83b108e60a34313867f0f060a8c104477b87620b04049807d0cfe1e0c104847b24450ec650d82ed05c20b4408983b08e9b099433c46fb95163fb20e8c1d10cbd1ad6a2a8af0817b497435a858f0b4202f2132c7a504c91ad636f869524b919e652e904f017117be32f83368bbf11ec5bf45439ace09ec6d9421588f60852296c62705820b4226ccf251e7a0a147c7447380fa10f636786d1017110be36992ba88370cdc8b042d1aa1a1bec8d6886d10c6338a148c0810bdd0a3e4348af283ab196415681d48137026c58e408b9d9e37d47c3828f261501f6045807c851f3e1c2118f8a8517177c6fa40d1883603446fa408b83d2022a141c0152635090e04084728117022c004c0810011083e30c947b0d1645c20d1c097049a42920abc5a706ae028438e40c7818e32d208dc6271331022e045807d810201f2068c8fb1f11031e06380fd1c81022e10180d10e9a022c49f811b02421774796411b81a2022c101874d0345022e17482e305da080c0688f2f1ad2359c05c808b0d42032c04b907d262e1dec46c8049007e13ac23c86791e5637941ab8423052214b2045c2e9026e034479881f50115034610180d1041e046c06882ed05c2266449f81130242032c2ee815682370344101811b041f048444d411b81a20bb41708999022604844f540d181a2080c08d80cb116507de3f192308237083c0d140d181a2024c853820f040607dc77981a3113622cc532849902362cf47f2850508ba08b450441f78406083c06881f70e6e068a0fbc093214e3fdc31d8ef103ee226c4598a65023612645088fe283ef04dc16d8f570d1626641428ff904023824168894108ba046c7f640d1841e080c1218e511eb23fdc32280f71172241c06881f704b2382c05c845d14623f94a84889b1fde04044b740d19eb23fdc32280f71182251c45f889f0506015c3fb828b11361fec7ac808f0a0a121c97980d085170a3c4cc424383ea083c101824300aa0a2c39b86450c320a3c1778999045a14043cd42f58832141a147c26d2a010a2e31d8f571c9e270477842438486191410087f11bd632046e6424384023822107c2e9026e0b8c39082030172117410793170d42032c04b907d11b61dec8528049007e11e426c8c790cf2090c17a8e0a848720dc21e88730516090c727428b85160a3c7ed8db506ad0bd64c78e091b9a0a3c35a420f85d204dc390820305ea083c023842e85eb0ba4171820305ea3d6472880570506281c2a187651fde0404344c2011c15150e7fb87210ef654243448fe485eb080c50c876503ea0ba409b82e30e42143417a82010f6a150c0808a0694330b8c1d88081173d1ad630c86b4942311742828a09883227d2503c0811569270620188ab138127ae4a089c39c9a0a0c7aa499981022ff24c7c7f1019638324bdc121054e126463c496f81022b1a479c05b131d189e31388f283a701545a040018002074a059c22d016525ae2c98be892cf1eec8d582a510a125760be89b292b30204589494390d221b463149418bba24fe0408c60921b0f045664909a35a0a9488248d991b2236ca39420f8172117449991bf0fe2012410748e98bba238e0408bfa8df733946b842919e661bec79482911c7122ce4598ff70e4a3fe245ec0552a0122ce39587371ffd22a654288651519228e2678d0a9137226c7f787371fd9226e39e87431fed224e0318ee68cf319e414648739ace355c6d18dab0487108c12147ff8bb22b32107c63b0cca1ffc3fb86450846083a42ecef5046e3d6a41bcfe71e560a3c725480b909e38c23dac7b51bb51ffe1d58fe48ff31fe47f184251c091fe620e841f1c111fde30c861f1de518ee31d8ff68a8719942a190970f36) (ReplayFast.packedGroup 6 0x1d5c38182ad056e033c068811907be2d4c7c283a91a01046634886c90da24464894811a817b00ac0ed8025036601f40ca82d1235a046405e80d0832b009403e8d29032a177c06842d180560adc0129105057b031c08c42a593a62bc205ec13f08f602f492e86c5011505360f8802a81170cdc92940858c061b8a012c02b03d201f401291f316422632012c07d0056009404281f10f0613e427985e3011604dc0f781e30e4203ec94c814d07be0a364908e4081170094042802b03e21e0c27c84f303de078c39080fb00fa08b412a85e301360a3404542919fce3bb47f186fd1c090536776814d1f0d0a3646a88d1214242c414681bf1fce392c4278f52851b3bd44058ebe810b0094015807d0eae021213acddb1ba20c5c6ff408b85b239046fa80530115046e890841b126a498c18340619c9e09cc7ab402580c209d4015807d00c20a340f181f101f6196414881df002a1a4438c9139004a07bc0d98021152a471402886e1045a022c6ba82cf02350a4615b90f6851b00ac03087e3257e196403e86910366441495e8025066e0a94416406180fa00ac0308a61051a47cc04d82d0851b06cc34886591aa6432c30a406180560184132c1f1050211ca042c1ef02450186030802b03b606cc03e86911a52099404285ff0b79021601581db00fa1a440d982b71a520cdc47886b480c300ac0ed81d9036601f412a8061027e0b0c9bb8d290d8a1b5c890904b066e106c49a88f10b260c1472f40618056076c0d9807d0d220adc69486d70dbe00ac0ec81b3051a4dda015ca1b010a00ac03087010e0601f43ab87530eb247cc1488111010e189c18482bd026e23a476342bda3e6189c07d8721045a1b4c15e83598102256a184c07d005601840fd8290857b3e247268fed258e3cb2152c59312b90a3e209896e80c301840408943104506563478b1b051d046e040882280c300ac03e806104c2046c0898b3c823701f4015808500c2065413087e3019e046c08e82a4823701f4015808500c2065406782610fc6046c152c2ef0e1e0a9442887bf0cf1046e03e802b010a01840ca80cb05c20af422e848102360c247968fed0bde381c5458fe08613177449f8743212e184215ec07d00560984a878bd90c66494c184419584c2048423d85030e260bba08dc20300c3021403e802b032a0184326870d0e1e104c8f9811b0c4e136415dc1112929046e1da8cde80c3065403e91f900c21b6437d91f30576104c104893302350aee03080850fc61442030c07d23f2065415d91f300c2104c10492bb0235018603e802b0d220aec38c870b057a127404980850fc6175c3dd910500c21f3c3eb94d910590af603e82bb0e1647e4103807d23e6189c04287e307621f3c1ac882c85771c2c03e91f90576082495d807d0412115c042890d0579115e12a8730857700ac04287130e1601f48fc8195199608b412a84570576441222bc6832a0e2b6c7968fe11dde393422b8f548e1701f401586910df61c648f9870b1b7e189a37dc085229226ca0cac08500fa00ac23d91f9032a193438692e90411065603e847b010a00ac34886fb0a064894283871323e6189c0ca87bb291a1a0c959911b1ade291237dc07d005611ec8fc8115023e082466582550c4e1bec385c61113311bee03e847b005647e408f8209010a1c4c34184fc8d7734446898d210956349235ac18313651846040886d17f517be4e18f2c86134a4c09cc5490ab24aca093c13916ba04f45804085810a0c2409385ef082611ca2f7ca1b023e01f4093830909b347e410443b5834a2d5a097c12f060d049e0428d2900fa00ac50d86910c9a1c5431583090fae1f3c3e484d908f6165424b919d256a02ac05281471366049c5398a4e824f19343158691024e0ed4308864a89b3081c03e88270d22193447a871488e724fc0408898876308248f080d086130c240898a1a861300ac042807d0d220c2438b86570e3609841d882ee876b16f46b94309810a34a416d826505c20464015826d00fa11cc10083b5019e13642408309132617bc38886788bdf068451d44d98d22543c6bd86330e2a494c8e584a088e7099403e864d199611ec0678678887b3fb470384231fc1104e20987490e863e2a217d1210f2e412a209cf890e8a3fb21f4cd0917210ed623d91a10c6a46721d8c9a71af50c2622e848108f63f8470386fb07690a468fc8290810b02141d8807d085e0c221d8c07d061200ac3a9875904ce0822184c085126601f48fc807d00560a463ac87530411021604291f900f90a3682989b2849315cc3d387d8810b01f40158757019e0214296420da40a26ca0a6c22f1ea5033e1f383e91081021603e802b0ea61d641048757010a47cc36881370d9e3b1c313870b06ee070c21e80870bba08341ef8f86810b00ac03e86d10d9e1d4c3ac820923061bfc03e86d10d9e1b243489041235e0cdc8908935226e459c8bc8b21060d00ae13a802a80cb1aec15794ac805700ac1d8806505020a4449f4065805634a4067806500fa0c2409f824900560ec434b81b504ca0b84485939d004e02843f4830b06c639a42ae808482331ad4a2a886315e9033e015807d00ca09241d88d2905de0a5c184813f0d2e06d44c680b90daa4104042916b159900ae1d8807d00ca1a5c0da802b0c6e093c067878302321ebc27986e309b2410400b80851216)) (q (ReplayFast.packedGroup 6 0xe5419b8bd3284206341d7406d86d6004c07480f100da0e940b094c509ca057c0ca8b1482bf057c35c4161a6b603c20afc18d02bd01b600980f106d6485c9ad928702c24d7c0368c55187e319c6108863154101b69af8089032a0ae40368c5a81e30c04078413f8aca04fa0cacb0d100e2c4a078c0f1162e06540788013250e2c0c587848d1609065658a80f181e206843c340f181e2004c1b581a1250e2adc5978ac882f71f743f08c3082c303a40098161250e2e4a0b0c0e902f60584625417b82f603a4585417b86d603a46258c4d0b1230220b0c85f1899057e2648bce82b7020462a413b8102319a09cc08117a1046e210886310d22bea074c5c1002644f2045c86320d90226434876280db159c2858c53187a31a409c8b7280bf16d4045405b8ade2644044805b00be4202009c881010203a443b8c6910fa319c0af80130762454c62482d1181d004e0af80e9010221dc634887d18ce2c4c5058a0f048601b41b58c2f02f64d7c8a98c53189216e45b981511192230c4d489ab0f3222ec453949b0d5e1a9c0098c5b071a1a8c09a8c3d0ada056a009c3a30f6e054446489ab11d60cc417d82f9114e26a43ee850b0ace24ec08d815b02c21024205813b002505ee07483b082bf03a4040817a81d321f443b80e9032a1c84121885906d6057c1ca826122a60cda130c57701022f4c5df8afd0b122f2c84582e509ca13220afc08110b231ac5e8935f22a63154625815f04c230c20afc081222a26b44918995010e30fa074c87710fa0dac42c84df010203a404080f10aee02040d08ab7157216241488aa7057a057c14644df810221641b58b1515262c5c16b883b16090d261a488c8832b21dc0ca43af81022c5c3ee908b09dd06560c684df010221641b58195162e0ebc3ee915309df2c2c4038265161a265c27288dd110e20f458086e701c601f226fc08116d9136648b8c06899302045e388071791127604089fa88e702045e5445781022aea21ec0811561106e0408bc48827020455e43e582420bba1dac50f16510a2e6ac923c85030f0406f842701561122121c5770502422c43b808104862e9c56542438516090c140857710b20dac15ec7dd01020af45828a9305ae20ea1d8c96f0613020448142bd8b8202040d089172796438455c8abd158212a42bf428190ee090c3fa8081110221641b58281072a0e641848337057a2f4c0c68b16857b020415e83a5961602040c68bc6857b02041328807132e237444388c918320af45f7433781024d7c8998337189a315c5c38c2318021aa425782cf074a326a19bc0810572305c17f8bf4861302046348c0f189205ec168c7dd01024d7c8998c5316e62ff42468c6f18b61a8c61e42bd85ba25c215cd35f01020994403899711ba0a3e4648c18850321dc121885906d60a2c14782b9057a22ec0af8280857b02044d48b170102232458242b98102313455f82d71076305a147c36b10b2090c43b828b051a0ae414088bb051d0ae61b58859048621dc145828d02be0a3e14782919352020446480f0851f02040d08ab8851b02045d44281810209947b08c130f3a317a0afc0811176057c13284c91595057e35488bb02be0a02145c08111022c4c44081a112dd0a0648a88bb0b0500460058dd3062e0042132c6a916e1090e43e8081032a220442c836b18ce21dc0c68bd10486020443b8c6b10b206845648261a266308466d8bfe848702046338c6b031a2f441b58c310fc20e8c04081a115924d7c8a98c5518961ba488a84af089a20e44d688f912460f844ca848f058e30fc05f8aa2832b21f458a417b962602040a6c18d179d04fe2d988328273101c08dc5d10f6e45fc46440f183422b2a074c1a11591022e2dc8b9280fb129425185490b1e1792030c035084a4c344a8402b85562282004c009003b00740f4802a804b00640228a7c803b00ac0f7808b0cfe0074015802500c601f40f1830303be1e0c2fc86030c82197432d80f102364f1c23d92470bb21b8c26f822d0bc60184143817b01d1018633f87210522018409c81091f161404767413987be37d2030c061154e2ba41f694fc823700ac012808b0cfe0c0c08a878281e31b3c36880f081731fe421e408b8056009418185430056009418191ad04c90076045802b03b6009415a82b9055606cc03e809301720074074d4ad0a5900768fd86c90d7a006400e811b0c2902e6012802b057207c414082b5295a11ca045c02b004a0ad415c94ad03e20a0408a878308e5009601581ef004902162fc8084804b00ac0f4802480c32b744358ae0804b022c03e91f300c2026c05c8025018e03a2030c02b0cb201f404591f3017200940ca87210ea61d5c0688a0700c20a2c8fc91f103be014403489ef14de108c146811985924c2a030c0611f1502e603e81190da21b3c01280b88233022c012807d0232098417741198232053401280d1051d04660a68025005606cc03e847b2342140c1f2863521d61ea40f4819d0579022e04582e300fa022c130802b054204fc14e8025295a34a40ed874c811700ac0f7808a817b412c33c408b8056076c0a68025036601f405e81190f0611ec09c80c700fa00ac0d980250116090a09cc13f28a614cc2d08635027213ba121c0250485022e3c1813f0d921b3c35e8b7d0116446c2a4857927c613ba08cc0bd0056076c01281b300fa) (q (ReplayFast.packedGroup 6 0xbc2244823805e467a405c02f238d1fee01791208ff300bc86a47f7805e389a3f9c02f20e91f2601789688f7f00bc83b47b5805e413a3d7c02f209518560178614806300bc018479ba7d6312a3cbc60128151e363c68f0f046a3dba3c6c24104723b12046c78d1de202347c5478d8f1a08ec1208fa88f1b3c3c11f8ed68f1708c46eb4787805e31123b1cedd1d9d1d360a18147009a3a4a3a1c081178d1b460408b508d5f18cca2b46a3a46e0c2c1b444d19b1a24b46a144c79b2e08bc6b04177a47a27540bb90488977020461d449da46e0d0c09943a3805e503436e860f0d2214ca152c49d07460a9425884bb1a410a96152849d9406127425c84bd15c912765018ae309a234721d1cd2513a6131c68f435f802631b2072c13301c906f6017801b29cd06de368813680f30b3c1d689c4805b02044de4029810227a200dc01b00470204930401b8a52006c43b86af250e06da00dc3a306be14a40de8081003627940c689bc80371abc040802d003600a4011807901021274163801b005206dc287856f05ca4a1c3bc8859141a1a8c4ff93cb01691a8e04089b5003600a45a388f907c202d41c0836d08d6284c9ab89f2893b4d7c4ff81b70d462d24831928713ee283424e8859233506de00981b1005a006c0db814b0e860c521afc35f0747020450b435f8a5206d40db801307360d7c04083a313e51d264ef8f811cd5184ea4987cd062906f62948301002606c40da826b0c26331c2b785bf0379184e00986af0c2606c430081b7062a1ecc3e69286837b183c30085e5111611ec0de426b84d61e2c09b47438c26180418087b28cab00bc3488655224218543c6882c8e7f17e4937472b8102303a38dc0810e2f069458147118b2248fa386c08117d91c2e3f494688dfb0204606440b95b2102a1f3c7130b010ede59d8ebd06363b22173c2e7026d00be01791d5266d00be1f383b7005e139452f856390ee53121f3c02f13760f9c01783b7282e296454085628df715a493f46df883a385a364c2411dbd1aee1948ace8d631aec9348f4b04723ed229cc3dd0811114e12a909882eb05d433a439788a6430c242413781021b7c5f08ca117ca28a43fa80130a7204dc1cb84f709f613c45ee8be70dc21ac45ef86c917d621dc37d90008d9328a421086e90d910e5e6508be50aee14e48458ca117ca14e49ad8ca117ca0e5c51487f500261b843588fef0df70e045eb46c992fa1b2236fcaff19422f9429c935f17750e5e6508be50a721b7c37d8be119422f942bb8397279613045ef46fb99422f9429c839726b612d45f346dfa6b62f9a29cc53915fd1b661d687dd21c91b260408be28ce30b1c33886788d7749a4118823f1ee91ae6a5986b91e3608e476546b9846a09047ba46b58102311a359c08118851abe04089ec8d4f407c7dc902f0e8e4092347c5a11f3e3ea43938faa8b43168439c872d1f6116862d08fa08cf3406c39a8741205119c6397874720411976399873f2051196e11c8e2e8c9f0314161458389e61e1433b90c6800f001c3c544d59002406219cd073168908766498c6282d705ac10e91de81ab15a419c40c581c60352041c58301062b745c68af08183135406080c5179119362ce85970c9e4482320c0811609160e57385831a26130c690436396aa08aa182c7391f1501fe03f939e843f41d4007803106c60c1410f46118c22156c20a89688c23249425385a30309118e2bc84628bff1b1482590410ce10dee2048ffc86eb0dec683837519f50dee1c5837b19d917de5fd86eb18c117be86a91808bc7313463486a918d5177e6548bf28b7b12e42688ac08b630bac47f433b80620cec96e45a18e463e8a231c7bd227510a62738a510ab6054c214428b877e118c145949e84af520c12b41278a2e049a0f0c72d03c1161e43189f0819f033c92b4585819e49621f4c3e90d75160e07d88a28aff03ec50d457d822a1caa032c87500c915ae30c8a148acb16c4141456381024de22aec08126c50aae155889284931ee41244543802621fa288c4810bc513be3f2893489bf004ca3544c98baa2a92248c69d14c50f4601383d087970f2c422447d8afa16121b0c7f306c10cfe2ec833e88c3124423e442190b61182076c36d12ed0396076802f01c9102e4338586803b00747c9440990b200721d8c5630ad62c3a1d7c15d03010e96170924c8733020460e438d8cb21e0a19bc4f30f021e0c33686ca85f702045e642f9810231aa132c1a504c90b465858b011612424458642bd956a03b456042b9834a2c5a148c39d073e2d32146c081034a2c4a0ccc199169e2c520ccc19916c109960d38aac84c32ec40d08af284af3d3c8a5855d0d65090e4d980138102004a074c90905dd01b67168e49062e38da009c301048601b4074801306d60e641ca935b0aee43dc4fc926b07360d0c12b826104ca4fec1469287028e500c43486a9059e3ac47e7831b24410a360c68b0084cb30246078bed10d21aa416782e71f6909860c68b1484af0e54009806d06d603a412190f706860e6c2bb935b24d627e4a728399178e2f445df8bcf177a21a435482cf24423f3c7da831904ae3c6a121c301002601b41ca94e516dd065658483ed161d05862fb891280db0204036415f90b60992078d13108c901b6180806c811304f4751406d8aee03c4074836b00da31ac0b08c690112) (ReplayFast.packedGroup 6 0x29bc2d782b909da2a04856894911ba0a3c3749133072a2364619428f851e315a15cca8d0ca2069c33c921515461b9c9898a6f142a34a415c8a7315290ae632881a70cf2485455186e7262629bc5cd826d08ba106415c81a505a12a8e5468651034e19e490a8a151a5202bc59686ab070a40144498aa18c6e072a54ac0af165a0e147fa4a8f870a0b9a546c679242a28540408cf718c529a646b91de942b172433c8651036202bc4e980a7015a43c48fc8845142a17e42fd8631211a1c545344a87872202ba33cc0470cf12a161d4839885731ba415c4a8198821ba461b4a7d94de0ae4374825a94eb29cc62884b5187529ce26584b9186d29be63286e918a119e6328867922a6220a33cc679015d299e3e688308cf3194433c85c9036225c484680f3131e17e42fd86310e2a029c533884514d3069c1c88167296e19c408a817c94cf1724418911d0e220454053868f908a05f233cc9d3015d19c634786710e7619e2045cb1118ca3074606808b18591a6e43982868ca306c434d84f3014e194252fc67f0efd194690286508d37297c241869a8cbf197c30a4a5f815e1a6c2c984f321e2044c2fd863114be1dfa531c2b918c929860d28b0894bf0bb407080df01b206c42c1878721e2054c2fc817f108e1c7a34dd1f905da038406f84f30cfe328c3bf88750d361c7c2fc90f1015d29764e984848d37036434d869914b1296e58081a511c529662ec8b3903621e1a52ac38506de30c2529c4091b71294630e8423240d293e4328c5e949b020462c4797935623ac46145ff8f721ef43fd87af1061069e0d3828d11e1069e0d385fe87ef21f41fb422d845a4732385c22d0e150f9611683e4851708b414541cb845a072a1d1c22d074505ae1168796826f05ac09b4583845a160a19cc22d0671001e1168006843f087c09b4a4ba43604da522d279026d16c62d88136810b08b40424a41845a464251dc22d166103a611680e884af08b412b4a39845a443a140c281026d0ed611683b4885f10bc09b4a33845a45da141c22d05051cc6116873092f708b44bd41f783ee04da077c22d01dd28be1168ce6945b08b48ba432b845a0caa514c22d20e128861168a5a82df05bc09b432f845a0cba17bc2f7026d242e116890a94332d9c09b437986f204da50bc22d28552856116922e942308b45594a0f845a45e2506c22d230515961168564803f08b400f4a0b845a35ea504c22d2021280e1168e82844b08b411249ff845a44a21e8c22d07a10596116816493fb08b464649fb845a4c5a4fcc22d277527de11689fc90db21b409b49f1997a04da4f6c22d195527ae1168f4493d308b45ec49e5845a46724efc22d14d127561169508914b08b445249d3845a41ca4e2c22d1679270e11694ba9383419c09b49bd845a51ca4d3c22d28d120ee41d8136932308b4a4046a1845a1a824c7c22d240125de11691588a87150c09b4971845a4e624b4c22d1d41257611693c492b708b49cb4953845a4e9a41bc837026d250e116937e92834bbc09b493b845a4a7a49ac22d252d24ce1168f4e925b08b49684925845a4a92490c22d1ab1244e11691be921308b49014903845a455a47fc22d12a50036116800c84bf08b412f48fb845a38023d7c7af026d1b1e36381368d8b1b1409b426784ce04da0e2c1c5026d09a6134813684c7098c09b438f871e04da126c24d026d096612c813684bb097409b425584aa04da058c0b1026d093e12781368497092c09b4247848e04da10dc21b026d091612281368f6308b482640a9815204da111c22d04450bbe11682ee8d831b0409b42eb85d604da174c2e9026d0b7e16f81368da71b4c09b42dd85ba04da370c22d0dc11b8e11686e2817708b405d4229845a08a2113c22d044d1b5e36b8136838f071c09b46cd8d9a04da36ec22d0db90e46116839085b70b6c09b4219843204da052c0a5026d02ae05581368bff0c2447843f7930a16fc2b780130a561eb495a87a90f620d7c415804d0fce11d48e285ff07ed1ec6009929d0f624d42478c93f029a23c4180885f027523e600987ad256a4a7464a414d927e25bc4ac808118d20c0409d87dd0e56428c62d85bf029a4d7c8a9908518a6312461e8b7320da31bc617913317f902be057813691e3020463448e9807e011470581591d31239646f86a291b710247ae48d986e60022461c3a9246922cea5a8030916300ec4588231045e355a458cd89046a3542454cf291c063f4c7eb82511fb1229e1898ecc8a3f147c60648a384723cfa450c8a311423ea2451c231047e3dba450c2391e85226e55c82f315752266056882681934304064489388124002326cfef1dde08f47c4402f805e19321a3c02f068d17fe01785fe843f00bc10f40e7805e039a308c02f0c2117be01785ee867700bc19d4337805e0cda140c02f050110be017842e817b00bc05e487f805e446a3e0c02f0f810cae017832a8c9700bc3254185805e0612299c02f0a650dc60178370831300bc0c44221805e08820b7c02f02dd132601784c890f300bc52946cb805e1b2a439c02f20811246017849081d700bc075419d805e0672436c02f19b121ae017911890b700bc9244851805e28ba422c02f228d16de01785b6908300bc561483d805e21e241dc02f28cd20e601790a8906f00bc9bb4833805e35ca007c02f001d209e017912c8893)))) (q (q (ReplayFast.packedGroup 6 0x87252bc409200d1e2e554823b0f1528ee6b0823b1b2d280618a82d08f171e2c6ec47d79cc205646ed412f8fae04bc2af49d192e2297206bc4a91476216c06b80a707d10cbe2de90c3065e3b844068140900f203450b45bd9036120c37041779aa627920b2c6a102ca274447d8176897b201c2de84bd18a1116e070860b08b50a9682489d11089020e25482a520ca020a403c5bd15891c1e7828241203101ae2a4854d00d5196e40387068a1b38d428682410cb51d763ae89a7934e08e41208ec2934f3da411a8f069317375c11c8de28cb7196c71a497f901a0cba3c6cf711ffe08d478b463b8f1a18ea4bac5c30a8e330a111c6a1134e262c111490f95563e123f9c7f31c7d201e4038239046a3bea403cec104823d7a395c097147119b623d8ad6871b201c395866d0dfe0e340e848078f4a1eac55991af0a491fce8fc86b08fcb21944ba472b905a1f94415471794021fca386c0fb15ad0ebe43b91aa85a3020416893fd177d0b4604082d10e2e3032168c2d1075e4d6c39546e991024a1c16f43af81022c0c1d7890e89b31edc52b43af81020ebc168935f181612bc25a84d8875f02041d78c0b26be0b421d7c081075e30248a982d0875f0b4404083af10d22ada1d7c6e901020c044bf8c11059e16e4386913301be0ae44c387df1b8e201c4cb8c130a6e0f041d746e981021ba43768c130e1a2aee43b852692ff11340408c0306023044354874f12fe260448e88dd1176123c4648dc7017e304c96b8c0489b313646044ab786023042487c1a51819219e431886b034d1ef6487920510b5016e2df805a83a31ef40e8407990be01e2205c86708151a8e1df86a2818303ec0604025808e009255ad2ab04d528063048a0094a300dc5284a2589562892540c1b3150104de1c781368afb011c2be49b9808e099c24080ba91f321c447e944881df027407741cf8466073a217c6d7085d055e158815687a314541e841919736069a0b0c191171504fe25883ed027e03fc0b0906a85bf14744358089110202048e18013137623e45878b0b16122c342618301080e2c543ee89b9156a2c0416f8109027d2ad61d690e485bf020416f8f9307022c0a47cc1a1011121ae044885f010206841808b14811302049ad808910be0c045644089a6b6455427a84130102470c55f888100262a4c4358ac911f24f2455383ed156e051c044486ba6b6020454987dd193a2a9c8518ab68fcb1f944354ab390d61fec4174ab18b22490a1e4c3c9232d2ab60408c36955347d46ec4a018c0a17e41718a00951b2a346fb4653810230fa1c6c65307192a965528d511ab608fc6ab4aa5954a08ec1208d90954b36bc11e8d8895472a8c7d04aa1954a2aa45508dd8955308f411f8dda954b37f46f1823b1c152a8e1208ed4954309046fa4a9584763bfa546c23b1bb92a1e11d8efc8f0322048a891c30f021e0c34b862b0dc52a0e0408b6e842f1a3404782169503024c031803094eb01541298cf894e7003c1b34a6f81022fd252ac167072128560c48fc694230df41b782b8939328242e38a10937f3c547568323206124ce7658e7706463dda0bfd0e70f2226fca89817e91cb3b7c74383231f75228e6e5872f1b8521262ea93ec8ff32a0c74347499daa3df418b8e7e8e371d24774871b1fa11c3e3878f0b1dc60c6c731470f8e1e3f2418b8ea68f933c3475483171f951ec6786902706463aa238dc3231d21022e040801301151c3e18c83231d1512e626284b90d651c260408a748dfb0a3449f43a584860e94303c01314350e9600d825d0026044c1769205072248f49aa83bf02aa069c3c386ad010235f21c3c01327f10dc600983618e361bf21a3ccfd14790b460408b0303422ada15cc08118090a0634e8228830b020461640eb851e19440408185015e03ac42382810572527c1688aa103ea2d6c0fb42d1851e21bc07542b981d602bc0c282b916590a0649089330d4245ac1b085530b764d5c59641f783ee0a047ca82311ebd0a0611f88a283ef3f647a882331f0903ae05780eb0102176c14781b103ee18dc34887f9230a0e44004837d06de30120fbc28f21ee02bc07585db051e21241df839121fe23640044185851e061416e8280830b06c406f828f07821c2482983a5014e02b41168167030903ae1478651036207dc06f83c10e12181c829893f05a21ec41c38371154203ac42183a5014e02b41a3822c874b0e943c34371851e0f0406f90530e1e06c40e383710fee0bdc18385358f9a14d21c3c0af051e1f8c2e48387140620c21c3c04712e103ae1e081b101d627243188375081200741c388928f630b840fb42d1851e07dc168914916590b4614783c101be06c412580a7008e21141d287c883ef0a3c32881f705a22cb41ca824b02ce0efc819836101c2239232acfb31f4a1ce47d64361a2d6414c2ad830b2612237a168c28f03ee441c54342b9851e211c32882b911be172419485d90722059c168905322d60c2c2a98369044b0d8411242d192421a8a0fbc28f05a221bc14782d10fc617240d8921503ee20bc94a8655230a1ec400442d194aa48541478a15077e0b421bac37518c60dcc6164a55851e211c50ac1b1113123660408a548cf31a7411342d18102318c46c8c2c8573114426d923b051e17243f18a58851f02045468651034e19e490a8a151a522a8c37393131736) (ReplayFast.packedGroup 6 0x357c112445b80360d0c3ca830b247a226404c845a8beb0e1c239434b874a06020b2c607030208f411b83710372207440c839102ca0d2c2fa83910686004c089923d136505960c08371103a20640b283a503721e320b2c165072244cc121478d9d7a0c6476445f59d920c8c8438e7082cb0e4440f8013068a05944d9452f81022ef20c0c5f5103a203c40f88190f1a06041b88f191cce356c6ae87a1069a0e4445283430a5e3c0477d8519070e0f4c2398ed9247a044c3034181903220742fa83710f1a1e841a680130f660c8c1c8834b06862cec3038113030226ca3d9c371103220742fa878d0f421ecc00d80130722286c4d9834311311ece1b887a100260e4456b89b306960d0c91e81131e910d361a683908f431e843d98fcd062e3aba3d9c32306323a323d0cf191cce0c6c772478d8f1a1e4695a81468f1b207c6b6880f06e220742fa8819210e22bc022946111490b2e02a8423006e294403982cb255e22423a5c827136517d60098a1b103220743c690f10bfa011c407881f06e2004c3a580bb141e26cc18585d90bea40fa3a5c0470036004c053874b07211e36023801b00260e445b5800d145a1d2e4d9884521760a3a38cc3bf0e32098a39fcb271ced18b609e862c8e330e4442380c114220022372c36d0f411ade0d286408ce70bac50d4631808e18c4079464d82a6322231fd237136518b60d28c5882af06d44128823220a204c1c78c7b02ad12f604084bc8b9b0df416845b7828e025c00685c5008a5184a3f832912a6169c59b83bd0d4116ce2e987fe86a316dc9024225868a0d2c1a882248b2308542f44563836206d4135454388f61b82293c64d154608fc11d8f068a3b470c50d40e781ce2732280c0471481137e3f489bc89631fc44c58241046a37ca248cc57159612c46264417881240041bd8feb1e6a094470843fb88123bbc3bc8ef8875f21743c6439383ea080c31f43679fee2a2c7f243139de23f8c7fd8e9707265292166c4fb0f09081604b80ba832b048456b40c186ce0c4c19483af032a03041684195832a006c43b87bb0b7e18b43d3880a81830d9c189857706520ebc0ca87bb0ac60304a268791217e2122060c2cd15060d9c1898877059a08140608329075e158c00981f5032a051ca49849903d21f3c248841704020bbca6e83fb14e23a5c13a8e611d3239b432287370a010fee0a38081130e122c13a80fd02b22a4a1b3c20510ee28ac4b3431386020d9a061c0c30626351418e8d5486270c4c1888d3e86cf030443b8329075e237c39f874b032908165ea85bf07f6105c0ca84df1976164443b911f0b82164c16680c10026011c0d180b506ce024c28e81e30a4e08144c38f8d1f16189c7c987371331149e1e08a828a3b1f3c0ca42058102081226fc3fb082e2f542c883af0b7e15dc43b86b7223e17041668195002609ac04b9223250a0ac40ef87cf0411105e009841687f70fec5ea449190ee15dc3dd92b3032a006c060929124d61e940ce43fb8182164449383ae87af3e1c6fa8f8b15163c92166c3d7018221dc1808195059a149c9af8bd50b220fea20dc53b15690b362b184a909ee21dc19483af0dce137c0ca85771c4a4bc4180879901820204248841b031a256452e82cd1615137e26f887724e1137e51580c1060206541fdc3af11be0fea248cbc90e862f145e78bd112fa11ca20dd3250835105e2e1907887f71cfc3d942cd87da348c494892f0dca247448c899d2362056c434918a832b29ac26f801b018221dc3dd85770026175c0ca82cd03fa19cc33d88510fee14cc29d88330a3a144c7118307025e0084013841709224a441fd453b8d3a1a44135451d8b9a21dc00d8a6b0ce619ec299885103fa0b3426f80c10aee004c41987191c464a441a983fba4d609aa166c20314d506563418a6a827f020450940c39b36355c18b8d4681830654168813f018215dc00980c326b62a9ca258aab028e51f409e8e890102226a061c19518fe04fc06091c317b621dc3dd857700262a249ad843d01ea030c28e8aa707f6104c72583ed01022afa0cac01b142a2b0a061c081018504fe04080c102c204fc4da90ab142504fe060857711f24d6c56440c1827e03040b0c38105a1030609f80810f76147443b857723862b0c1fd80fb17b6058454485cd018203d40ca83dd1cad058609f80fb0a76261a09fc0810f76147443b857723862b0c1fd80fb17b6004c0b0853b187e056c6258c5d15de16cc09f82cc8a77470c3f18ad70a850656577801b1079058604087bb0a3a21dc2bb91c315860fec07d8bdb0026065454485cd018203d40b08e4a832b147456191c300be065404087bb10ee15dc1fd8bdb002630a46158c25184e04fc1f682cd94da3e1a0cac51d06e602048e18bdb10ee1eec2bb80131586017c1fd8a6d0a762adc16681a11f0e0654585453b90ee14ea561d1c310ee1eec2df862d192a006c0c44ab7995a2fd45fb8bf317f204fc7c34ab38aee4f2a555c0811525016602c80308237046c04088651589046e41a80890602046a52cca0304b1166e30c8645039d1116222850f0b36469a45bc27313ce03fc02988b7119517d66a48dc5063636722a2ca8309ee26ca222c54f0a8a07ec0fe844489a317d411984d08b37167c2ce859b0aa6163448b8a1b136605f406c8a5894bb0204587421d9ac2358c2d341998332)) (q (ReplayFast.packedGroup 6 0xdc438d8395104a01ac0ec88fd078901ae1a2813502fe181c121827d069a0bac00d8133106e0364036808b06e21fe405280ab108a02bc06b80a1067601ac89f8081032e049c13982791e45065e0458197005d05fe303827d069a0bac05780ab068a04d412182690142006c045837102fe23944998429104e0d0c18392051346037c08a8a3f0f620d3c1378358869f022c3ed8370869b022c13e8181069a0d1409a860706e20b9c3fc8fc511c90d361a282430116004c0c0802f29ca0f041ca833d0102049c16786fc868b090c0b9827d04d2181c06b80a10116004c0408181005e1eeca7283c1065221341ca833d028e3ac473b8dd505ce3a1c18d8e2d01c21c6418182090e7e045433f868311c6177c754431b811e22da17fc70f28c6051a164d1a50df509f600989b30722022ca72802e830721149aa415786aa084206bc3710c0e047c0c1808b03f609f43e4811102ae006c0098243026601ec04387bd106e156c0178b2d11fa035a13ec15702fe090a02cc03f012601620abc1570c0d074691b854082af055c08880a50036004c106885a82af022c1b8818303f602844998157023e044408e87b111ca08bc78f8e3703de081c75c89bf0c361d1c196415783f6060c100808b06e21c6c1a680a1126623942638157045e358c1c8834f02822b5a0c1c1830116051c01785730f76081c3ec4183805e060438783bf048501b6045806d06e1055e050808b22de44d48a24155936e060c1588972814309f40e8838f0592090c01785d902aa46b44db871d02ae02844eb42c983a2090c8a4802e83a307441ca428f938e1d1432e407980f240bc81687291f5d09f61c881d1868a06020ded1cb037746bc439925f0c29060604590f7005d0556134808b005e43dc19487bb068a46ac1ca869d136e0ac43c8822b0786009c1838e23064e06f203cca7b1f6a1c8c39d8fb8805f090c13e8573005e0e5429587ad0e9a4814303827d0ae600bc1ca852b0f5a1d34121923701be0f12017c1550116090c00d827d08c22cb413480130a5a00bc0408a1b14c62e146be80e100f2092c0d38c6318a22fec60e85b1063505560458243003609f42308b2d02ce004c902817d02aa286c00d8836805f09f4121802f165a02bc3034079802602041b5818119ee298c0d28079160100be4c485c50ae6143c2ec801b0116118429587ad072219341bc87e70ff600bc34d81bb0cae074213ec013051e09f40408b1110ca2c5a13ec013051e1ecc33f8081059214b4121808b1436298c0d2842905da465460e8c511afa05443db827d187648e49d58a488593293c62c428f802612341b582430102051c1b88a6305fe069462c858918c6022c1b881a50102004c5318a1b183a41b4147818503022fec1c7893f05920bb474342ff81020bfa246c0810c5a0bfe587801306d6090c0408b1114c6286c1b88641091a2c541478b0105fe069c33f82ed085246541258d7c851f0dc41b5913301be0a3c17987a311de05744d5817d11d6053c461462d86e2004c316483390d2218c17c441389ca1374209481f9f12492c7c746018c02183c36d8562903b403c1e78ff490333fc41208f08902711dc024895a901f22042bb85eb09f62aba405c097238602ea3fbc6330db9088e01386a1044623ec0b485a68dbb1a5c36e4191810206423f8c4f709e20ffa3d0c081144d066e0cd873d90e220aa387ca9f0729002ea64800a8bbb022c1b880130e1e1c6c2ee893f0f421cf438747db9d720c8c79c47b3893e069a3cac08110951e462c9910a8f1b216487b474b8182286a36fc6df1c2a4024211900c8dbf1b7c709842520151b7e20f86de8d4724d42514225844a048a32fc69d193117d67a082391f1113461188df2860b13443a0830489a33fb439d8f88893b3e347fb872f1ffd018e03193c688b7469c48b90b6876f1ce43a38f8c874b26341ae814086b716942cc859f0b260d6c4fe439b8fde26f2045c08b04850cce01f8208848b1a2c54e41cd8a9e144c32f408b8116004c1ca8b8501162cb412287d30026216450d842910ea1f1c3ea8081039a092c0578d7c839b006c0098a1b165a10a41b58081074a209c1cd82eb04d20dc46318b1111c6319462883990b121f7453c81510f6e31644d5850f11d60ccc0e683b700f6021c08f877f014a0e8432543b78026286c175826304110e960558a1a863731c461d424b834a298c5808b0d193e1902122c08b0026220c12292d707290916009808b11061eec3e983a502a60e545968de714360c0c00d80df01a6038446f86a3048a092c18d43a58026022c44190bb07290e7e0c2839f11c50e1e43d81a68637216c104416585560822045c013143605941c3838f10b20294055887b10de069c04583a501020c6a1d2c28f0102006c1b8801306d6211441383c501be05f40ae8a63034a1e8c582434b8156209a18dc1a515f90a3e04080130fb5049e0938bf8844b24843bf418180260dac471839905fe31920b2c18102ca0e94112416582ca011c1c886070036004c1a2874a844b05944e983910c0e060440e881f10320dc411285150a1e35b401d84d10466350c6ca831b1b0a116c2fa422582ca43c42fe80470722181c407881f04861764351828f142d05961218819103e203c40e81650c0e0e441a582251ada176452a88a50f2108961b882430bb244cc24e845b076e) (q (ReplayFast.packedGroup 6 0x46408f885b12b23fbc90284890dfa01f40a5426981820772109c01103c6084c79842658022075639981d4842700447c680751ffe084c008828b1ca201d47ff92df218223440fd81fd0022382c1458e511f1a01d47ff827f01f609ca109c733093a07563e9900082ff020462940758022075403a817e83ab004403a8f310cb209ac1569485002201d4798826b023210ec0ea8f8d0516048c1e984e51fb2211c449407580223e3403a821304d600441ef83d320023f64158865e842707f403a4175802216da0a6c3d31fb10336008844e80eb00441458e511f1a09e402b8ff700ea22fc44f80fb06063d6404780cd090e191433a826b008e43044688897117242f408c81751fb2053408f8e0b04e61d14800884704d202bc109818d0d0a01dc38a85f904c909a6008811f1c163e347fb80fb059609a2139c0111f1a09cc16c414d80223e3408c80fb1fde09f43a38859051a211c0a6430380223e341458e511fee01d486088d104f2046407d869d0606382c08f8fef04fa1d1c42c828d07a60b640a68fd9126a0ef4116430380221a747c6828b1ca201d445c88ad012e0f4c7ec82b1044e19244a88ef28517045414541d780aa09ec0eb42eb818223c2145c011022609f47f7828b076e1f4c7fb428b822609f442c811901f61bf42ed80c1029909f60088f8d07be4002137c0111fde3fdc82184250c3e481c106c1e91e6106060408c348233004413e8ff704de0a2c1768123041a0604340867723323f947f78e0b083e09ac7798f8d01f602041e981f11fb23cc4157805502322fca145c01104fa081c7fb427d80220bb40c08f8d041a1c8407d866104fa394414582eb258e0bfe0f78f3085d70044519826a85170044330827d1ca20bb40c0826b012e3e341068e0b04120a2c12f8fff08823f9402480ba85170044330827d1ca2014c0c08ef3006a0bb47c6872101f6222403088ad1fde234c27d876f11261d847ff427d85da0604088811504120c0c3bf426f802213ec3b98892830300441768f8d0e4203ec0c0824d1eb207ec705801103fa078c7fb8f310c8a0154137830c830300440c0801103fa1c8407d817f04e700447fb8a5104d3274c7f242658022106421183ff1fc9089690282e513650836132820d05da004405784f304d619fc112420d802202bc8e182ed00f6158c3c383ef0419099632891c31365098e798827b0f3e33e2130cacd04bb0044145424381822b2a110c0110aaa17546d494df07d1077641981a68357069c180849e82970634648400d802224243198045001a052c40888210356282c77080850d2e353c50b41cd8022025c04a8d4f116205020d5c14b0d86204440b800d121218cc0d581b5045a47cc4208011034e11c423d8c750a2a04ac0a08975093e4cba0d5c0111a9e22c40a0812b18e9052e0088909001a052c319854312ee353c45886e1090612041cb81ab0f9a0e8c05041ab82560b94944400d803600443198909001a021402281ab1a9e073434986bf142e02ec2918f3a839b0044319800d0c2a1e3c4848d4f010a01140e686e328c205020e6c0110c66003430a878f1212353c04286cf139106ae022877b029502160088513116206d434b8614801b00443e689090c120214410800d035622c41c691f28357003404288110f9a242429280110d9e1bfc8f98d4f1391003604286cf1042204402289090c661d5c3b481ab0022003404b93c28357004430486030aa2145445881cd012e07748f9408580221f340a589091c7e004404291c30b9a10220a5c6330d2e1fdc8f986e308e2120c3e68011036a08b48e18097008a28b40d582210f4e0b440a5816906fa20e42048dbc835706d430286ff066d067600885c722e6151c19c8d4e832f0044204876d0eae1da408f8feb1f2639541bd900508823842097c0111e1a3fd411a8f6c81af248409140a18022220c6948e3e811707d400886311f160284045801123f218c47fb8f8b0466068c7ab40a1802218c48fc8ff71f1608cc7ab81a30022011c07985fb0c6247e47fb82331eae025c11389430c2e280c7fd81151c9e00444e98fe31fee08cc7ab83e303c63cbc1e98fd706a60ac47e08ff90f121a1c0d592de8117004402380f30bf6274c31891f901423fdc119808b1ead028600891f901f6028409780d7030307ec70540d78022274c06b82cb02ff078c798412f802247e44e980d701f608cc0fd8deb0596078c79040d780223f941198f528143011c07985fb13a618c48fc808b812e089c0fd801104da048c49682af07a622a2035c26504c100be4078a1a802714e4008c01300d600bc3d9801101ae098a017c013136600bc0c0832926661c64008403b941e0c2a008c02f01ae05fc035878d0f76028400d8371002609a430380a5015e02ac0cb839504ba14ac04587d10f9e23f47e287a50f56208c9d58243026606740b98845106e036403d93b3041213f41f483cb0e92004401d8dc1063634f2045c197072a09a412e817f0c0e02ac052808b065246ac3dd85d7003620a43c8858d04862114045817d022a044407080d90606328c10485dd0d060e84097425d872a022c17f41978116004c51b417f84ba035e0458013146e0e42036c2e3243101ae13e8263048609f4303801b015605fc036806b104d01b60508369005d01ae1a2813502fe181c121827d069a006c09988370116) (ReplayFast.packedGroup 6 0x17ba04ed2d7159901d615d816480cb004439e406380b2017643a895e80b30304174805904c227ea02cc01105d2030420488750d71015e0088664806b015c87688530022030402b805904d61c0404b80350e0208ac63d869f2916128c2ac8415109a1dcc9e9820880b30044135809721da488a02bc01100ae0ba4135870100c9015e0088701090e030420488350e42001c02b8991075e09ac35c86870ef21dd43ae863b0c861bc44bc82fd0ad610941f784b080af024c12e9383016500d64cf8acc800f001c064803500ea00f604080890485001e0088075006a032406080811596046c800887d1592001c01e9445135222ec402879912de057c55f949b0b6a2a9c87485a908ee438201ec08107522ae201ac011006a3e3402b8011000e3ffc02e809d11261d8401a807509324894282845d08320164779826b124211dc01e40598022001c7ff90d70022017403a80071ffe02744498761244a00d423b8b891e62024c7c685091fb23d64138849908ba158c03183671c16074402c4063802200d47c681ff00c5027600880351f1a018c008803f00ba01d404e8e51257613a48c3409d802200d40818f8c80c70424705405d802200d41e68f8c80af040c728403d93ea3f9201ac011006a394407e8688806b004401a80071ffe25ec7f7810b07de382a01ac0110d12004412c8ef3000e3ffc03a810b01fa3fbc7288765054e1264a658a65195e3f9422e89f5083203042824007802200f470580351f1a042400386e703fa078c7fb849d1e6209ec67c8a5121823f94468804f0c7a03cc16c403d83f6001a01ac1f5000f004401a826b1f1a158c003805700ea36bc6d880cd007a3cc402e80591502382c474810915550176155849500c648dc4ab809d026611e451a403d8022033401e805700ba382c07b862480bb004401a8f8d000e3bcc67c881500b903de0088035019a015c7c683d31fb2024c135800700ea36bc6d882bb092a027423c9222819b004401a826b1f1a033402b403d8022015c01a826b1f1a00f4066c2af029900f60088ef300ea015c003802b1fca00f4049826b1f1a36bc6d8899111f60a0c9e38167070623fc52087311e6223a4705810903ad032603a8a1a813b02740bc835706c500d600880350402382c00380571de6033402e824711563d64064820c819b004403a82ef1386224c8e184e313d900d60088ef304da08047058057053e3cc497688b9115a01d4003805d005623044a3864700223f941018ff70c3e108c333402b88ee01245204007802200ac7058201002200ac70582ff0022015c7f7802b1c163e3439a82071de63fdc01f807504f6461c20c800707e100ae0088ef3006a00ac0088fef0dce3fdc821861f1c4100ae008802b04063e3201ac01100563e34101801100563e347798fef00ae3fdc30f80351eb20784106403580ea0a6401782ee805700440158057058e09ac01a88ff1e6100d6008802b00ae3bcc7f7810d006a01d453a841f1fca0124489402b80220b1c1358ef31fde1cd40868057087e3fdc015826280af00447798e5101ee3e34135827f00ae382c01a814b1fde122439a80cd0ede235446890a1128a17b496640cd80223e347f787351ca203fc04b86e71b5e36c40ba8f3114ea0fd4212841f0d0a3fdc7f28229044e033423f846f058905d60088f8d1fde1cd4728848901fe1b9c03a817528122b5a0bad31915d9052e0088e5101ee3e3402b8e0b01fe3bcc01a805304d6025c03a8aab0296204c7f2862908823fdc0ba8f3103d629d474788b90832241c51680111fca01d474c813d154e2874964845d11261dcc2834175802203dc7c68e5100ae382c03a826b10263f9422081f11fed052e0088f8d00a61b9c02e88ab115a430446981eb0ede09cc798405d802225440df8ff70b2a3f9202bc0111de603dc7c6805700ba3cc402881eb117222b40ba803f04d6025c03a814a80af00440ba80570e4200fc07b826b012e39447c6827f0ac63bcc03a803113ba3f944ff81a882eb004407b826b1f1a394437380751fde041c24481af281205d20d7c09700ea488a02bc01101ee09ac04b8f8d1ca21b9c03a80571fde041c244873515da50249114057802203dc7c686e700ae07cc24e81ae835306a40df41af8022394403a810312dd015e008803f01ee09ac04b8f8d1ca23bcc03a8f3100ae07ac45c88ad0297001c0088075037e27747f240f780221a240088e511de601d40a58ad708ba06bc10189d51fee3f9451880f7120906be0088e510dce01d47f79409020212240bac0811581052e00882471eb2023c144884f118e232c850889f12a23fdc0df8fe50b2a3fbc08cc489035d03de86092df041901d603a80f704b229644e9839321e103de0088ef3002201d408e8e0b006a0a2c728805302423fbc07d82e105ce080c13781e9126a3fdc7988f590c8a109412980f680eb00447c680751ffe0464109814b041209940ba414b8022084c03a8fff1f1a052c08f87351fdd0466008827903aa0a2c7288f8d00ea3ffc13f8119133109e6008807504e707c424e41d5802201d4139849d1ffe07547c64273842609cc0bac0111de6052c7058035051639441358f8d00ea3ffc08c80fb1b6207c47988647258a075c0d2815911e205d474c42738022084c0a5826b1f1a0824154814c82970044135809700ea3ffc2b1828b1ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x19400d88f901820b4417482ed03ea08040f482e3106a1c840358acd0712095c2048035042609bc106875914fe0e8a032c0c1033619cc03280c1002602042b9854d10ea01b403a8a8922d2051c4c3815506be0074137854b024d01b60cd80650ae621d43dd801b192e46a403689a483370304009887518fe26cc50d825705da197a032c0c1002621d43dd801b140a23f403289b30336095c32f4075818226ca032c1b711fa0192036c67f00ea27641e187ed00da1b34a2881bc898b0a0c07d832f000e1dfc1e284f9022a42e4129843f00a600dc211922d0ad5060626284cb030112ce3848081187a314c259893e81db0b4418380ec83a319d40e8465d807607420ebc70b23e6197456b41d18de207440eb838e83a307449de46f1803a07447da41af835e094a32ac655203a1cec81140118022273a371c011103d02e600880b8833700440cd430580220c12369c01110311b26008881c8beb00442fa4601802218021d7c011075d1b0e0088a56882f004420b45638022158a061c0110185106e008841a8d73004455446b180221e2a34fc01115490f5e00883d686270044189469d80221f5a1fdc01107f51a5e0088a008a77004429d44b1802212c2068c01101a11a260088aa08c77004431d467780221d7233ac01122250f2600883c88ccf00445584665802229ca32dc0110cb5197e00887f28cbb004487f4659802222c232bc01111b519360088b768a4f004429342f780220bda2ffc0110bfd07de00881f6811b0044046464980221d8a309c0110c25191e00886b08c63004435c401d8022007210fc011043d18b60088a4a8c4f0044522440980221022012c0110049026e008809a84eb004413a40c78022031a312c01126e5122e008848a81230044048454b8022152a30dc0111731185e00891de8c2b004443c4609802238fa076c01101d916ee00885ba8c0f0044521460580223b1a2f7c0111d390dde00883768bdb004431345df8022530a2eec011293d0c5600883148b8b004482145b78022524a2dac01120b916c6008941a8a1b0044286458d80224dd22b2c0111a9d15660088d9e8aa300449954547802225022a0c0111b2514e600892988a5b0044462452580223992289c0110f7d141e0088da48a0b004475b44e3802236b2268c0111b55131e0088f2e893f0044778449d80223fca24cc011105912560088fd6891b00447ee448980223ca2238c0111fd111860088fd2889f00447f5444180223d4a21fc0111f0d10a60088fe287ff004479543f580223f821f8c01110610fa6008882a87c7004441743df802239321e9c0111fcd0f360088ff0878b00447c743b7802238321d5c01120050e960088ff88747004480243a180223a6a1cac0111f850e4e0088f3287230044730438f80223be21c6c0111de90e1e0088ebe87070044776437f8022376a135c01104d50dee0088e7286f300447e04371802239ea1b5c0111b110da60088d8a86cf00447c2436580223f521b1c0111b790d7e0088e9e86b700447de435980223a521abc0111a690d560088da0869f00446c3434d802236e21a2c01106c90d0e0088f7886770044701433980223fb219bc0111c110cbe0088f8a863300447fd430d80223e42181c0111c1d0bfe0088ef68597004479242c580223b3a15dc0111f110ac60088f2c855f004477742ab8022381a153c0111d2d0a3e0088f26851b00446f2428b802239b2141c0111be909fe0088e4e84fb0044718427980223d52139c0111c7909c60088f5684df00447ae426580223cf2131c0111bd509860088dcc84a70044720422980223fd2113c0111ff9084e0088f34841b004470841f38022401a0f2c0111ca907860088f9283af08f400341d583aa13446fe41d5847208fc6f44079851e01e20e8c23f0d9106be72282391c75057e0408a7c829b00440b383bb06c9052e228944281ef06ac0a58387060206ac008819701ee053413581210eba057c3f48a11000e1f4c39c863a82bf00440a685c914cd053600881970e42057c00d80f70daa205c406847b090206bc6a788b11d8e0cbc0a687870aca1c243e99384835f1c8440b847108f6203436a819702be006c07b811d02260df40d785d524764a4c3c3854f029a0cba0d7c01108f6205c00d81af03a21c247778ff313660c6490283071f7d0746240847b163d06be05380ad030626ca0d5c19702be03dc90a837d001106a600881ab1c7d065e1808a1a82eb0044003805715160eaa0b2c01108f609aa0afc30106c1053600883d102560c520a5c3011366004418080f7293e284443780098022002207bc30101eb02bc50d40f38022059c53440cd80221f3c3e9882a8003191485090df0002222201dc0111c7e032406687690076082404ec11f0e6100ee00880cd019238fc34b82d1013a26341ae81b5222627ac0ed803b039203ca01dc5fd007503ce00882d10dc618541af87a915ae43ac1be8196819b004471f80cd04be03ca066c0111c7e0324519867f04110276008809c8193004436991c31c7e4cbc06480cd013a0b42079c1f10f0503361ad83a48193004451d8a52813b24c4006949280eb1fac1bf406381022d6a02ec01113ce34c44638e1121be07940ff893680b300444878f24806b00d438182e300b900d600880c1006a01642b1826b00c6106c04e86f701ea01d41df875b0cee) (ReplayFast.packedGroup 6 0x28f435282e70836261c15d80eb09f900560e480c1037e1fd41ba82cf01021d2c0088c510dda005400881c9018206fc3fa837500260e7c0f784b30e96004c1f0834705cd005625983c502420f32008c1c90e961eec06081bf010206f4306853d0026004437e801526262d6c04d80d5033630b206ac0810b5e42b44a588bb01aa309c8ec82e681ab16bc856894b117602046e38560813702045f888e317ea0dcc06a401581821eec306853d0dfa004c373801511c616bc26590ad129e0b9c4c18a3c802b038404d884720a6030429e86e7151e1eec30682c70dfa004c040806303e614a4616821306ca161426080150f0e311a109c4db0337066c35a41f3810215a4265840b06ca069426d8b0a81370304547800880231d2c07087bb0c1a072406081bf03e6084c0fb86fd059e02045ad836703ee026c63d86fd094e0b3c2a4855b0a9e0f2c00841f78102296a0f9c1f30f7618340e481bf0fea02045ad81f7045a211c4c38364845b03040098987045107de3dd860d039206fc3fa874b03ee025c38e42138fea02041b9856106e907de3dd860d01022d6c26d81f7108e03044c3800883ef18040fb86e1069507de0fb834a842318dc36d41f389521d2c070812313c6006c06787bc83df0d9c42381e083930efc91e874b077e2a2406f80e10b761e4c3f7852c837f06fc04080c118c6004c0609107030a0cf4437808118b20b440a3851f06da0d7a0dfc081034a2c542ed8013034a441c8a48063067a02040de8b0716022c3c01a85ab12b242b4167895512024f9c16841bd837e020462080c1037906fe0e48301037d07260df80811612194c04081ef03e6072461e41ef81022c240408c390ca61f740f790a305a107ce37481be83df217c009886310d634620e4c2e50102068455e841320c62ab42108c34838b20d44338408837f02040deca61097506ee46481510f2d066e1b98dc7059e43ea079c0f320c1066600d837683130b3c28d416f8b824382093d12f1319041e3b3876902a903963e9800881470aec141841f087d01b62c9816713f901963e6869680bb1db42a1405b8c0a14e421286b101710106116826a807307242894003a57607bc160400180ba0b8c33f804100da10248e1880f00020b34032400180ba0b8c0368001058a0104204880f0aee19fc168801b036e05bc3ec8003130a092427a886d03b6082427d805a8007051c3578371062e0d0a000c04100da10244078577238619fc02e82d100361c840518001062e00e49ad8065036e05bc3ec8003250e1aba001c3790c3e222445a8947111a43d41ea828f072a0adc1ad4001814619fc020806d0812203c2bb91c300ba006c000803d150601940b787d91782000c153406585c609ac3be8627055a0cca001c2d100361b34032947d00060e843ab8359021a041c13a92bb0915000e001825506f50006051804100da102440785770cfe0174171826d05a2006c39080fb09f60b3416c866f14322f040b786c111aa0a9c3ec90a1000207244a8828b03de09d2051c67f05c60104036840923ba0174204803517824d6c1c88409238602044338491162e0abca0e84f5143d01b6168837d0cfe01b4020805d05c609b4168801b0e4206dc36086cd130e0cd410c80a30f06049c0c488c721420f6c0728311063a06fc0cd418983120c4418e819907b6066e73e90871ef5066631481bf116a251c1ed81990cc617cc32182111e8d066674090871efd06261ed80e4824f19fc28890eb085a09240dd40e59dae3aec76d868d0c86084446382fd0cd2198c20c861d0a223b4a051c05d05c619fc03681b700361b3402082d1235e09240a380a307b6192472e86af114d028e188831d063e0f6c74286af1cf101b602e82e30036028a020c67f00ba0b8c00d804100da028e135877d0dfe1be430a85cd0432261a036c0410cfe0174171826d00361c8401d81b70d821b344c383350432019403680a31e2a3b2c78e868d0c86084446382fd0cd2198c20c861d0a223c0a051c2d1063a0c7c05192871365028e0a385b728ae3ad2036c05d05a2006c37f91af0492051c2db81c9014601b2020c67f00ba0b8c168801b071e078411380e500761b04366825504de000c1d186ff235e09240a385b706be072419181f28007187c87a896112c642c4456804100062222072c227071e187c17181e10e4209ac3be82ad0566084c19681e480bb0b8c01a801b0e4206240de80e50cfe1df43c286ff0df2185412681c7024e066400e80070cae286c02e811503c906660e3819a824f0b4400d840907e6261c1c58065033103960de81890036039433f81c7049220ea072c1fb028e470c8d38577037a06241718035003619fc0e281c70efa0b3441d86ff0df200f43dc887f0fb2078c0e4812700ca03944c380c6824f09b4390888b024e261c64383c7092a1224230833b0c3a22f20f4d35b007906f60c482668337006c4c38065136506268fc880f05c61734204865f254e160c0d14155889e083420f8228824f086433340a3863e0c7475a406d9e3e0e3c1908e6a80cb0eec10c871705ed00d643a80650f76511c8b486f710ea43dc63f83290d7600d400d806511f203042eb82d1031201b4204834d003a1d2c0a389b306be2a24a3e80810b6e049c328854b0b96028c137406d8036019447c80c11686261a035c35319761abc135403590ea)) (q (ReplayFast.packedGroup 6 0x1c607d824d04ce02bc00382b700e20cbc1658265190a094a038c73b066e131c138827f00aa0c6c201818d112201dc0388419006e42e42144091857a0f1439d83a480ff1c8403f87790ec2034407d811509e613e40de82092172090c1598091021a027c14192c504c104363bc876109f213cc10490b9037a1db407cd2a7000e1314119817904c5034603f8779041200f403f8779008e03448e1927b018d034601e81cf01a2043408481a304c503460e7807f0ef200f43b680070ec21c84a2080d10832042407c41cf80fe1de401e876d000e1d843908283065e0b2c1e281cf2882099414281d2839f1de423b82fc83770a0c175832e82f309c42118440821b01fc23b84eb037a090c3b082b304f6024422e876d000e1de4390820b039e0d1c0e98621085103e6141828d066e098c30c8233048903460de90b909fe090c15984870d0e0244068828304c609ec4ed88f704662332068c3a714ee0a14132409f80aa027c1978a51087d027e13d879f03d501fe017833b01a202e403f8041015d01fe10480b900fe4a6c4dc407f82461dfc10480b92172469c2b884470aaa01fc3fe91ef04ae49d402488590126027c24d82a301f2209c0bc88470e3e020434c906f22e6148409982f10136298c6be824b18c606ec58840d1805e02e401e80d1068649f405c80d1012626e4003872108ba01041268347021a0cbc16582bb041e0992086c10d05620ce42cd8278868f0a0c14683370b36098a1a1c02f04110cee01780b902360822017c2ed005e0ba2199c10b00790cc63e387d50c950cb619687410e4e0f12196c32d057509ce22084d304e50cb639483cc8657238c0c9852e86531a24046842307050c8619082a6859b0aac0828260821f043c16643238a4e08f420f8382864310a428c8318860f21140a74205840a09aa17ec283087e042c15d84eb0ee606f4211832e8023004430342f789a21cec1b542eb884610fa0bec0a5023e00fc422817d0b26438216cc453017616f437085650cb2203481f42cd8576042c141410f821e0424155410785760cbc20e843e81ab041c06a42bd8e521c8c19742b3876e0f4c21183a484870a341ff8423098d02e622180b90379071627c81bc82df15d42f5414fa40a22ca08dc2e508b502a620681bc807b00f422b808102de2b2c08d85e6807b0204159814f007a0714121403d81020acc01e8ab90f6e090a01ec0811572053c04082b3007a0adc16c8aab01020acc121826d02a20acc0c6843d01520eec55385670752053c1aa85d101020acc01e82b7247a02fc15e936f09b22afc4d582cd12710b665038587048505be06082b2829f02041598243029e281c0b7866105662a0c0548aa70a16020455c816707b20f3c1ee803d056e174c2e888350f6e266c4d489ab135a26c4555866b11d6260c48081510ace0cc449c82f1080a0b3455f82d9037a449c1758ac126c24dbc35480bf15924d5491e85c30c2e154c67842eb837a104c664936685b3071c16842cd8566245c0de840715662b020a7c2b3150602a4553850b01022ae41e783dd007a0adc9b58a97225e2aac0a78ac1017e159c2e782cd15961edc298936f13562afc49c8917080e06f2166c7ef04ba0bda0b7c08115720f641ee82b304860204159803d056e1bac4cd89ad13061d44254830102de2b2497f8abe85672aac0409358815302a422b82b3155502a601e8081136a0fdc04080a9157e059c01e82b70ade16fc2ec8ac912da1aa40fbc161000d02a60b385d9010202a41dd8aab01822b2c16687e9159207dc31682f103762ae2166c0a90ade176451082f683ef00f415b856f0b7e020456483b503371aac0fb40a98182066c5558a0701022b2c01e82b716be26d41fb8ac9110e26b44c180a9095205ba054c081007a26d41fb8ac90fba046c15b8a3d01522b0454d8ab8815326240b3856f0b7e143c264925101522112159c2d1255a02044da803d05660fdc0608833159641b455c42c7895213040764281888209e420f841d04c609c40ff8767050100d601a82b7834e030437e42b38bb60baa156c96f09860204624428f81022c2a145c08118ad0a0608e826a84eb1ae4358837f045e098a020c481049201048e1847713a6297c1358095126a2c8c1404249809201041768095016508b62bc94b880831474116848105da09242fd863d0c720fe4020826b06ba051c34b42498a3a0bb424080a7045a11dc4e9826b065623ec37f8a5e845b00bc116824904af143c22290b684931204176869e845b1204237847f2386169c4e9854105da1ffa109c4090c9907de1c2800683e72894a7887231109016e02d81ef888606f20e4c0811851071e8fb8c771a4506fe5bc80108337245c0de40eda37a06f206ac64d0eda02e204dc6b7073100563658ad6802300d406086fd01820044259801303921d2c0df8081037a00541e0923701aa026c61680ed1839026e04d85692562253c4c186e70e9e28f435282dd0ac602ac5a540d5802a0f043a5923701be072416382d3084e026c16890f7060e03540e3853481ab1f3463a831481370f041948856802b005406081f6802b030400884b303921d2c0df87f5037a005404d89870182004c167808101aa06946bf40d58ad24ac44a78983147a0b9c1e2409b8182004c00884b3037e06f400a85692562253c4c182cf03921d2c3fa86e70e9e) (q (ReplayFast.packedGroup 6 0x35a005c443037a1c1c04782410015023e65f901280e701cc212841d1bba090470e407380e6090477f8f111bc2134c71940739c52107c80a406f884a107470e82391bd90176369902080b31b7c0f740579ed608d478440558122001a01bcf9908463e7a019c05d03ea01bc02e805900660a840f680b90eca0f92019c05d00b2032c019875f011e00dc33b812101d500de02e8059019600cc3af808f096201bc0038073006e015c02a841f024a24aa075c05d00b2032c3af808f096200f44e2819c811f18ac0ac403380de00cc05c4073870608dc220405980de06ec05c803300ba01bc0dd80b90242014c14a82ef1386016456b405380a6017403781c080a7014c10a805c80a7014c037805d000e12c41d78237088201cc137808f024200f44e1819d04da001c14f805704a2080c31d408f800e08dc02e806f096201cc1378441017209e43ba845f04e6044c0f682ef00ae09b40f3407390b21024039817502de06f2039c0070e4a1024090803d00e606f4274870c80e705e43bb80ea80a70e340dd806f0706014c0038621070e0dfc02e80b90c7612a421186430e4606f4a8185050ad62584858894500e613d41fd40738d1a0f94136829f053a2dcc379850d0cb60ecc10b405380de0e0c1bf805d00a608541574053806e0e1c20f805304fa044c199405380a60a2404781010232227444a80728383080c05c41bb840601720acc9e501ee072a072c683037901be02e8159037609241778477007a01bc14c82cd021603f41ef406f81ca06ec23b8159007a01bc258810b0ced06ee0ac8ad6833b03f4286415980ba0bb4037805d056e0124090819d05ca046c0ac862f15d6068e237888e833b01740fa805d0012048403782b70fa6056600385c5019619dc39c863a82ab07d407b410f9106002207fc2e1007903960fa805c81ab16742cb85a512fd027e176803c80df18d402e84810a2243ac037809f0ee21dac4f7409f8ae201743708a0b12ba03fc3fd82151452174c110406fa1d6143c2888481009218d402e8555081e00bc370895d01fe1fec50b405d80ba027c02484810c6a43ac56b8a0d0176114c04a8099014601bc94d40a38dc2282c3fd819c80df017404f8511090213e4037409f80ba47e402e80d5013e0024051881701ca02e423d896905b20096012836081cb027c07240f989721ad425780d781023142051c0d500ba150c05c89930cf606f436e80a2813f035404f805d01ae03e405c862b021e1b8436e8483014642140de410fa2a203e606a80f900b9035e06a805d01ae03e6180854281af07f405c40d5813e03548e184fb01ae03be023929b0175035e06a809f09f6017405c875301ae06f43c080a3814609d43028175083e08bc1c140d781aa027c27d805d01721d9c90840d5813e017420480d5241606f204fc03d021e19b402e406f8eda13d404f405d80ba00f4063806f008e0174489406f80ba00f4344810904d601bc12f83c501ae0174409843f058a025c34485410d3e001c56b8a2f145a11e4077837104a6014c07c81bb011a21542b540f983e201be06b805d04d6204c04b8689007a03e40de806f03762b5c516847926761f3c3128a5c81f3035c341803281af0174087803c80bb001c008805d056e0c1419680d703c9022e00382bb0a4e08cc953827880bb004402e8041238610240458155247206f2045c01100ba010405c9239034501764818011000e06f402e8047217203e4051815504661024405817504c501760de86890a4e073c21295070119004600884fb081213cc27c805d01f21974953864680bb012485c82048023004402e84f709e2022a02ec011056e074c00481e300b9004600382b70d5a05640f580a709da13c423c800903fa09ac4d981c1002107ae05d809703cb07f41354159800e011c05680450d120a3c34e8159047a0dc2045c1bd000e0adc0e992a72172022c0dd41d384d6001c04680910e6e1cec12f805d03c1073e34480070646028a0d1c0f9037a001c05181a305561d0415b41a3800e06f4051823d034507061cd84df110505d6220841f04f103e607c84f30cfe02e207cc1bd000e03e43b980a3047a08cc14081750347068c0fe83828347107c0fe852682eb08f4953837e81f306f400380b903761d8411e80f9065103fe2e1881b001103462e484df07e102d627581bc813f00f4204801d041a197407f850103c900ce104819513aa0484019826d13860f9402cc4eb2386084c0de4033841204844ff819508d611e422e8215000e275404f80cb20fa00cc02280b500b2034420b810da38603ae06081a681a300f403f8308816b138c19b84d1098e0e9424f82a706264bb431188b9115a070418b837922da418204fc63b02ea12c203bc1f5005501c6421888280b31c8c1db839304a20f4a015c05d00560824023824d04ce001c0488071065e0b2c13286450d1643e4129850900b2024c53280b508ba0f5a038c05d005608241338007007a1cec08483368057082401e80c7008e00f416a857d148200ac003845d01220f5c284892100b1017603f8121022a0824038805d00ee0ada045c2330e7609c203bc04712e2022c39d800680bb01fc15b812106d60da403f8115041201c40238077000e017423d85bd100d01de090807f022a082403886ad012201dc27880eb136501de0908209022a4a9c2f689d307ad) (ReplayFast.packedGroup 6 0x421417682b7227203e2005c58f0b92170c00584a9001e00ec17682b701f201648b1840d022e537a01dc0530b92002c01d85c7234e01a4035800f00de01d604381bc80df17242e1800b08320164033406b895200cc22181bd254e01bc4504069801e172401d800b03fe12a40774065899a130c35a4053a3f200ee00584a90b8617242c78065007609ac56b8a330246014c033c0010df900ee032800b0952170c00985c9103600ec0e8860915ae28cc15b88f501f1019600585c30b92163c50d82ed056e03e402c811322c501660de818109821ad2029c0f9124203841638090803b022c29392a700b208fc2ac400f8b86286a005c5c915ae1724507801f1276003c090811d003a07d40198677012e00c402482030015007600781210b86004c40d86c903ea04bc14b91f2801f014c15b82d30b86003c40d85cd0039003e2e480650a4e09ac04e800e80cb014c15b82d30b924a9c02c811f001f003c16840598bea1562029c5c3000100be040813f19ee318c58a818d034204e401e935f02b600bc5ff8abb2266037c61082f91862212c0bd8867011204ec9b48a9b05ba06f427b817d024500be67b8c63162a068401e818d02724d7c0ad802f05f2219c044813b22a6312c3cd8c210dde0eb43db899b135a260c8cd936f037a02fc27b93e113e100be67b80c118c5009e0608012802b13740de40118b9a00ca001c21b0005003e1be80108003286c007801510f603343c280010bde006c05580a5022a03aa007c87b0002003c16887ad05da091c12c80f70026449494485b701e62b32000c01510f6003c0008013004e0bb450181d70c61009e0098a030cb900560db887b002647e4017803a801f286c43d83e9036e004c17691f90cb900362d8821e800714ec001800d04d6000c349853b024a003c10482b510ad003e00a80df022a1f4ca6289b2801b272c03a4003802a09ac34a853b0c16183c3018003001e003415b80db106e1e1c9c986e122a209ac05086050f6a03e2006c00f0006003429d860b0cfe1e0c1858064801f005429d826b023e003c36085cd00a5003e135860b0c1e180c00787af0352009613587af08f6205c16c83010049003e00a853b022a0b0413580030c1e150c05e4003801a09ac34986950c16183c301802100321454062810303ba009c0a6800f0006430c2e988831a9608741b1831d030d000e1358693004e008400c860f001e0d14332814d066a180c30580c50206077400680150d2a14ec34285fb04da162c1e8800300b2019c2df87f10bc201ac08482d107b22392033c26b0906151427e4059999e2c8a001c26b0906005429d80590006048a02cc26b0d26009c01080190c1e003c1a28125056a08246a08b22804f09ac301860f0c1603140818015056e0064013853b00d2164c241808501060f1c64382c3022a038c03385bf21d6350402c406783ba019a041c0190042054c04140698a2a09ac349869500d20f1c2ec922680d309ac08186030c1e182c06280150a760b0c08a80e301be321c03441038c16183c30186c10d96283a062c7af0f6a283a034c2b703ba43840ab8067910603e4807400d84d61a4c29d860b0c1e180c022800d0042009c28a812b025a1994034808500ce0564861886d0f5e174c2a38175021d0216307812505861a3c1e340678c1e182c1358603001a120c50787af10da019c2c5806900420114349812d0cca04a428a80150d2a14ec0428ccf0aee020c1e38c87057e0b0c08a899300b253143e28b3e810b0464087408381be053a034c26b0d2614ec42b83c100e9019e29090ea801b011400a853b0c1e180c2fd826b018a193c00685d7077a272c03380af0902059424180a7010a05b41cb40678bf6180c307860b0a7609ac3498045002a0314160800d0106040c41b806900ce175c02287bb050e0512081c26b0d26514c37040838bae09ac3d787b5010a2722006c04504d61a4c305860f0c0617ec00686bd0f5e1ed4042856514120b642e187b30c11003600a8083008a09ac057848102ae00349a88144810714ec022860f002a0314160826b0106040c37080bc820709ac34980450c1e182c360801f06161992041c0150a760114307864f078e020c081815784d602bc35f80a0820714ec13581030d82236400180328207011400a853b0c1e193c1e38083018a0b0405080bd83b220da041c53b0c1e005406282c104d64d6c8a985770dc220dc05280690d1e164c2cf83311115005613586930c16183c30180bd002a020c8928a83029a0c3c081928904d6514434b41038ade040a084c1e1089e09bc1c781570359040e2e985bf0895020e135803d0d261b1c0b281cd0c0a28e40858274802b09ac00a860f0c16180c05e86930a76020c3638acd01420f0442b408384d60054307860b0c0602f4349853b0106220c4868856810709ac00a8013007a1a5429d810924ba020c081410982de09ac30780130d2614ec2fd8125056a1f04084814d1599042601e87951c3204247cb41758d26182c30d811882df4494009853b0c160b0451a830b0b6e278200ac60b0c1e180c00a86c0820739640818fa682b309ac34986950c0617ec04285650b4d049695d83ef0d8d0466305860f0c0628443d789868203020457e40eb8d1e26ca046c0eb0846033404640eb8b1a08fc2c6823b1e0102463a181930d69023e20c87a10956)))) (q (q (ReplayFast.packedGroup 6 0x2be057803c815b02b401e412f89e200f2096c4e7007904ae272803c822b045401e4121824200f2093c4fb0079047608e803c823f047c01e40df81be00f2092c2e7007901ee03d803c81b3036401e40dd81ba00f2070c0e10079034e069803c814b029401e40ab815600f2053c0a7007904661ce86e4822f020453141138026184a088c1d5006504260da82a4820700641a840f990ce004a07bc37707ed03ce00589c081df002c37040e9801605aa071c00b026d036e00589de81ab10641fe40d1888e06f2067c4370379033621c81bc818b13b40de40bd89c206f205bc4330379028e21681bc814319f40de409d886a06f204cc5710379024620881bc811b103c0de408b8102305a043c081184d02160408b0681070204586407d81022c5a039c081186501be04089f280db0e14019406b837a421401e4065837a13dc01e405d89ea06f2000c001005d016e2c280cf1cd10166180802e80a713a40de403b8362013c31e8257234e42e495087ad0a56014c66284ef00b21eb42b8805b0076118a02cc00b0ff6016202dc00b0b2e099c1f84053a34e013c31e92a103fa1eb40cc81b107ee14ac19e90b90036002c2da824f00a617642ab85550b3217541e494cf0c2e140c0968c8f106d014e005804f0c7a4a848d387ad0b6a07f40d885ff217215c400d8053085a00ec4b240598f5e0fc202bc305000d014e005857103621ff4933842e8037010c00581fb00a6006c02c83fc8037014c0fd80430016015c00d800b00f6047c41b81110449016604380578402189a029d4ff0862010c00586d72542070c3d685711a72006c00586d70d8a021c2d98a990d3500ee54c9428804b2284003832f046609c2005c01100161cac008803b004900de5088032804b002c56b401f8026197200ecdef083a10946f640179ece3d8c20f8df0801f110c0de800f002e00dc6fc4017883a10946fb400f8886003c0de4005888606f4019800500ae005c20f8dfb0476378200bca951f35001622181bd0066001400b8425150e00da00bca8d0065001620e84230009003e7cf8dfb083e3e6a005c00f002e00941358047003a047c0198a11001e09ac005898f0b6900760298017001e00941358047003e02ec00e806700b24e2407c405390fa009400b800f00a6191a012c00b002e01aa00fc0a7001e005c2b1805b004a216c0078017015a029c02d80d1131e009400584df07c601740918a81003d0176019800f015a005c053805b01a2263c34484ed08ee02340de405b802e003c005826b1406274c1f885b50e22284408f8032804b02b40058515001e005c05380d1131e1504111835119e5007e3e58208802f007c00b803f07de0094053805b13f2137c0c1805d0a2a05a40a085d313650176053801f10b5016e02e8024807707ec07b4025802e047c01f80bb08a607ec007800b0aca196481f880d0c1217a40094017803e005c04b890b165627e200fc03b1419005e00f8511001e005c01290ab0d9e004c05d80470cba1d9c3b6805a804b009402ed1f901ed009602982b7002e007c00780bb141625a4023860906020164302800f0049005e0078017014e01748fc82d900a6182202ed0ab0001007e007801f090243ac0248635141a02ec2298099012a4a6c27c80a2803f1a0c007844308f613e400f8a0b00ba47e437a405d88860454005908500ba11ec27c8a0b12d247e427c800f24ea002c8428013004a182202ec1271365015e782823b1f3d014e1808012801f07d400782ed00a6003c17186a105da002c8f9907d03ae2b5c02487790909014e07b8ad6801f003c02e81550329003e029805d001e07d433b405380ba05540fa805d00a6003c03682b7042a02dc019806513d2015c05b80331366057c12e8a1080db21f402e800f001616440098215025d017602e82e1032d01ae04b84df00d501760658053001e0bbc15b812123e627ec036805d00de06442c0825d065501be37686eb235a0a2a036c00b0e1647cc50183f080a7014c177806d0d42044c09086a280db014c177800b024201b422880ad13a203da036c1f500a60bbc090811d0066003c00589a700da27940bb86330fc621bc24c406d8242044c03e84a50946156c2d18cb080a7014c032c2e115ad014e01d845100a6135c26d815505360a5c14c84a70a9e01943088acc80cb136c26b85d50016005c26f8ca500ca01ae1f187cd07e101960368acc80a711440378154801f003c0de8053007a133c25b806500d6470c177817f07ce069a037c29b0532128a035c065001e06f4029803d096e133c266800b127e1b3c124905b01ad019600781bd00a600f4032800f037a014c01e84b70986133c15689bb0d65014e02982ed001e12a415b915100b1014e0078053014e01ac0aa80d1124a01bc17681bd0952047408980ad0066502403984b30c72068a037c053014e055450180d080d7014c053806b03f203da035c00b01a2137c3e583e280a71b5401d82ed001e12a4005805301aa1fec08985e9029612ca034c36f0065014e02982ed001e12a463984b3194a11442a781130941014e2d185990b3e0bb400784a90016014c0fa80f71216063c9c991510965014e2cc859f001640fa007c00f010e004201dc1b1036a03da007c00f095200ec177906901d2454425e81a6807709243408a230886115451c400f8952002c8c68a1b0016) (q (ReplayFast.packedGroup 6 0x1b42067c0e300dd02063908080819b1c840bd4063866a018a064c61b00dd031619f806e8187185c03740b58e4205da059c72102e902be19a903a815b1c8486740a7a20e01ba051c721298d028639093b4813f1c84236409d8e424e92049c721275101fe897806e80f71c84954404782ce01ba020c721110500ce1de806e804b007c23c80248053175c9a940258aee1f4c4454011804a27dc008402588f600a40028165008e010405980330222024c01280fd035d01b600991c304d1010601489f703f60592014c2010021009623b800505aa08c411f82b71eca470c05a80130846191c3b98024803f15fc002c0af000a047c0084017859e238a007c07503dd00160578037001e001405780170cfe0adc16985cd0575005e0078005014e02bc056801723860104014803d03fe007c2b1896b01d500a605783ef0021005e057800b005e005c1f7806c802f0adc25a84cb015e002c01786ab000a0e1400380db0906502487080d6801f003c0574005815e0014007c11d002100160578005056e002c007848102a5003e0578005056e0b4c03f81070b9a02ba002c0a7015e001404f8041013a003c1f780af013e010400280a7013a003c8e1800b005e02b41c2807b1366481401881b30bda00a2007c033001e08c400b409da3e619e43bf407f815e00de005802f00ea01b2002c0ff015e02748e180ad014e00142b18b23006d00168fc8004806f00dc1f7807b0141001605380ad013a470c00980af008201fc06480050eaa0fbca5e8b2313f24c14050c3071365027605785cd00fe0adc02b80af01d2002c056848321c2004c04a8883169626ca04ac1e1044e1d1c114407f815e081c0084079882a0374250405d91e603ea01cc01505c900663538783056d005602e8015003200e403282db0141017600c809d0072014c02e806500f20c0401c40158032027401c805d056e01fc032801500a60c0415b802f034205ac1478a47010501fe42c90b3023501e62e9804921d64b8404a85bf12d900e62bf8038809b1454a268149018500e600c80bd026e033c066800d024a0824026803904d610ec3e680788073049400c80cd001a033c10480c5009a17c402482550f9a002431c90cd0a1e49d400980a3013a0b442db88d700fe51f4098800303b600e203fc0a5002601fc08185510043439c46b802124b5040e03183c307b23e5a03fc7c30c95013600c80cd001a033c092820924ea0274168804914ca0294026804f936648140a1404d80920c54026826b21d634e42c980ea809b255c01dc44913650066093800d0032012403f826b025e048200cc04d009e003423b803b0c7211a400c88d7020500ee027803b009a003434b835313660124084410382260b4201dc12d0032049c027803b020626ca01dc22b0bf600ea096c049009a003423b84690bfa18e41878696824f0294027857e809b11dc093804d009e04b409180a4825b04b40524127809a01fc0278477024e02841748122824f013423b84690bf2434c03f8127001a0494135811f043208240c581de824f0134093812f88ee4b82096c07f05d2028600684770141049e026807f009e003423b81210b2a047c234856304d608242fd822b05524f5c31f803080ff18d4096404f860201fc15b82e900fe0adc09391c3001a0284366804e814309ac02480a082370304419407f80fe03de0b0802e81230c7c168407f80fe04bc095804f001a18d43178125011b1c841358055023e4bda03fc02f08ee068403f80070d520a3a03fc635009f0124234400d8c7a013c03f800d007711dc234400d80fe003401d82d100a6017403282b7005e0e0413380070d520684147407f8236003203bc1550dc61d1c39a83a4801b06040fe81e303ea013c31e822d00ee07ec01d82d104ce02142bf80af014a11a407b808d012201fc15b888300ae211c006898680ff01fc017407783f6060401d802f05a2078c0fe89b300ee01fe1c0807e80ef060401d804f110601dc4c385dd077e042203bc181056e07ec03b4183834a0a3a0c0c03b05a200bc1c08008818f089c39d81e0805700ac5c480c68077053c01d417f877e01ba0bec09f056d00767d4832f10023eb200bc1ef003a005a040c0810bc505ee04085f682f302041d84177810235fa0bac0811b0105c60408bee82df020460d416d8102313a0b5c081160105a60408b1082bf020462f415b810230020acc08118c9055e0408bf882ab1b8c19c872f0799054e0cd802e829f06ac43e800b01e90536040825b01ad052e29283191d560c7478941458bca163c07084a10ab605c2078c0f11005050610c806e81e703cc037408d811a0342096c47508d101e603c877d056d039e38280e681ef03440f782090132469a06ac0e10079007e3b391c3003d028604b92e0810f04b415b40858ce21dfc15b407381420ada000c013288a0002037c06f030a0694042404380860352037c14d018201cc042806f028a052c15c813d01ee4544032812f0256021c0f981c881ef00bc41989870b1101be0a580c1029a01bc07b802f028201ca0a6c14b056e03040448072829706840424145810230aa0a0c2e5025604bc0e48421010d04fe09b82b682771c1415b413983d20ada054c0a9094103ee07d94f8824703ec17a40b381f602ca01ec12300790316062803c817b02f401e4137838a00f203ac0750079) (ReplayFast.packedGroup 6 0x37412a8093013a1a9400286c3061a201401a899713421f4c48d831901a201e41d5847d237600040388537091a03240a6871300c5008601980430082252c07380dd005e001401b80f701f202ac17f85af0042034c4fa84708067039c04980dd000a00cc01b80ab0042011407b830d05fe0c64238807904ee127408f8302808b00cc02180e701ba0954049802f014614ec001810f0fa605840f885de8067010c0208981123e024c0178005008a01fc02886a500fe119c2dc80dd04aa00549a88037025604540b691b1089a035408686e701e2057c0ab82c30fbe00ca028c02f000a058424e40458126001407280f7061a0c64088807900ca1272020c8bb0d4a00bc07b88048043039c04980dd002a017404f863500d2026406b8003021e00fc0208fb6800b007c0028019806e0492002c0430f9e1f3402880dd0c66027406b91e70132514400c801500a60b448fc8003000a148c0228060800b1f0c3e787cd0fa216dc96490e70abe0084104811f000a02da030d4610159014e0838d98809300bc1688049000e3c6c18e83111d62421c7e7405180861f3c3e6802f05a201241c0800680930e0406340438206004a007c0ed00f201cc04780431bfa042c03c8073011e010c6fe800f1f3a01b40068ed9095203ec3308061041201440b1404380f2003c039808f1f3a12a40248053008601fc17280f88093023c03c800f00e63e740248075012e0462047c24700db01cc007806d01ea032c04b90170092023a07ac00f00f201cc7ce8049012e023a007c4a90cc20fac20e81ef01ea091c20e80ed0cc20fac25481ef00f201cc007810501be3912007c41d095219841f5800e81db037412a4037806e00bc180857e806f068401b807d010e02c42dc82d107020d24320409f8c6a027c06b80ec806f03042bf4027804e00dc03e400b8016007e015802e8003007c0004017802e000204ac095000101c603880008207046c000408d811a0002063c0c7000100160028103000101de03b800082330014970411382a60002021c0050085015e02b80008037001400d411185ae0002045c0050115043e0028a6e81ff03fc000410d83120002084c655000103f6000800501f9015602a800081df000400280ee820f228c00040dd800a037400040db800a036c00040fb8b42000207cc0050d690206002808100010336066800080bf001402f40f5800a28ca062c005018903ae1dc8000816b02d400040b381660002056c001000a02b2051c00501460002050c001000a028204fc09f00010276002809d0001039e00080050801024e00280930001038e430800081bf001495d40d99336000206bc001000a4b6203dc001000a01ea06ac9950001034e856800081a31cbc00040bb8e760002058c6a90001026600290b50001023e00280ba811300145c94087800a0a3a042c741000101fe260800080f31d1c00040738e720002036c72d000101a600286b280b700142e5405389960002020c6ed000100fe1678000806f218c000403580820002015c005000203740cd4001800200ac071928701d500062bf80008057030403e81a1000300d409c80011365008e7cc83d907e90006002802302721ad40ac802b017e038406f80d711c60eb43778001135a248c0cf80370156001401181390056037c0ac88e3075a038406b86ef000226ac47580bf0d6a26b4491819f089a124c202853f01b2034c2948031091e12a495d803f028e026403980d0807f04cc17888c3073100ae011802b02720562015c02301f2014c02d8089073201fc47789a9135e17443db802b21c601fc3f08089073214a408f806901560294347815d02320b42015c005073214a401580d70d6a05f40b48151007e023c203856d127a141c1ec8d8e80b7001404485290056035c54286b511c6016c01787dd152200fa015c0870055019e2d1807880b702240334053811226ca011c0050046060a01fc17d027e02c2011c06d00b6008c04280df240a05f40438053027600fca5e89cc8047176c00980d5010e03840299205007e008c37d8949034a237408b802d02d627341d686e70001008e07080870152168c22c80230d1d035602d8085834a020a036c5db1365016e2ed89b300b60694012405b82e605f422685ad095a176c009806d017e016c09f86fb1296245423286a50ac625244768569023e01fc2ae806901560294347815d0109016e02d80b180ea00f2036c4ad0bb6004c0be806d027e06944d9802501be390c1ec83de810b02c42ed80130fbe0dcc8dc834106ae0c6c1a7405b8ad2176c00980848057014c0159205007e039c02d40858df62534488894b122a252448e84bf0b5a113403691b108ca02fc37386a5007a10ac04240b180ce00ba036c2c9033d01760028ad280a705f404380d48057038407d402582d61f9403e401f908e0102002c01f0b82001487040119f7607844008fb4800b03d402984d7029e01b400280c1002200bc25481a1010601f40b584070db100460a7802f05a20e0423d800700220b6c07a8577021a014c2e9814f00da02c4002802505ee031c02a802b0f8e017207ac01101e901c639080708003000415b41038e42048a073c0e7056d03fe390810e81fb1c8410840fb837e0ada037cb2300dd03be39086008113022415b40eb85be0ada074c66500dd038e44082b681bb1c8407740db8e42))) (q (ReplayFast.packedGroup 5 0x244a488e7123a003c29f904705a1003600080370036000c041800502d2004408080f3001a452403e401b800200140b480270022040400e894911ba006c03e801f02d603cc4778640803f009c0028169003a252400d807d11ba0364320401b8002009c0028169003a2554480894b0cd6004408080a722920cf40b5829114ba00fc00f82d0800702f40014011a7f200dc0108011018201f4013808300361902008c001006e0042010c12b0005001e0128006803f071c003401d8df6001a00dc0eb000d00660598006802b15ec003400fa346001a004d283000d000e01b8003000e006403f801f002a00bc007803d0036008c1f68009256a11ca004c01f003a002200cc01f0152163c035801d0031007e0708003005e45444d94019801e0bec004c00b0156029400492050a52006200ec00b015602942ed89b3034a481401680198062019c347401580160492008c5c300d5003e00193f922a200ba006c0070b5a1134071400981c200242d1812b284a0512004c12b01c20c9c0a24007810e00140d280f8800b0164001c7f50003000c10182d1000a00bc021800100061f4c00880090182007c01f8381000e07f4058808104d6021c087808b20da0502004c7d302c20022001c00102260064002802f0002003c00180150042003402b801d010a3c3c048902a801f000c000802f000a007c0068015003209ac02b800f021220040488f0680430ce426a901c800700040178005006e00ac00180210a2e04940a382d10702052c00380bb0c4900860028001005e00e4001802f005600dc0008043000a0494010850f26a215cc02482d118ea00d41c081290052015c02a8497011900860008021005d000e0018517028e0004017800503ea0b441c080070c4a02ec19040399c3e008604480b103ed000e000802f000a0b441c08007016202249a880db034a021a000c043005e001435280dd013a008400081b9036201ec07e800d0d26000c01c813500960b441c0818b028e40e407493510ae61f7c67785a910122674470832505e6026a01cc00d1c3e017c1688a5d02de0e041a4815f018200ce0d28a4c80071e741684001806e000406e81248003000c06e802f05a200dc1c08001002a18d406b807680030374055803301de000c0218039012a01dc05c800101be00ea01cc0dd015600cc04e8005022a03fc0278e1f062a016c02689b3015e0312019c02f00421e7406e86a5000a0e04019803926a100ce060805f02be0d240b74003814203743528043005e028c315860f0d22024c07380030fa614cc019816103c100ce01f810f02b605c416885b907020d22010c0f7005e00842dc80330086) (q (ReplayFast.packedGroup 2 0x45c04d852900de011c06681510f6e0ea400b88e3107e26ac4d688eb119e230c17880cf0186082c14980bf01561a3a003c00100060cf40a382d110de004c003835f027a00ca003c00105a244141b6817f1365000e3208001004e00140b480370036000c041800d016a0054003801900220404053833d02f2) (ReplayFast.packedGroup 1 0x280030342000c00380010026026c83682d0800f000c0d2800702b1000600180010016069400380131366)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35170 : (runProg 6 (evenMask 217) (s35170,get4 s35170 0) p35170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h32 h70 h78 h84 h92 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35170 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3176,Z7793,(R u1 Z3 1)⟩,⟨(R u92 (R u84 Z1032 84) 92),(R Z4164 u78 78),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1781,(R Z5114 u78 78),Z1781,Z1781⟩,⟨(R u113 Z2510 113),Z6833,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z179 84),(R u124 Z3307 124),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1159,Z4648,Z1159,Z1159⟩,⟨(R u70 Z1988 70),(R Z5247 u91 91),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u84 Z2673 84),Z7233,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z360,Z3619,Z360,Z360⟩,⟨Z1278,(R (R Z4907 u76 76) u78 78),Z1278,Z1278⟩,⟨Z2098,(R Z5701 u91 91),Z2098,Z2098⟩,⟨Z2821,Z7470,Z2821,Z2821⟩⟩,⟨⟨(R Z774 u80 80),Z3827,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u32 Z1532 32),(R Z5007 u76 76),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u45 Z2307 45),Z6442,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2890,Z7639,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3201,Z7837,(R u65 Z25 65)⟩,⟨Z1083,Z4232,Z1083,Z1083⟩,⟨Z1852,(R (R Z5136 u78 78) u91 91),Z1852,Z1852⟩,⟨(R u49 Z2528 49),Z6870,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3415,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1181,(R Z4742 u76 76),Z1181,Z1181⟩,⟨Z2044,(R Z5441 u90 90),Z2044,Z2044⟩,⟨(R u113 Z2726 113),Z7270,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u70 Z395 70),Z3683,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1326,(R Z4926 u76 76),Z1326,Z1326⟩,⟨Z2199,Z5828,Z2199,Z2199⟩,⟨Z2840,Z7492,Z2840,Z2840⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z3878,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R u32 Z1575 32),(R Z5038 u76 76),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u109 Z2325 109),Z6569,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z2970 u60 60),Z7674,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3237,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1113,Z4402,Z1113,Z1113⟩,⟨Z1885,(R Z5164 u78 78),Z1885,Z1885⟩,⟨Z2575,Z7109,Z2575,Z2575⟩⟩,⟨⟨Z308,Z3506,Z308,Z308⟩,⟨Z1197,(R Z4761 u78 78),Z1197,Z1197⟩,⟨Z2061,Z5505,Z2061,Z2061⟩,⟨Z2764,Z7415,Z2764,Z2764⟩⟩,⟨⟨Z484,Z3735,Z484,Z484⟩,⟨Z1490,(R Z4960 u76 76),Z1490,Z1490⟩,⟨(R u43 Z2224 43),Z6182,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2856,Z7572,Z2856,Z2856⟩⟩,⟨⟨(R Z907 u20 20),(R Z4056 u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1618,(R (R Z5061 u78 78) u91 91),Z1618,Z1618⟩,⟨(R u109 Z2357 109),Z6658,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u107 Z3042 107),Z7700,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3272,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u70 Z1137 70),Z4524,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1964,(R Z5183 u78 78),Z1964,Z1964⟩,⟨Z2628,Z7193,Z2628,Z2628⟩⟩,⟨⟨Z335,Z3566,Z335,Z335⟩,⟨(R u84 Z1233 84),Z4874,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2082,Z5579,Z2082,Z2082⟩,⟨Z2784,Z7435,Z2784,Z2784⟩⟩,⟨⟨(R u45 Z638 45),Z3793,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1514,(R (R Z4984 u76 76) u90 90),Z1514,Z1514⟩,⟨Z2242,Z6346,Z2242,Z2242⟩,⟨Z2874,Z7612,Z2874,Z2874⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4116 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u32 (R Z1647 u28 28) 32),(R Z5095 u78 78),(R u32 (R Z1647 u28 28) 32),(R u32 (R Z1647 u28 28) 32)⟩,⟨Z2475,Z6788,Z2475,Z2475⟩,⟨(R u45 Z3121 45),Z7776,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3182,Z7797,(R u1 Z8 1)⟩,⟨(R u84 Z1038 84),(R Z4172 u78 78),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u43 Z1801 43),(R (R Z5119 u78 78) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2514 113),Z6851,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3322,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1164,Z4704,Z1164,Z1164⟩,⟨Z2006,Z5262,Z2006,Z2006⟩,⟨(R u49 Z2686 49),Z7239,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3635,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R (R Z1302 u90 90) u91 91),(R (R Z4912 u76 76) u78 78),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨Z2102,Z5789,Z2102,Z2102⟩,⟨Z2828,Z7476,Z2828,Z2828⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z3835,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨Z1537,(R Z5022 u76 76),Z1537,Z1537⟩,⟨(R u45 Z2312 45),Z6458,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u49 Z2902 49),Z7654,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3205,Z7843,(R u65 Z29 65)⟩,⟨Z1093,(R Z4318 u90 90),Z1093,Z1093⟩,⟨Z1859,(R Z5141 u78 78),Z1859,Z1859⟩,⟨(R u49 Z2532 49),Z6874,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u70 Z283 70),Z3458,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1185,(R Z4746 u76 76),Z1185,Z1185⟩,⟨Z2049,Z5459,Z2049,Z2049⟩,⟨Z2748,Z7282,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z434 65),Z3707,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R Z4931 u76 76),Z1371,Z1371⟩,⟨Z2203,Z5864,Z2203,Z2203⟩,⟨Z2844,Z7531,Z2844,Z2844⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3882,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1579 32),(R Z5043 u76 76),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2329,Z6580,Z2329,Z2329⟩,⟨Z2978,Z7678,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3252,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1125,Z4416,Z1125,Z1125⟩,⟨Z1889,(R Z5168 u78 78),Z1889,Z1889⟩,⟨(R u49 Z2590 49),Z7127,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z321,Z3522,Z321,Z321⟩,⟨(R u32 Z1203 32),(R Z4766 u78 78),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2065,(R Z5517 u90 90),Z2065,Z2065⟩,⟨Z2771,Z7421,Z2771,Z2771⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3758,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1496,(R Z4965 u76 76),Z1496,Z1496⟩,⟨(R u107 Z2228 107),Z6218,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2860,Z7576,Z2860,Z2860⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4070 u76 76) u90 90),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1623 u91 91) u96 96),(R Z5066 u78 78),(R (R Z1623 u91 91) u96 96),(R (R Z1623 u91 91) u96 96)⟩,⟨(R u109 Z2363 109),Z6697,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7721,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u32 Z3279 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u70 Z1141 70),Z4548,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1970,(R Z5189 u78 78),Z1970,Z1970⟩,⟨(R (R Z2653 u20 20) u60 60),Z7200,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z343,Z3574,Z343,Z343⟩,⟨(R u84 Z1240 84),Z4881,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2086,Z5586,Z2086,Z2086⟩,⟨Z2795,Z7443,Z2795,Z2795⟩⟩,⟨⟨(R u109 Z663 109),Z3800,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1518,(R (R Z4990 u76 76) u90 90),Z1518,Z1518⟩,⟨(R u43 Z2247 43),Z6368,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2878,Z7619,Z2878,Z2878⟩⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),(R Z4134 u78 78),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5100 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2485 u80 80),Z6806,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R u109 Z3141 109),Z7780,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3189,Z7812,(R u1 Z14 1)⟩,⟨Z1064,(R Z4176 u78 78),Z1064,Z1064⟩,⟨(R u107 Z1819 107),(R (R Z5125 u78 78) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2518 113),Z6855,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3351,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1168,Z4732,Z1168,Z1168⟩,⟨Z2021,Z5294,Z2021,Z2021⟩,⟨(R u113 Z2708 113),Z7247,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u70 Z380 70),Z3654,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1312,(R (R Z4916 u76 76) u78 78),Z1312,Z1312⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5798,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2832,Z7480,Z2832,Z2832⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z3861,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R Z5028 u76 76),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨(R u109 Z2316 109),Z6478,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u113 Z2928 113),Z7658,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3209,Z7848,(R u65 Z34 65)⟩,⟨Z1097,Z4328,Z1097,Z1097⟩,⟨Z1867,(R Z5146 u78 78),Z1867,Z1867⟩,⟨(R u113 Z2552 113),Z7073,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u70 Z292 70),Z3493,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1189,(R Z4751 u78 78),Z1189,Z1189⟩,⟨Z2053,Z5476,Z2053,Z2053⟩,⟨Z2754,Z7289,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z449 65),Z3713,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1383 u28 28),(R Z4936 u76 76),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2212 43),Z5903,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2848,Z7535,Z2848,Z2848⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3886,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1584,(R Z5049 u76 76),Z1584,Z1584⟩,⟨(R u45 Z2333 45),Z6588,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2989,Z7682,Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z88,Z3260,Z88,Z88⟩,⟨(R u70 Z1129 70),(R Z4438 u90 90),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u109 Z1918 109),(R Z5173 u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2604 113),Z7141,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z326,Z3545,Z326,Z326⟩,⟨Z1211,Z4821,Z1211,Z1211⟩,⟨Z2069,Z5552,Z2069,Z2069⟩,⟨Z2775,Z7426,Z2775,Z2775⟩⟩,⟨⟨(R u43 Z522 43),Z3762,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1500,(R Z4971 u76 76),Z1500,Z1500⟩,⟨(R u107 Z2233 107),Z6302,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2865,Z7597,Z2865,Z2865⟩⟩,⟨⟨(R Z958 u20 20),(R Z4080 u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u32 Z1629 32),(R Z5071 u78 78),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6755,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7732,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3292,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1150,Z4598,Z1150,Z1150⟩,⟨(R u70 Z1979 70),Z5218,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u124 Z2662 124),Z7215,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z348,Z3593,Z348,Z348⟩,⟨Z1254,Z4894,Z1254,Z1254⟩,⟨Z2090,(R Z5606 u90 90),Z2090,Z2090⟩,⟨Z2808,Z7456,Z2808,Z2808⟩⟩,⟨⟨(R Z696 u6 6),Z3816,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u32 Z1522 32),(R (R Z4997 u76 76) u91 91),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u107 Z2270 107),Z6414,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2882,Z7627,Z2882,Z2882⟩⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R (R Z4144 u78 78) u91 91),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1755,(R Z5104 u78 78),Z1755,Z1755⟩,⟨(R u49 Z2492 49),Z6813,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 Z3150 109),Z7784,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3197,Z7833,(R u65 Z21 65)⟩,⟨Z1070,(R Z4188 u78 78),Z1070,Z1070⟩,⟨Z1837,(R (R Z5131 u78 78) u91 91),Z1837,Z1837⟩,⟨(R u49 Z2523 49),Z6862,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3359,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1177,(R Z4737 u76 76),Z1177,Z1177⟩,⟨Z2032,(R Z5432 u90 90),Z2032,Z2032⟩,⟨(R u113 Z2718 113),Z7261,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z386,Z3675,Z386,Z386⟩,⟨Z1316,(R Z4922 u76 76),Z1316,Z1316⟩,⟨Z2175,Z5812,Z2175,Z2175⟩,⟨Z2836,Z7484,Z2836,Z2836⟩⟩,⟨⟨(R u16 Z790 16),Z3874,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),(R Z5034 u76 76),(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R u109 Z2321 109),Z6492,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2946,Z7667,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3232,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1104,Z4364,Z1104,Z1104⟩,⟨Z1876,(R Z5159 u78 78),Z1876,Z1876⟩,⟨(R u113 Z2556 113),Z7086,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),Z3500,(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,⟨Z1193,(R (R Z4756 u78 78) u91 91),Z1193,Z1193⟩,⟨Z2057,Z5499,Z2057,Z2057⟩,⟨Z2759,Z7410,Z2759,Z2759⟩⟩,⟨⟨Z472,Z3719,Z472,Z472⟩,⟨Z1468,(R Z4955 u76 76),Z1468,Z1468⟩,⟨(R u43 Z2217 43),Z6008,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2852,Z7566,Z2852,Z2852⟩⟩,⟨⟨Z883,Z3984,Z883,Z883⟩,⟨Z1591,(R Z5056 u76 76),Z1591,Z1591⟩,⟨(R u45 Z2337 45),Z6598,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7686,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3264,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u70 Z1133 70),(R Z4484 u91 91),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u109 Z1931 109),(R Z5178 u78 78),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2614 113),Z7162,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z331,Z3555,Z331,Z331⟩,⟨(R Z1224 u20 20),Z4868,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2078,Z5568,Z2078,Z2078⟩,⟨Z2780,Z7430,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z576 16),Z3767,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1507,(R Z4977 u76 76),Z1507,Z1507⟩,⟨(R u107 Z2238 107),Z6316,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2870,Z7601,Z2870,Z2870⟩⟩,⟨⟨(R u84 Z968 84),(R Z4100 u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u32 (R u16 Z1639 16) 32),(R (R Z5090 u78 78) u91 91),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6781,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u124 Z3099 124),Z7772,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3298,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1154,Z4628,Z1154,Z1154⟩,⟨(R u70 Z1984 70),Z5224,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u124 Z2668 124),Z7227,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z352,Z3614,Z352,Z352⟩,⟨Z1266,Z4900,Z1266,Z1266⟩,⟨Z2094,(R Z5641 u90 90),Z2094,Z2094⟩,⟨Z2817,Z7460,Z2817,Z2817⟩⟩,⟨⟨Z764,Z3821,Z764,Z764⟩,⟨Z1528,(R Z5003 u76 76),Z1528,Z1528⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6426,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z2886,Z7634,Z2886,Z2886⟩⟩,⟨⟨(R u84 Z1028 84),(R Z4156 u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1774,(R Z5109 u78 78),Z1774,Z1774⟩,⟨(R u113 Z2506 113),Z6823,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3169,Z7788,Z3169,Z3169⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3179,Z7794,(R u1 Z4 1)⟩,⟨(R u92 (R u84 Z1033 84) 92),(R Z4166 u78 78),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1782,(R (R (R Z5115 u78 78) u90 90) u91 91),Z1782,Z1782⟩,⟨(R u113 Z2511 113),Z6848,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z180,(R Z3314 u96 96),Z180,Z180⟩,⟨Z1160,Z4676,Z1160,Z1160⟩,⟨(R u70 Z1989 70),(R Z5253 u91 91),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7234,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u16 Z361 16),Z3620,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1279,(R (R (R Z4908 u76 76) u78 78) u90 90),Z1279,Z1279⟩,⟨Z2099,(R Z5707 u91 91),Z2099,Z2099⟩,⟨Z2822,Z7473,Z2822,Z2822⟩⟩,⟨⟨(R Z775 u80 80),Z3829,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u32 Z1533 32),(R Z5008 u76 76),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u45 Z2309 45),Z6446,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2891,Z7642,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3202,Z7838,(R u65 Z26 65)⟩,⟨Z1089,Z4240,Z1089,Z1089⟩,⟨Z1853,(R (R Z5137 u78 78) u91 91),Z1853,Z1853⟩,⟨(R u49 Z2529 49),Z6871,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3417,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1182,(R Z4743 u76 76),Z1182,Z1182⟩,⟨Z2046,(R Z5442 u90 90),Z2046,Z2046⟩,⟨Z2731,Z7277,Z2731,Z2731⟩⟩,⟨⟨(R Z404 u80 80),Z3684,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1327,(R Z4928 u76 76),Z1327,Z1327⟩,⟨Z2200,Z5830,Z2200,Z2200⟩,⟨Z2841,Z7500,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z795 16),Z3879,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u32 Z1576 32),(R Z5040 u76 76),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u109 Z2326 109),Z6574,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2971,Z7675,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3239,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1122,Z4404,Z1122,Z1122⟩,⟨Z1886,(R Z5165 u78 78),Z1886,Z1886⟩,⟨(R u49 Z2576 49),Z7112,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z309,Z3517,Z309,Z309⟩,⟨Z1198,(R Z4762 u78 78),Z1198,Z1198⟩,⟨Z2062,Z5508,Z2062,Z2062⟩,⟨Z2768,Z7417,Z2768,Z2768⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z3739,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1493,(R Z4961 u76 76),Z1493,Z1493⟩,⟨(R u43 Z2225 43),Z6186,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2857,Z7573,Z2857,Z2857⟩⟩,⟨⟨Z908,(R Z4062 u76 76),Z908,Z908⟩,⟨(R (R Z1619 u91 91) u96 96),(R Z5062 u78 78),(R (R Z1619 u91 91) u96 96),(R (R Z1619 u91 91) u96 96)⟩,⟨(R u109 Z2358 109),Z6688,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7702,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u32 Z3273 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u70 Z1138 70),Z4532,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R Z1965 u6 6),(R Z5185 u78 78),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7196,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z336,Z3569,Z336,Z336⟩,⟨(R u84 Z1234 84),Z4876,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2083,Z5580,Z2083,Z2083⟩,⟨Z2785,Z7438,Z2785,Z2785⟩⟩,⟨⟨(R u109 Z657 109),Z3794,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1515,(R (R Z4986 u76 76) u90 90),Z1515,Z1515⟩,⟨(R u43 Z2243 43),Z6348,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2875,Z7613,Z2875,Z2875⟩⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R Z4118 u76 76),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5096 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2482,Z6789,Z2482,Z2482⟩,⟨(R u109 Z3134 109),Z7777,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3184,Z7798,(R u1 Z9 1)⟩,⟨Z1042,(R Z4173 u78 78),Z1042,Z1042⟩,⟨(R u43 Z1802 43),(R (R Z5120 u78 78) u90 90),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2515 113),Z6852,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3325,Z194,Z194⟩,⟨Z1165,Z4708,Z1165,Z1165⟩,⟨Z2017,Z5263,Z2017,Z2017⟩,⟨(R u49 Z2688 49),Z7242,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3639,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z4913 u76 76) u78 78),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5791,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2829,Z7477,Z2829,Z2829⟩⟩,⟨⟨(R u16 Z781 16),Z3845,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1538,(R Z5024 u76 76),Z1538,Z1538⟩,⟨(R u109 Z2313 109),Z6460,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2916,Z7655,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3206,Z7844,(R u65 Z30 65)⟩,⟨Z1094,(R Z4320 u90 90),Z1094,Z1094⟩,⟨Z1862,(R Z5142 u78 78),Z1862,Z1862⟩,⟨(R u113 Z2549 113),Z7044,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u70 Z285 70),Z3488,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1186,(R Z4747 u76 76),Z1186,Z1186⟩,⟨Z2050,Z5460,Z2050,Z2050⟩,⟨Z2749,Z7285,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z437 65),Z3708,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1377,(R Z4932 u76 76),Z1377,Z1377⟩,⟨Z2204,Z5865,Z2204,Z2204⟩,⟨Z2845,Z7532,Z2845,Z2845⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3883,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1580 32),(R Z5045 u76 76),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u45 Z2330 45),Z6582,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z2983 124),Z7679,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3255,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1126,Z4418,Z1126,Z1126⟩,⟨Z1890,(R Z5170 u78 78),Z1890,Z1890⟩,⟨(R u49 Z2591 49),Z7138,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z322,Z3524,Z322,Z322⟩,⟨Z1205,(R Z4767 u78 78),Z1205,Z1205⟩,⟨Z2066,(R Z5519 u90 90),Z2066,Z2066⟩,⟨Z2772,Z7422,Z2772,Z2772⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z3759,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1497,(R (R Z4966 u76 76) u90 90),Z1497,Z1497⟩,⟨(R u107 Z2229 107),Z6232,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2861,Z7577,Z2861,Z2861⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4074 u76 76) u91 91),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1624 u91 91),(R Z5067 u78 78),(R Z1624 u91 91),(R Z1624 u91 91)⟩,⟨(R Z2381 u78 78),Z6708,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u124 Z3089 124),Z7722,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨Z139,(R u32 Z3280 32),Z139,Z139⟩,⟨Z1143,Z4552,Z1143,Z1143⟩,⟨(R u70 Z1973 70),(R Z5192 u78 78),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7201,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z345,Z3575,Z345,Z345⟩,⟨Z1243,Z4884,Z1243,Z1243⟩,⟨Z2087,(R Z5599 u90 90),Z2087,Z2087⟩,⟨Z2796,Z7453,Z2796,Z2796⟩⟩,⟨⟨(R u109 Z664 109),Z3810,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1519,(R (R Z4991 u76 76) u91 91),Z1519,Z1519⟩,⟨(R u43 Z2249 43),Z6402,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2879,Z7620,Z2879,Z2879⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4136 u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1731,(R Z5101 u78 78),Z1731,Z1731⟩,⟨(R Z2486 u80 80),Z6809,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R u109 Z3143 109),Z7781,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3191,Z7819,(R u1 Z18 1)⟩,⟨Z1065,(R Z4182 u78 78),Z1065,Z1065⟩,⟨(R u107 Z1827 107),(R (R Z5126 u78 78) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2519 113),Z6856,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3352,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1172,(R (R Z4733 u76 76) u78 78),Z1172,Z1172⟩,⟨Z2022,Z5305,Z2022,Z2022⟩,⟨(R u113 Z2712 113),Z7257,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u70 Z382 70),Z3671,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1313,(R (R Z4917 u76 76) u78 78),Z1313,Z1313⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5807,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2833,Z7481,Z2833,Z2833⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z3866,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R (R Z1567 u90 90) u96 96),(R Z5030 u76 76),(R (R Z1567 u90 90) u96 96),(R (R Z1567 u90 90) u96 96)⟩,⟨(R u109 Z2317 109),Z6480,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u113 Z2934 113),Z7659,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z35,Z3210,Z7850,Z35⟩,⟨Z1099,Z4350,Z1099,Z1099⟩,⟨Z1870,(R Z5147 u78 78),Z1870,Z1870⟩,⟨(R u113 Z2553 113),Z7077,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),Z3495,(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,⟨Z1190,(R Z4753 u78 78),Z1190,Z1190⟩,⟨Z2054,Z5483,Z2054,Z2054⟩,⟨Z2755,Z7291,Z2755,Z2755⟩⟩,⟨⟨Z455,Z3715,Z455,Z455⟩,⟨(R Z1385 u28 28),(R Z4952 u76 76),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2213 43),Z5978,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2849,Z7536,Z2849,Z2849⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z3976 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1585,(R Z5050 u76 76),Z1585,Z1585⟩,⟨(R u45 Z2334 45),Z6590,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z2997 u90 90),Z7683,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3261,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1130,(R Z4450 u90 90),Z1130,Z1130⟩,⟨(R u109 Z1924 109),(R Z5174 u78 78),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2605 113),Z7142,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z328,Z3546,Z328,Z328⟩,⟨(R u32 Z1216 32),Z4822,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2072,Z5554,Z2072,Z2072⟩,⟨Z2776,Z7427,Z2776,Z2776⟩⟩,⟨⟨(R u107 Z551 107),Z3763,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1503,(R Z4972 u76 76),Z1503,Z1503⟩,⟨(R u107 Z2234 107),Z6304,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2867,Z7598,Z2867,Z2867⟩⟩,⟨⟨(R Z959 u20 20),(R Z4088 u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u32 (R u16 Z1633 16) 32),(R Z5072 u78 78),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6758,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7769,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3293,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1151,Z4614,Z1151,Z1151⟩,⟨Z1980,Z5220,Z1980,Z1980⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7218,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z349,Z3596,Z349,Z349⟩,⟨Z1255,Z4896,Z1255,Z1255⟩,⟨Z2091,(R Z5620 u90 90),Z2091,Z2091⟩,⟨Z2809,Z7457,Z2809,Z2809⟩⟩,⟨⟨Z724,Z3817,Z724,Z724⟩,⟨(R u32 Z1523 32),(R (R Z4998 u76 76) u91 91),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6416,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2883,Z7628,Z2883,Z2883⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4146 u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1756,(R Z5106 u78 78),Z1756,Z1756⟩,⟨(R u49 Z2495 49),Z6814,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 Z3151 109),Z7785,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3198,Z7834,(R u65 Z22 65)⟩,⟨Z1072,Z4200,Z1072,Z1072⟩,⟨Z1841,(R (R Z5132 u78 78) u91 91),Z1841,Z1841⟩,⟨(R u49 Z2524 49),Z6863,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3382,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1178,(R (R Z4738 u76 76) u90 90),Z1178,Z1178⟩,⟨Z2038,(R Z5437 u90 90),Z2038,Z2038⟩,⟨(R u113 Z2719 113),Z7262,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z389,Z3677,Z389,Z389⟩,⟨Z1317,(R Z4923 u76 76),Z1317,Z1317⟩,⟨Z2176,Z5816,Z2176,Z2176⟩,⟨Z2837,Z7485,Z2837,Z2837⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z3875,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨Z1572,(R Z5035 u76 76),Z1572,Z1572⟩,⟨(R u109 Z2322 109),Z6498,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2956,Z7668,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3234,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1106,(R Z4376 u91 91),Z1106,Z1106⟩,⟨Z1877,(R Z5160 u78 78),Z1877,Z1877⟩,⟨(R u113 Z2557 113),Z7095,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),Z3501,(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,⟨Z1194,(R Z4757 u78 78),Z1194,Z1194⟩,⟨Z2058,Z5501,Z2058,Z2058⟩,⟨Z2760,Z7411,Z2760,Z2760⟩⟩,⟨⟨Z474,Z3721,Z474,Z474⟩,⟨Z1471,(R Z4957 u76 76),Z1471,Z1471⟩,⟨(R u43 Z2218 43),Z6118,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2853,Z7567,Z2853,Z2853⟩⟩,⟨⟨(R Z904 u20 20),Z3996,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1612,(R Z5058 u78 78),Z1612,Z1612⟩,⟨(R u45 Z2338 45),Z6599,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7687,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3266,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1134,(R Z4490 u91 91),Z1134,Z1134⟩,⟨Z1939,(R Z5179 u78 78),Z1939,Z1939⟩,⟨(R u113 Z2616 113),Z7189,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z332,Z3557,Z332,Z332⟩,⟨(R u84 Z1228 84),Z4869,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2079,Z5570,Z2079,Z2079⟩,⟨Z2781,Z7431,Z2781,Z2781⟩⟩,⟨⟨(R Z589 u28 28),Z3769,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1509,(R Z4978 u76 76),Z1509,Z1509⟩,⟨(R u107 Z2239 107),Z6334,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2871,Z7602,Z2871,Z2871⟩⟩,⟨⟨(R u84 Z969 84),(R Z4102 u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u32 Z1640 32),(R Z5091 u78 78),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2435,Z6784,Z2435,Z2435⟩,⟨Z3105,Z7773,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(R u124 Z3301 124),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1155,Z4636,Z1155,Z1155⟩,⟨(R u70 Z1985 70),(R (R Z5235 u90 90) u91 91),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7229,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z353,Z3615,Z353,Z353⟩,⟨Z1267,Z4903,Z1267,Z1267⟩,⟨Z2095,(R Z5645 u90 90),Z2095,Z2095⟩,⟨Z2818,Z7464,Z2818,Z2818⟩⟩,⟨⟨Z767,Z3823,Z767,Z767⟩,⟨Z1529,(R Z5004 u76 76),Z1529,Z1529⟩,⟨(R u45 Z2300 45),Z6430,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2887,Z7636,Z2887,Z2887⟩⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),(R Z4158 u78 78),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1778,(R Z5110 u78 78),Z1778,Z1778⟩,⟨(R u113 Z2507 113),Z6824,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3171,Z7789,Z3171,Z3171⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3180,Z7795,(R u1 Z5 1)⟩,⟨(R u84 Z1034 84),(R Z4168 u78 78),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1784,(R (R Z5116 u78 78) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2512 113),Z6849,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3318,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1161,Z4694,Z1161,Z1161⟩,⟨Z1990,(R Z5254 u91 91),Z1990,Z1990⟩,⟨Z2681,Z7236,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z362 16),Z3632,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1299,(R (R (R Z4909 u76 76) u78 78) u91 91),Z1299,Z1299⟩,⟨Z2100,Z5738,Z2100,Z2100⟩,⟨Z2823,Z7474,Z2823,Z2823⟩⟩,⟨⟨Z776,Z3830,Z776,Z776⟩,⟨(R u32 Z1534 32),(R Z5010 u76 76),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u45 Z2310 45),Z6450,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2892,Z7652,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3203,Z7841,(R u65 Z27 65)⟩,⟨Z1090,Z4248,Z1090,Z1090⟩,⟨Z1856,(R Z5139 u78 78),Z1856,Z1856⟩,⟨(R u49 Z2530 49),Z6872,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u70 Z276 70),Z3418,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1183,(R Z4744 u76 76),Z1183,Z1183⟩,⟨Z2047,(R Z5449 u91 91),Z2047,Z2047⟩,⟨Z2734,Z7280,Z2734,Z2734⟩⟩,⟨⟨Z406,Z3686,Z406,Z406⟩,⟨(R Z1328 u28 28),(R Z4929 u76 76),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2201,Z5843,Z2201,Z2201⟩,⟨Z2842,Z7503,Z2842,Z2842⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z3880,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u32 Z1577 32),(R Z5041 u76 76),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u109 Z2327 109),Z6577,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z2973 124),Z7676,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3241,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1123,Z4406,Z1123,Z1123⟩,⟨Z1887,(R Z5166 u78 78),Z1887,Z1887⟩,⟨(R u49 Z2579 49),Z7114,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z310,Z3519,Z310,Z310⟩,⟨Z1199,(R Z4763 u78 78),Z1199,Z1199⟩,⟨Z2063,(R Z5510 u90 90),Z2063,Z2063⟩,⟨Z2769,Z7418,Z2769,Z2769⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3741,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1494,(R Z4962 u76 76),Z1494,Z1494⟩,⟨(R u107 Z2226 107),Z6190,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2858,Z7574,Z2858,Z2858⟩⟩,⟨⟨(R u84 Z921 84),(R Z4064 u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1620 u91 91) u96 96),(R Z5064 u78 78),(R (R Z1620 u91 91) u96 96),(R (R Z1620 u91 91) u96 96)⟩,⟨(R u109 Z2360 109),Z6694,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3083 124),Z7703,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u32 Z3274 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1139,Z4536,Z1139,Z1139⟩,⟨(R Z1967 u6 6),(R Z5186 u78 78),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2651 u20 20),Z7197,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z340,Z3570,Z340,Z340⟩,⟨Z1237,Z4878,Z1237,Z1237⟩,⟨Z2084,Z5582,Z2084,Z2084⟩,⟨Z2786,Z7440,Z2786,Z2786⟩⟩,⟨⟨(R u109 Z659 109),Z3795,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1516,(R (R Z4987 u76 76) u90 90),Z1516,Z1516⟩,⟨(R u43 Z2244 43),Z6350,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2876,Z7614,Z2876,Z2876⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4122 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5097 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2483 u80 80),Z6797,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R u109 Z3137 109),Z7778,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3186,Z7803,(R u1 Z11 1)⟩,⟨Z1044,(R Z4174 u78 78),Z1044,Z1044⟩,⟨(R u107 Z1815 107),(R (R Z5122 u78 78) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2516 113),Z6853,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3328,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1166,Z4718,Z1166,Z1166⟩,⟨Z2018,Z5264,Z2018,Z2018⟩,⟨(R u49 Z2694 49),Z7244,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z372,Z3641,Z372,Z372⟩,⟨(R Z1305 u90 90),(R (R Z4914 u76 76) u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5792,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2830,Z7478,Z2830,Z2830⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z3847,(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1544,(R Z5025 u76 76),Z1544,Z1544⟩,⟨(R u109 Z2314 109),Z6466,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u113 Z2921 113),Z7656,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3207,Z7845,(R u65 Z31 65)⟩,⟨Z1095,(R Z4322 u91 91),Z1095,Z1095⟩,⟨Z1864,(R Z5143 u78 78),Z1864,Z1864⟩,⟨(R u113 Z2550 113),Z7052,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u70 Z286 70),Z3489,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1187,(R Z4749 u76 76),Z1187,Z1187⟩,⟨Z2051,Z5462,Z2051,Z2051⟩,⟨Z2750,Z7286,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z440 65),Z3710,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1381 u28 28),(R Z4933 u76 76),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2205,Z5868,Z2205,Z2205⟩,⟨Z2846,Z7533,Z2846,Z2846⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3884,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u32 Z1581 32),(R Z5046 u76 76),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u45 Z2331 45),Z6584,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z2984 124),Z7680,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3258,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u70 Z1127 70),Z4420,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u45 Z1892 45),(R Z5171 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),Z7139,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z323,Z3525,Z323,Z323⟩,⟨(R u32 Z1209 32),Z4779,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2067,(R Z5521 u91 91),Z2067,Z2067⟩,⟨Z2773,Z7423,Z2773,Z2773⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z3760,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1498,(R (R Z4967 u76 76) u91 91),Z1498,Z1498⟩,⟨(R u107 Z2230 107),Z6298,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2862,Z7579,Z2862,Z2862⟩⟩,⟨⟨Z936,(R (R Z4076 u76 76) u91 91),Z936,Z936⟩,⟨(R u32 Z1627 32),(R Z5068 u78 78),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6739,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7728,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩,⟨⟨⟨Z141,(R u32 Z3284 32),Z141,Z141⟩,⟨Z1148,Z4592,Z1148,Z1148⟩,⟨Z1975,(R Z5209 u90 90),Z1975,Z1975⟩,⟨(R u124 Z2659 124),Z7206,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z346,Z3589,Z346,Z346⟩,⟨(R u84 Z1246 84),Z4885,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2088,(R Z5603 u90 90),Z2088,Z2088⟩,⟨Z2797,Z7454,Z2797,Z2797⟩⟩,⟨⟨(R Z665 u78 78),Z3811,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u32 Z1520 32),(R (R Z4994 u76 76) u91 91),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u43 Z2251 43),Z6404,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2880,Z7622,Z2880,Z2880⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z4138 u78 78) u90 90),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1742,(R (R Z5102 u78 78) u90 90),Z1742,Z1742⟩,⟨(R u49 Z2490 49),Z6811,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3145 109),Z7782,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3193,Z7823,(R u65 Z19 65)⟩,⟨Z1067,(R Z4184 u78 78),Z1067,Z1067⟩,⟨(R u107 Z1828 107),(R (R Z5127 u78 78) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2521 113),Z6857,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3353,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1175,(R Z4734 u76 76),Z1175,Z1175⟩,⟨Z2026,(R Z5418 u90 90),Z2026,Z2026⟩,⟨(R u113 Z2713 113),Z7259,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u70 Z383 70),Z3672,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1314,(R (R Z4919 u76 76) u78 78),Z1314,Z1314⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5809,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2834,Z7482,Z2834,Z2834⟩⟩,⟨⟨(R u16 Z788 16),Z3868,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u96 96),(R Z5031 u76 76),(R (R (R Z1568 u78 78) u90 90) u96 96),(R (R (R Z1568 u78 78) u90 90) u96 96)⟩,⟨(R u109 Z2319 109),Z6486,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u113 Z2937 113),Z7663,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3211,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1100,Z4352,Z1100,Z1100⟩,⟨Z1874,(R Z5157 u78 78),Z1874,Z1874⟩,⟨(R u113 Z2554 113),Z7078,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z3496,(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨Z1191,(R Z4754 u78 78),Z1191,Z1191⟩,⟨Z2055,Z5489,Z2055,Z2055⟩,⟨Z2756,Z7292,Z2756,Z2756⟩⟩,⟨⟨Z459,Z3716,Z459,Z459⟩,⟨Z1466,(R (R Z4953 u76 76) u90 90),Z1466,Z1466⟩,⟨(R u43 Z2214 43),Z5993,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2850,Z7538,Z2850,Z2850⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z3978 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1588,(R Z5052 u76 76),Z1588,Z1588⟩,⟨(R u45 Z2335 45),Z6592,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u43 Z3015 43),Z7684,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3262,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u70 Z1131 70),(R Z4478 u91 91),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u109 Z1925 109),(R Z5176 u78 78),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2612 113),Z7144,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z329,Z3547,Z329,Z329⟩,⟨Z1217,Z4824,Z1217,Z1217⟩,⟨Z2076,Z5555,Z2076,Z2076⟩,⟨Z2777,Z7428,Z2777,Z2777⟩⟩,⟨⟨(R u107 Z556 107),Z3764,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1504,(R Z4974 u76 76),Z1504,Z1504⟩,⟨(R u107 Z2235 107),Z6306,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2868,Z7599,Z2868,Z2868⟩⟩,⟨⟨(R Z960 u20 20),(R Z4092 u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u32 Z1634 32),(R Z5088 u78 78),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6763,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7770,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R u124 Z3295 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1152,Z4624,Z1152,Z1152⟩,⟨Z1981,(R Z5222 u90 90),Z1981,Z1981⟩,⟨(R u124 Z2665 124),Z7223,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z350,Z3601,Z350,Z350⟩,⟨Z1258,Z4897,Z1258,Z1258⟩,⟨Z2092,(R Z5621 u90 90),Z2092,Z2092⟩,⟨Z2810,Z7458,Z2810,Z2810⟩⟩,⟨⟨(R u16 Z732 16),Z3818,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1525,(R (R Z5000 u76 76) u91 91),Z1525,Z1525⟩,⟨(R u107 Z2273 107),Z6418,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2884,Z7629,Z2884,Z2884⟩⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),(R Z4148 u78 78),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1768,(R Z5107 u78 78),Z1768,Z1768⟩,⟨(R u49 Z2499 49),Z6820,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3158,Z7786,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3199,Z7835,(R u65 Z23 65)⟩,⟨Z1076,Z4212,Z1076,Z1076⟩,⟨Z1849,(R (R Z5133 u78 78) u91 91),Z1849,Z1849⟩,⟨(R u49 Z2525 49),Z6865,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3385,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1179,(R (R Z4739 u76 76) u91 91),Z1179,Z1179⟩,⟨Z2041,(R Z5438 u90 90),Z2041,Z2041⟩,⟨(R u113 Z2720 113),Z7263,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u70 Z391 70),Z3680,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1324,(R (R Z4924 u76 76) u90 90),Z1324,Z1324⟩,⟨Z2177,Z5818,Z2177,Z2177⟩,⟨Z2838,Z7487,Z2838,Z2838⟩⟩,⟨⟨(R u16 Z792 16),Z3876,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u32 Z1573 32),(R Z5036 u76 76),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u109 Z2323 109),Z6518,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2965,Z7669,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3235,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,Z4388,Z1108,Z1108⟩,⟨Z1882,(R Z5161 u78 78),Z1882,Z1882⟩,⟨(R u113 Z2558 113),Z7098,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),Z3503,(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,⟨Z1195,(R Z4759 u78 78),Z1195,Z1195⟩,⟨Z2059,Z5502,Z2059,Z2059⟩,⟨Z2762,Z7412,Z2762,Z2762⟩⟩,⟨⟨Z475,Z3722,Z475,Z475⟩,⟨Z1477,(R Z4958 u76 76),Z1477,Z1477⟩,⟨(R u43 Z2222 43),Z6146,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2854,Z7569,Z2854,Z2854⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4050 u76 76) u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1613,(R Z5059 u78 78),Z1613,Z1613⟩,⟨(R u45 Z2339 45),Z6600,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7697,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3267,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u70 Z1135 70),(R Z4512 u91 91),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1943,(R Z5181 u78 78),Z1943,Z1943⟩,⟨(R u113 Z2617 113),Z7190,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z333,Z3559,Z333,Z333⟩,⟨Z1230,Z4871,Z1230,Z1230⟩,⟨Z2080,Z5572,Z2080,Z2080⟩,⟨Z2782,Z7432,Z2782,Z2782⟩⟩,⟨⟨Z618,Z3773,Z618,Z618⟩,⟨Z1510,(R (R Z4980 u76 76) u90 90),Z1510,Z1510⟩,⟨(R u107 Z2240 107),Z6336,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2872,Z7604,Z2872,Z2872⟩⟩,⟨⟨Z981,(R Z4104 u76 76),Z981,Z981⟩,⟨(R u32 (R u16 Z1641 16) 32),(R Z5093 u78 78),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u16 Z2455 16),Z6786,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u45 Z3108 45),Z7774,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z174,(R u124 Z3302 124),Z174,Z174⟩,⟨Z1156,Z4642,Z1156,Z1156⟩,⟨Z1986,(R Z5242 u90 90),Z1986,Z1986⟩,⟨(R u124 Z2671 124),Z7231,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u16 Z358 16),Z3617,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1275,(R (R Z4904 u76 76) u78 78),Z1275,Z1275⟩,⟨Z2096,(R Z5662 u91 91),Z2096,Z2096⟩,⟨Z2819,Z7468,Z2819,Z2819⟩⟩,⟨⟨(R Z772 u80 80),Z3825,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u32 Z1530 32),(R Z5005 u76 76),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u45 Z2301 45),Z6434,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2888,Z7637,Z2888,Z2888⟩⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),(R Z4160 u78 78),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1779,(R Z5111 u78 78),Z1779,Z1779⟩,⟨(R u113 Z2508 113),Z6825,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3173,Z7790,Z3173,Z3173⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3181,Z7796,(R u1 Z7 1)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R Z4170 u78 78),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨(R u43 Z1789 43),(R (R Z5118 u78 78) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2513 113),Z6850,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3320,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1163,Z4696,Z1163,Z1163⟩,⟨Z1996,(R Z5257 u91 91),Z1996,Z1996⟩,⟨(R u49 Z2682 49),Z7237,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z363,Z3633,Z363,Z363⟩,⟨(R (R Z1301 u90 90) u91 91),(R (R Z4910 u76 76) u78 78),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨Z2101,Z5745,Z2101,Z2101⟩,⟨Z2827,Z7475,Z2827,Z2827⟩⟩,⟨⟨(R u16 Z778 16),Z3831,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u32 Z1535 32),(R Z5011 u76 76),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u45 Z2311 45),Z6457,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2893,Z7653,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3204,Z7842,(R u65 Z28 65)⟩,⟨Z1091,Z4252,Z1091,Z1091⟩,⟨Z1858,(R Z5140 u78 78),Z1858,Z1858⟩,⟨(R u49 Z2531 49),Z6873,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u70 Z277 70),Z3434,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1184,(R Z4745 u76 76),Z1184,Z1184⟩,⟨Z2048,(R Z5452 u91 91),Z2048,Z2048⟩,⟨Z2742,Z7281,Z2742,Z2742⟩⟩,⟨⟨(R u1 Z414 1),Z3691,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1330 u28 28),(R Z4930 u76 76),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2202,Z5852,Z2202,Z2202⟩,⟨Z2843,Z7513,Z2843,Z2843⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z3881,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u32 Z1578 32),(R Z5042 u76 76),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 Z2328 109),Z6578,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z2975 124),Z7677,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3246,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1124 70),Z4408,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1888,(R Z5167 u78 78),Z1888,Z1888⟩,⟨(R u49 Z2588 49),Z7119,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z320,Z3521,Z320,Z320⟩,⟨Z1201,(R Z4764 u78 78),Z1201,Z1201⟩,⟨Z2064,(R Z5515 u90 90),Z2064,Z2064⟩,⟨Z2770,Z7419,Z2770,Z2770⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z3756,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1495,(R Z4964 u76 76),Z1495,Z1495⟩,⟨(R u107 Z2227 107),Z6198,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2859,Z7575,Z2859,Z2859⟩⟩,⟨⟨(R u84 Z922 84),(R Z4068 u76 76),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1621 u91 91) u96 96),(R Z5065 u78 78),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u109 Z2361 109),Z6696,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7704,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3278,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u70 Z1140 70),Z4540,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1969 u6 6),(R Z5188 u78 78),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7198,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z342,Z3572,Z342,Z342⟩,⟨(R u84 Z1239 84),Z4879,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2085,Z5583,Z2085,Z2085⟩,⟨Z2787,Z7442,Z2787,Z2787⟩⟩,⟨⟨(R u109 Z660 109),Z3799,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1517,(R (R Z4989 u76 76) u90 90),Z1517,Z1517⟩,⟨(R u43 Z2246 43),Z6366,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2877,Z7618,Z2877,Z2877⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4124 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5098 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2484 u80 80),Z6800,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R u109 Z3139 109),Z7779,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3188,Z7807,(R u1 Z12 1)⟩,⟨Z1063,(R Z4175 u78 78),Z1063,Z1063⟩,⟨(R u107 Z1818 107),(R (R Z5123 u78 78) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2517 113),Z6854,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3337,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1167,Z4720,Z1167,Z1167⟩,⟨Z2020,Z5267,Z2020,Z2020⟩,⟨(R u49 Z2700 49),Z7246,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3653,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R Z1306 u91 91),(R (R Z4915 u76 76) u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5797,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2831,Z7479,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z784 16),Z3854,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1554,(R Z5027 u76 76),Z1554,Z1554⟩,⟨(R u109 Z2315 109),Z6469,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u113 Z2924 113),Z7657,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3208,Z7847,(R u65 Z32 65)⟩,⟨Z1096,Z4326,Z1096,Z1096⟩,⟨Z1866,(R Z5144 u78 78),Z1866,Z1866⟩,⟨(R u113 Z2551 113),Z7069,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u70 Z289 70),Z3491,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1188,(R Z4750 u76 76),Z1188,Z1188⟩,⟨Z2052,Z5463,Z2052,Z2052⟩,⟨Z2751,Z7288,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z446 65),Z3712,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1382 u28 28),(R Z4935 u76 76),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2206,Z5871,Z2206,Z2206⟩,⟨Z2847,Z7534,Z2847,Z2847⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3885,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1582 32),(R Z5047 u76 76),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u45 Z2332 45),Z6586,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z2986 124),Z7681,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3259,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,(R Z4434 u90 90),Z1128,Z1128⟩,⟨(R u45 Z1899 45),(R Z5172 u78 78),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2603 113),Z7140,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z325,Z3540,Z325,Z325⟩,⟨(R u32 Z1210 32),(R Z4800 u90 90),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2068,(R Z5527 u91 91),Z2068,Z2068⟩,⟨Z2774,Z7425,Z2774,Z2774⟩⟩,⟨⟨Z512,Z3761,Z512,Z512⟩,⟨Z1499,(R Z4968 u76 76),Z1499,Z1499⟩,⟨(R u107 Z2232 107),Z6300,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2864,Z7584,Z2864,Z2864⟩⟩,⟨⟨(R Z957 u20 20),(R Z4078 u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u32 (R u16 Z1628 16) 32),(R Z5069 u78 78),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6742,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7729,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨Z159,(R u124 Z3291 124),Z159,Z159⟩,⟨Z1149,Z4596,Z1149,Z1149⟩,⟨(R u70 Z1976 70),Z5217,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u84 Z2661 84),Z7214,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z347,Z3591,Z347,Z347⟩,⟨(R Z1251 u96 96),Z4892,(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨Z2089,(R Z5604 u90 90),Z2089,Z2089⟩,⟨Z2807,Z7455,Z2807,Z2807⟩⟩,⟨⟨(R u16 Z683 16),Z3813,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u32 Z1521 32),(R (R Z4995 u76 76) u91 91),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u107 Z2269 107),Z6406,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2881,Z7623,Z2881,Z2881⟩⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R (R Z4142 u78 78) u91 91),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1754,(R (R Z5103 u78 78) u91 91),Z1754,Z1754⟩,⟨(R u49 Z2491 49),Z6812,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 Z3147 109),Z7783,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3195,Z7827,(R u65 Z20 65)⟩,⟨Z1068,(R Z4186 u78 78),Z1068,Z1068⟩,⟨Z1833,(R (R Z5130 u78 78) u91 91),Z1833,Z1833⟩,⟨Z2522,Z6858,Z2522,Z2522⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3357,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1176,(R Z4736 u76 76),Z1176,Z1176⟩,⟨Z2028,Z5430,Z2028,Z2028⟩,⟨(R u113 Z2714 113),Z7260,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z385,Z3674,Z385,Z385⟩,⟨Z1315,(R (R Z4920 u76 76) u78 78),Z1315,Z1315⟩,⟨Z2155,Z5810,Z2155,Z2155⟩,⟨Z2835,Z7483,Z2835,Z2835⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),Z3873,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z5032 u76 76),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u109 Z2320 109),Z6490,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2942,Z7666,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3220,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1102,Z4362,Z1102,Z1102⟩,⟨Z1875,(R Z5158 u78 78),Z1875,Z1875⟩,⟨(R u113 Z2555 113),Z7081,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u70 Z296 70),Z3498,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1192,(R (R Z4755 u78 78) u90 90),Z1192,Z1192⟩,⟨Z2056,Z5494,Z2056,Z2056⟩,⟨Z2757,Z7402,Z2757,Z2757⟩⟩,⟨⟨Z471,Z3718,Z471,Z471⟩,⟨Z1467,(R (R Z4954 u76 76) u91 91),Z1467,Z1467⟩,⟨(R u43 Z2216 43),Z6006,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2851,Z7561,Z2851,Z2851⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z3980 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1590,(R Z5053 u76 76),Z1590,Z1590⟩,⟨(R u45 Z2336 45),Z6597,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u43 Z3018 43),Z7685,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3263,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1132,(R Z4482 u91 91),Z1132,Z1132⟩,⟨(R u109 Z1930 109),(R Z5177 u78 78),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2613 113),Z7157,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z330,Z3553,Z330,Z330⟩,⟨(R u32 Z1221 32),(R Z4833 u90 90),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2077,Z5561,Z2077,Z2077⟩,⟨Z2778,Z7429,Z2778,Z2778⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z3765,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1506,(R Z4975 u76 76),Z1506,Z1506⟩,⟨(R u107 Z2237 107),Z6314,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2869,Z7600,Z2869,Z2869⟩⟩,⟨⟨Z962,(R Z4096 u76 76),Z962,Z962⟩,⟨(R u32 (R u16 Z1635 16) 32),(R (R Z5089 u78 78) u90 90),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6780,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7771,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R u124 Z3296 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1153,Z4626,Z1153,Z1153⟩,⟨(R u70 Z1982 70),(R Z5223 u91 91),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u84 Z2667 84),Z7226,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z351,Z3613,Z351,Z351⟩,⟨Z1261,Z4899,Z1261,Z1261⟩,⟨Z2093,(R Z5623 u90 90),Z2093,Z2093⟩,⟨Z2815,Z7459,Z2815,Z2815⟩⟩,⟨⟨Z761,Z3820,Z761,Z761⟩,⟨Z1526,(R (R Z5001 u76 76) u91 91),Z1526,Z1526⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6422,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z2885,Z7632,Z2885,Z2885⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4154 u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1771,(R Z5108 u78 78),Z1771,Z1771⟩,⟨(R u49 Z2505 49),Z6822,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3160,Z7787,Z3160,Z3160⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3200,Z7836,(R u65 Z24 65)⟩,⟨Z1077,Z4224,Z1077,Z1077⟩,⟨Z1850,(R (R Z5134 u78 78) u91 91),Z1850,Z1850⟩,⟨(R u49 Z2526 49),Z6869,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3388,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1180,(R Z4740 u76 76),Z1180,Z1180⟩,⟨Z2043,(R Z5439 u90 90),Z2043,Z2043⟩,⟨(R u113 Z2725 113),Z7264,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u70 Z392 70),Z3682,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1325,(R (R Z4925 u76 76) u91 91),Z1325,Z1325⟩,⟨Z2178,Z5819,Z2178,Z2178⟩,⟨Z2839,Z7488,Z2839,Z2839⟩⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z3877,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u32 Z1574 32),(R Z5037 u76 76),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u109 Z2324 109),Z6520,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z2968 u60 60),Z7673,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3236,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1110,Z4392,Z1110,Z1110⟩,⟨Z1884,(R Z5163 u78 78),Z1884,Z1884⟩,⟨Z2574,Z7103,Z2574,Z2574⟩⟩,⟨⟨Z300,Z3505,Z300,Z300⟩,⟨Z1196,(R Z4760 u78 78),Z1196,Z1196⟩,⟨Z2060,Z5504,Z2060,Z2060⟩,⟨Z2763,Z7414,Z2763,Z2763⟩⟩,⟨⟨Z478,Z3733,Z478,Z478⟩,⟨Z1489,(R Z4959 u76 76),Z1489,Z1489⟩,⟨(R u43 Z2223 43),Z6174,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2855,Z7570,Z2855,Z2855⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4052 u76 76) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1614,(R (R Z5060 u78 78) u90 90),Z1614,Z1614⟩,⟨(R u109 Z2356 109),Z6638,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u107 Z3037 107),Z7699,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 Z3268 32),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1136,Z4520,Z1136,Z1136⟩,⟨Z1955,(R Z5182 u78 78),Z1955,Z1955⟩,⟨Z2626,Z7191,Z2626,Z2626⟩⟩,⟨⟨Z334,Z3563,Z334,Z334⟩,⟨Z1231,Z4872,Z1231,Z1231⟩,⟨Z2081,Z5577,Z2081,Z2081⟩,⟨Z2783,Z7433,Z2783,Z2783⟩⟩,⟨⟨(R u45 Z628 45),Z3774,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1513,(R (R Z4983 u76 76) u90 90),Z1513,Z1513⟩,⟨(R u107 Z2241 107),Z6342,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2873,Z7608,Z2873,Z2873⟩⟩,⟨⟨(R Z988 u91 91),(R Z4108 u76 76),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u32 (R u16 Z1645 16) 32),(R Z5094 u78 78),(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨Z2456,Z6787,Z2456,Z2456⟩,⟨(R u45 Z3115 45),Z7775,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3304,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1158,Z4644,Z1158,Z1158⟩,⟨(R u70 Z1987 70),(R Z5243 u90 90),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7232,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z359,Z3618,Z359,Z359⟩,⟨Z1276,(R (R Z4906 u76 76) u78 78),Z1276,Z1276⟩,⟨Z2097,(R Z5700 u91 91),Z2097,Z2097⟩,⟨Z2820,Z7469,Z2820,Z2820⟩⟩,⟨⟨(R Z773 u80 80),Z3826,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u32 Z1531 32),(R Z5006 u76 76),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u45 Z2306 45),Z6438,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2889,Z7638,Z2889,Z2889⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4162 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1780,(R Z5113 u78 78),Z1780,Z1780⟩,⟨(R u113 Z2509 113),Z6830,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3175,Z7791,Z3175,Z3175⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35170 ok35170)
