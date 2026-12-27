import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s26957 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9371648634557661675544) (lf 90117) (lf 90117)) (node (lf 4228112407) (lf 1103503963624030216) (lf 4228112407) (lf 4228112407)) (lf 140200551866551) (lf 16040943823)) (node (node (lf 221195) (lf 8633886968994110799916) (lf 221195) (lf 221195)) (node (lf 12416508041) (lf 1103483075587145776) (lf 12416508041) (lf 12416508041)) (lf 1663051) (lf 1040481)) (node (node (lf 14027202705) (lf 100062001102902) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 7305649320498383061004) (lf 16040468655) (lf 16040468655)) (lf 12396644407632502292496) (lf 3211569)) (node (node (lf 31337759285257) (lf 128650914381888) (lf 31337759285257) (lf 31337759285257)) (lf 105015642841239) (lf 1810637) (lf 3539301))) (node (node (node (lf 1335431) (lf 83569729339416) (lf 1335431) (lf 1335431)) (node (lf 88521156264080) (lf 1103473178103300116) (lf 88521156264080) (lf 88521156264080)) (lf 1597507) (lf 811091)) (node (node (lf 112710479093893) (lf 94566053838892) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884532267569981440010) (lf 1103492972131467326) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 44535388921925) (lf 3293449)) (node (node (lf 14161240211) (lf 954865381221597242) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 6789149501329412243482) (lf 11879702701) (lf 11879702701)) (lf 1728659) (lf 3244351)) (node (node (lf 12416393365) (lf 112158239916108) (lf 12416393365) (lf 12416393365)) (lf 35737953558553) (lf 53332689952801) (lf 3473779))) (node (node (node (lf 2483200005) (lf 6715425576528734748700) (lf 2483200005) (lf 2483200005)) (node (lf 12013887651) (lf 1103490770423824406) (lf 12013887651) (lf 12013887651)) (lf 46734412161093) (lf 2007221)) (node (node (lf 647215) (lf 918833285130879028) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 5460866824533992112136) (lf 26941055131661) (lf 26941055131661)) (lf 8707854109071898132676) (lf 3211543)) (node (node (lf 117110136316053) (lf 139646433034304) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 7305739406784581795878) (lf 12282388627) (lf 12282388627)) (lf 12618104422856248573974) (lf 3195211)) (node (node (lf 1286173) (lf 117655798071382) (lf 1286173) (lf 1286173)) (lf 1414162721943142426) (lf 13208400242012121219142) (lf 83572212826136))) (node (node (node (lf 581639) (lf 1144000075715313692) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 1103478676735262756) (lf 56628540203047) (lf 56628540203047)) (lf 98530627489893313900199942) (lf 1941725)) (node (node (lf 5435957261) (lf 98962758172724) (lf 5435957261) (lf 5435957261)) (node (lf 8707709974640019669132) (lf 5682263784414951669772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 7449862223) (lf 3211553)) (node (node (lf 84023517546408279781031942) (lf 117654589980736) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002839869819446395028) (lf 7674755362948341383224) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14363033752) (lf 3490133)) (node (node (lf 103914654638229) (lf 1144042956669255786) (lf 103914654638229) (lf 103914654638229)) (lf 12685058221) (lf 1062978719843958954) (lf 128652189450304)))) (node (node (node (node (lf 155659) (lf 810731500642664472) (lf 155659) (lf 155659)) (node (lf 35736342732825) (lf 1103469879031496716) (lf 35736342732825) (lf 35736342732825)) (lf 139650796044470) (lf 140203773485263)) (node (node (lf 1269899) (lf 837764092986343468) (lf 1269899) (lf 1269899)) (node (lf 1450149) (lf 1103496269726875696) (lf 1450149) (lf 1450149)) (lf 12175328511995280900106) (lf 794689)) (node (node (lf 1812111379) (lf 918834387595395126) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 7305739392490930634764) (lf 12819226791) (lf 12819226791)) (lf 114912791199888) (lf 3375413)) (node (node (lf 84122774184073) (lf 116556286296136) (lf 84122774184073) (lf 84122774184073)) (lf 135802505322647) (lf 14832738461) (lf 3391851))) (node (node (node (lf 1335443) (lf 83570937364504) (lf 1335443) (lf 1335443)) (node (lf 10805772432) (lf 1103489670777962516) (lf 10805772432) (lf 10805772432)) (lf 13356277955) (lf 2023669)) (node (node (lf 7526974222789667537028) (lf 819754092523339828) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129204227498147) (lf 1103496271069052996) (lf 129204227498147) (lf 129204227498147)) (lf 1495239061920104516) (lf 3244301)) (node (node (lf 46731190542357) (lf 102262634971194) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686289) (lf 6789194540624220913696) (lf 11879686289) (lf 11879686289)) (lf 186922681647124) (lf 3547567)) (node (node (lf 12416393353) (lf 116554944217172) (lf 12416393353) (lf 12416393353)) (lf 66524816023605) (lf 6913040483) (lf 3375481))) (node (node (node (lf 11074084997) (lf 819740898383806492) (lf 11074084997) (lf 11074084997)) (node (lf 55528357404707) (lf 1103489671180615706) (lf 55528357404707) (lf 55528357404707)) (lf 97926090784102505085681668) (lf 8121147447)) (node (node (lf 1433745) (lf 98962757910580) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 6789095448238279049224) (lf 97318390292645) (lf 97318390292645)) (lf 8707854107422429315212) (lf 3326231)) (node (node (lf 6641530511650192507012) (lf 1053954470104891456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638464533) (lf 8781478932684030279718) (lf 31339638464533) (lf 31339638464533)) (lf 14967038103) (lf 3342667)) (node (node (lf 18143888187405) (lf 139646433263712) (lf 18143888187405) (lf 18143888187405)) (lf 103916399648923) (lf 61030076604459) (lf 98965375156276))) (node (node (node (lf 1630343) (lf 954848889352650780) (lf 1630343) (lf 1630343)) (node (lf 10847144912193109417990) (lf 1103492970386636836) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 963883583311200390) (lf 2089087)) (node (node (lf 3288604689) (lf 1053941275965554740) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 6272559594774731063308) (lf 3288719399) (lf 3288719399)) (lf 16040730831) (lf 3162407)) (node (node (lf 118209782145171) (lf 6711672896) (lf 118209782145171) (lf 118209782145171)) (lf 34638441930791) (lf 14967087307) (lf 3490135)) (node (node (lf 8117288054694580748428) (lf 1103466580228128776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1564735) (lf 15906726061) (lf 139647305891904)))) (node (node (node (node (lf 548883) (lf 810731503863889944) (lf 548883) (lf 548883)) (node (lf 53330676293661) (lf 1103489670241091596) (lf 53330676293661) (lf 53330676293661)) (lf 35738356228145) (lf 1958097)) (node (node (lf 42334217805837) (lf 94564711399468) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515697) (lf 1103489673193881656) (lf 1515697) (lf 1515697)) (lf 13758980291) (lf 3252619)) (node (node (lf 10134659219) (lf 963870382661222454) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 6272586620770541846548) (lf 1450033) (lf 1450033)) (lf 14430150867) (lf 3506485)) (node (node (lf 101715631349911) (lf 139646433230920) (lf 101715631349911) (lf 101715631349911)) (lf 9076653869361651925142) (lf 12913288357932668928030) (lf 3260783))) (node (node (node (lf 1089541) (lf 963853891194765336) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 1103512760522489876) (lf 2886000675) (lf 2886000675)) (lf 13624729795) (lf 2023651)) (node (node (lf 253969) (lf 819754094670823476) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 1103496271203270726) (lf 129205167022243) (lf 129205167022243)) (lf 114912724082829) (lf 3211535)) (node (node (lf 86321931657363) (lf 1053944574500405306) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959857203) (lf 7305739403486046912544) (lf 3959857203) (lf 3959857203)) (lf 14832804037) (lf 3211591)) (node (node (lf 85231410240267290920763402) (lf 1053958868151599188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 101717107974297) (lf 15772442819) (lf 3219847))) (node (node (node (lf 13221601413) (lf 85766739329052) (lf 13221601413) (lf 13221601413)) (node (lf 55528894275589) (lf 1103483074513403936) (lf 55528894275589) (lf 55528894275589)) (lf 954875284410613892) (lf 17114783959)) (node (node (lf 1433735) (lf 1144013269854847028) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 7305676339897124077576) (lf 95119232770189) (lf 95119232770189)) (lf 5436465223) (lf 3244315)) (node (node (lf 1237015) (lf 116554675683392) (lf 1237015) (lf 1237015)) (node (lf 1387139475112755220) (lf 7305739412282139934768) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 122609976631495) (lf 3178833)) (node (node (lf 88521223397517) (lf 128650914381920) (lf 88521223397517) (lf 88521223397517)) (lf 855787295844221098) (lf 1630361895557480490) (lf 116557561364544))) (node (node (node (lf 79791760533807327459983364) (lf 1144000075715575836) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 819750800901554310) (lf 1103478676869480486) (lf 819750800901554310) (lf 819750800901554310)) (lf 963883583311200390) (lf 140204310257855)) (node (node (lf 10805715085) (lf 1053941276905127988) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 7231790286609372577804) (lf 4228243499) (lf 4228243499)) (lf 14966972615) (lf 3309863)) (node (node (lf 963870385950048390) (lf 139646433230912) (lf 963870385950048390) (lf 963870385950048390)) (lf 93696104730989123407855654) (lf 14967005339) (lf 3342687)) (node (node (lf 8117414157133615890572) (lf 1103475376321282056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 34638576148527) (lf 1957999) (lf 1144031961552699403)))) (node (node (node (node (lf 1204357) (lf 83567716073496) (lf 1204357) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 1103503963892465676) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35737953509409) (lf 130857723101360)) (node (node (lf 112709673787525) (lf 918828890037256236) (lf 112709673787525) (lf 112709673787525)) (node (lf 1400875) (lf 1103503966845255736) (lf 1400875) (lf 1400875)) (lf 15772278987) (lf 3178761)) (node (node (lf 10403111059) (lf 1144014369366769718) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 8781397857995132813332) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1761491) (lf 3440955)) (node (node (lf 12416393367) (lf 954875279242330188) (lf 12416393367) (lf 12416393367)) (lf 1515577) (lf 17114587343) (lf 3482023))) (node (node (node (lf 4630585349) (lf 1053925883742339096) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 1103478675795738646) (lf 15235063971) (lf 15235063971)) (lf 15235375299) (lf 1859763)) (node (node (lf 385035) (lf 837768491032854580) (lf 385035) (lf 385035)) (node (lf 8633913990596238000266) (lf 1103503968053215306) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 121510062301381) (lf 3326223)) (node (node (lf 99516339658901) (lf 1144016568390189114) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170915) (lf 6789167522324991524902) (lf 12148170915) (lf 12148170915)) (lf 1761367) (lf 3342663)) (node (node (lf 10537361555) (lf 1053959967663194198) (lf 10537361555) (lf 10537361555)) (lf 1531963) (lf 195719848542244) (lf 702645106632753159))) (node (node (node (lf 7231862348606289805445) (lf 85768349941788) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611185285) (lf 1103496268653133856) (lf 11611185285) (lf 11611185285)) (lf 1630279) (lf 206716307161144)) (node (node (lf 1187857) (lf 918833288083767348) (lf 1187857) (lf 1187857)) (node (lf 6936768500368374268044) (lf 7305739390291907379208) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6375989323) (lf 3440925)) (node (node (lf 84022336846697872777953286) (lf 116556286296128) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447573) (lf 7674728341350577111096) (lf 103916265447573) (lf 103916265447573)) (lf 135804116066455) (lf 3375445)) (node (node (lf 103914386186389) (lf 128650914381924) (lf 103914386186389) (lf 103914386186389)) (lf 855786745484361882) (lf 129207851638955) (lf 6442975243))) (node (node (node (lf 10268778629) (lf 1053928081826037788) (lf 10268778629) (lf 10268778629)) (node (lf 1368229) (lf 1103490771497566246) (lf 1368229) (lf 1368229)) (lf 44535120437257) (lf 140204243140798)) (node (node (lf 11879456905) (lf 837769594302578742) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 8191020978444014092300) (lf 7449600047) (lf 7449600047)) (lf 53331750395977) (lf 3309867)) (node (node (lf 18143619768329) (lf 139646433263680) (lf 18143619768329) (lf 18143619768329)) (lf 105015777091735) (lf 122060556288154) (lf 3391845)) (node (node (lf 6375612447) (lf 1103489669972656136) (lf 6375612447) (lf 6375612447)) (lf 96114251527134608856825886) (lf 13503584176538449985582) (lf 139647037456480))))) (node (node (node (node (node (lf 155653) (lf 6715425574329711493144) (lf 155653) (lf 155653)) (node (lf 6375596055) (lf 1103512759717183496) (lf 6375596055) (lf 6375596055)) (lf 140200551866543) (lf 16040943791)) (node (node (lf 352267) (lf 810742498980167724) (lf 352267) (lf 352267)) (node (lf 1515687) (lf 1103489672657010736) (lf 1515687) (lf 1515687)) (lf 12175202411205714526218) (lf 1040449)) (node (node (lf 7674638256168252833928) (lf 100062269538358) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 6789149493632830849036) (lf 11745452199) (lf 11745452199)) (lf 12396644407632502259728) (lf 3244337)) (node (node (lf 31338296188937) (lf 1144042956669141056) (lf 31338296188937) (lf 31338296188937)) (lf 100617327796375) (lf 1810589) (lf 3359079))) (node (node (node (lf 1204363) (lf 83570937298968) (lf 1204363) (lf 1204363)) (node (lf 88521156264080) (lf 1103478675661520916) (lf 88521156264080) (lf 88521156264080)) (lf 4765294659) (lf 811059)) (node (node (lf 112711552835717) (lf 94566053871660) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816082665643) (lf 1103496270666399806) (lf 102816082665643) (lf 102816082665643)) (lf 44535388921869) (lf 3326217)) (node (node (lf 7748434236364146507923) (lf 102261024358458) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450159) (lf 7231952423892539605018) (lf 1450159) (lf 1450159)) (lf 1744981) (lf 3277119)) (node (node (lf 101715631349897) (lf 9371999943915899535436) (lf 101715631349897) (lf 101715631349897)) (lf 66524816023607) (lf 6510338081) (lf 3506547))) (node (node (node (lf 4630683653) (lf 810733699129049116) (lf 4630683653) (lf 4630683653)) (node (lf 15235113123) (lf 1103496267982045206) (lf 15235113123) (lf 15235113123)) (lf 55530505183301) (lf 2023543)) (node (node (lf 81605370723245044590002182) (lf 954862082686713908) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 6789032397843495747592) (lf 26941055082509) (lf 26941055082509)) (lf 8117504253868195217548) (lf 3227927)) (node (node (lf 117108525670533) (lf 112156629106752) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824099) (lf 7453313359374526644262) (lf 12550824099) (lf 12550824099)) (lf 14430134471) (lf 3244363)) (node (node (lf 18143888236565) (lf 1053959968602800214) (lf 18143888236565) (lf 18143888236565)) (lf 105016045559979) (lf 13208400242012121219110) (lf 85771235622940))) (node (node (node (lf 1122439) (lf 954848888547246108) (lf 1122439) (lf 1122439)) (node (lf 10846928735012479320070) (lf 1103483074781839396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 98531217785703672605851654) (lf 1941693)) (node (node (lf 2214731785) (lf 1053941275965521972) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488437388) (lf 5903624713299868942348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14027448523) (lf 3244321)) (node (node (lf 100615582834835) (lf 1053959967663112256) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 8781541999571487998020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14363033752) (lf 3539285)) (node (node (lf 103914654638221) (lf 1103458883646619656) (lf 103914654638221) (lf 103914654638221)) (lf 12685058205) (lf 1071985919098699946) (lf 9060679744)))) (node (node (node (node (lf 286731) (lf 7527082313574408159256) (lf 286731) (lf 286731)) (node (lf 53328528777241) (lf 1103473177566429196) (lf 53328528777241) (lf 53328528777241)) (lf 139650796044462) (lf 140203773485231)) (node (node (lf 1400971) (lf 918828887084367916) (lf 1400971) (lf 1400971)) (node (lf 1515685) (lf 1103503966308384816) (lf 1515685) (lf 1515685)) (lf 12175328513094792527882) (lf 3162371)) (node (node (lf 1812127763) (lf 8634031089679745056822) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 7453313345080875483148) (lf 16040452263) (lf 16040452263)) (lf 1728595) (lf 3391797)) (node (node (lf 101715094462613) (lf 117655797940296) (lf 101715094462613) (lf 101715094462613)) (lf 135801968320663) (lf 1826911) (lf 3441003))) (node (node (node (lf 1597587) (lf 7822338305145354944536) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 1103490770289606676) (lf 1335331) (lf 1335331)) (lf 13624713411) (lf 2007267)) (node (node (lf 7527046280383705464964) (lf 7527091336166825705524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129205167038635) (lf 1103503967650562116) (lf 129205167038635) (lf 129205167038635)) (lf 1495237412451287052) (lf 3260685)) (node (node (lf 46732801155093) (lf 1144016568389730362) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450129) (lf 7231916398394055458848) (lf 1450129) (lf 1450129)) (lf 1531270608053633044) (lf 3195205)) (node (node (lf 6789122479188201341064) (lf 1053958868151566420) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279119897) (lf 7181475939) (lf 3408249))) (node (node (node (lf 13221568645) (lf 8633895967397272535068) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275619) (lf 1103472079396962336) (lf 55528894275619) (lf 55528894275619)) (lf 117111747289283) (lf 7986798679)) (node (node (lf 1695889) (lf 98962892128308) (lf 1695889) (lf 1695889)) (node (lf 103915728511147) (lf 6789122469836043321352) (lf 103915728511147) (lf 103915728511147)) (lf 8707854109071898083468) (lf 3408153)) (node (node (lf 7822122132367603810436) (lf 112158239719488) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1387139475112869924) (lf 7305703380186586021930) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 16577650887) (lf 3440973)) (node (node (lf 1279038238836817932) (lf 128649974825056) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 103916399583387) (lf 1630363545429098570) (lf 98964099989511))) (node (node (node (lf 1122313) (lf 963856090218020892) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 1103496268921569316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 113263053914246) (lf 69826438225983)) (node (node (lf 5436088337) (lf 98964100382772) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 6493920523659648335884) (lf 4228259887) (lf 4228259887)) (lf 13893198023) (lf 3211559)) (node (node (lf 819738705199775878) (lf 6845890624) (lf 819738705199775878) (lf 819738705199775878)) (lf 34638441930775) (lf 14967087259) (lf 3162463)) (node (node (lf 8117414157133615939732) (lf 1103469878763061256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356244535) (lf 1941709) (lf 112158239719431)))) (node (node (node (node (lf 548899) (lf 819738699360550936) (lf 548899) (lf 548899)) (node (lf 53330676293657) (lf 1103490769752735756) (lf 53330676293657) (lf 53330676293657)) (lf 35738356228129) (lf 1958065)) (node (node (lf 80999653353768227677749252) (lf 1053936877918748716) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450121) (lf 1103490772705525816) (lf 1450121) (lf 1450121)) (lf 129206375243971) (lf 3260675)) (node (node (lf 10403094675) (lf 963870383869182006) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 6272613642368306118676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1745107) (lf 3522869)) (node (node (lf 10805780631) (lf 8053882952) (lf 10805780631) (lf 10805780631)) (lf 9076626847213796245654) (lf 105785658228184424395685918) (lf 3285391))) (node (node (node (lf 872488965) (lf 83570937561112) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 1103469879702585366) (lf 11208532131) (lf 11208532131)) (lf 14161600707) (lf 2023635)) (node (node (lf 385041) (lf 819754094939258932) (lf 385041) (lf 385041)) (node (lf 6862972516324592599178) (lf 1103503967784779846) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 112713566560397) (lf 3244303)) (node (node (lf 99516071190675) (lf 102262635233338) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959873587) (lf 6789149506826970382372) (lf 3959873587) (lf 3959873587)) (lf 14832803989) (lf 3227975)) (node (node (lf 10404098780955983101962) (lf 116556286427220) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 12416639129) (lf 15772442787) (lf 3416479))) (node (node (node (lf 11074183301) (lf 918820090991345692) (lf 11074183301) (lf 11074183301)) (node (lf 11611185315) (lf 1103489671583268896) (lf 11611185315) (lf 11611185315)) (lf 112163408068740) (lf 17114783927)) (node (node (lf 1695879) (lf 98962489540660) (lf 1695879) (lf 1695879)) (node (lf 103915460059277) (lf 6789194527430081380360) (lf 103915460059277) (lf 103915460059277)) (lf 6376005711) (lf 3277083)) (node (node (lf 30238650343447) (lf 116554944118848) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973740181) (lf 7674737344151785357360) (lf 101716973740181) (lf 101716973740181)) (lf 135804653068487) (lf 3244369)) (node (node (lf 103914654638235) (lf 1144042956669141088) (lf 103914654638235) (lf 103914654638235)) (lf 855787295844221082) (lf 131407411962059) (lf 117656804573248))) (node (node (node (lf 9740205138888510980100) (lf 1053928081826021404) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 1103483074916057126) (lf 11879637157) (lf 11879637157)) (lf 44535120453701) (lf 140203773386943)) (node (node (lf 11879456909) (lf 9371999930721760002100) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 7305577262904345001996) (lf 7449468971) (lf 7449468971)) (lf 16040714439) (lf 3326247)) (node (node (lf 1253401) (lf 6845923392) (lf 1253401) (lf 1253401)) (lf 105015777091763) (lf 14966939803) (lf 3490145)) (node (node (lf 2214846491) (lf 1103478674856214536) (lf 2214846491) (lf 2214846491)) (lf 69823216705591) (lf 69826438324327) (lf 9060679776)))) (node (node (node (node (lf 1335429) (lf 918817891968090136) (lf 1335429) (lf 1335429)) (node (lf 87046201075363972919820304) (lf 1103512759985618956) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 4362543153) (lf 974947)) (node (node (lf 95118293082253) (lf 8634031084182186917932) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831877675) (lf 1103512762938409016) (lf 58827831877675) (lf 58827831877675)) (lf 15772246211) (lf 3211529)) (node (node (lf 12013723795) (lf 100063612026934) (lf 12013723795) (lf 12013723795)) (node (lf 1369129474381430800) (lf 7231979442191768993812) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 14430134467) (lf 3473723)) (node (node (lf 101715631349909) (lf 963882478497087564) (lf 101715631349909) (lf 101715631349909)) (lf 35737953558581) (lf 140202699579599) (lf 3359091))) (node (node (node (lf 1409392645) (lf 774704902110019612) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 1103483073842315286) (lf 11476983971) (lf 11476983971)) (lf 8338874188302428700867) (lf 1728691)) (node (node (lf 385031) (lf 837768493180338228) (lf 385031) (lf 385031)) (node (lf 8633913991695749628042) (lf 1103512764146368586) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 114912724033677) (lf 3195157)) (node (node (lf 117108525703317) (lf 112155286896704) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170899) (lf 6789194543922755797030) (lf 12148170899) (lf 12148170899)) (lf 52232641372183) (lf 3408201)) (node (node (lf 12550643867) (lf 117655798022230) (lf 12550643867) (lf 12550643867)) (lf 34638576050203) (lf 1603336999258325028) (lf 702645114081869848))) (node (node (node (lf 73735) (lf 85768618377244) (lf 73735) (lf 73735)) (node (lf 12148056197) (lf 1103503965234642976) (lf 12148056197) (lf 12148056197)) (lf 56630151028807) (lf 2007277)) (node (node (lf 1140957193) (lf 954862083492184116) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486564) (lf 7674674271766769500168) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7449731147) (lf 3490077)) (node (node (lf 84023517438318590189256710) (lf 1144030862041055296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996881045) (lf 8781532985775163473976) (lf 103915996881045) (lf 103915996881045)) (lf 9076798001593970114710) (lf 3391829)) (node (node (lf 103914386186381) (lf 1144042956669141092) (lf 103914386186381) (lf 103914386186381)) (lf 12685107381) (lf 1071986469458690250) (lf 9328918592))) (node (node (node (lf 10268844169) (lf 9371999917527620468764) (lf 10268844169) (lf 10268844169)) (node (lf 12416589991) (lf 1103492970520854566) (lf 12416589991) (lf 12416589991)) (lf 1477224663142154308) (lf 140203706269886)) (node (node (lf 14026940553) (lf 918834384642506806) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 8781316788803793485836) (lf 11879702699) (lf 11879702699)) (lf 44535388905489) (lf 3457325)) (node (node (lf 31338296188951) (lf 128649974825024) (lf 31338296188951) (lf 31338296188951)) (lf 101717107859607) (lf 120960373571738) (lf 3424613)) (node (node (lf 2080595991) (lf 1103490769484300296) (lf 2080595991) (lf 2080595991)) (lf 96114251527134608588390430) (lf 13503584176538181550126) (lf 8053899275))))) (node (node (node (node (node (lf 286725) (lf 6862999526919656341528) (lf 286725) (lf 286725)) (node (lf 6375858207) (lf 1103463281961631756) (lf 6375858207) (lf 6375858207)) (lf 140200551833775) (lf 17114718415)) (node (node (lf 614411) (lf 819749694476828716) (lf 614411) (lf 614411)) (node (lf 1368201) (lf 1103490772168654896) (lf 1368201) (lf 1368201)) (lf 99740291179273090748661770) (lf 991329)) (node (node (lf 1204243) (lf 100063611715638) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 7453232280287582666764) (lf 12819226795) (lf 12819226795)) (lf 14027448525) (lf 3260721)) (node (node (lf 10330428900450345598996) (lf 139646433427520) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 105015642742935) (lf 14832804045) (lf 3408231))) (node (node (node (lf 1335435) (lf 1143997876692058136) (lf 1335435) (lf 1335435)) (node (lf 10805805208) (lf 1103483073708097556) (lf 10805805208) (lf 10805805208)) (lf 5033730115) (lf 679987)) (node (node (lf 112711552966797) (lf 9371999926323713490988) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204361732267) (lf 1103490773510832196) (lf 129204361732267) (lf 129204361732267)) (lf 42336231399437) (lf 3178765)) (node (node (lf 1220629) (lf 102261292793914) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 7305739400187512029210) (lf 11879686289) (lf 11879686289)) (lf 46734814781461) (lf 3309887)) (node (node (lf 10805780617) (lf 1144026463994839116) (lf 10805780617) (lf 10805780617)) (lf 66524279136281) (lf 6510223393) (lf 3539315))) (node (node (node (lf 9463472261) (lf 8633886960198017777692) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 1103503964563554326) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 55531042054213) (lf 8121147495)) (node (node (lf 1187979) (lf 963869282075672628) (lf 1187979) (lf 1187979)) (node (lf 1351106279510458404) (lf 6272559592575707807752) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 8707800064226900869260) (lf 3277079)) (node (node (lf 117110136348821) (lf 112156897542208) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824083) (lf 7674674288259443916838) (lf 12550824083) (lf 12550824083)) (lf 14430134423) (lf 3260747)) (node (node (lf 18143888236557) (lf 128649974808672) (lf 18143888236557) (lf 18143888236557)) (lf 105016045559963) (lf 13208400238163494748198) (lf 85771236081692))) (node (node (node (lf 1237127) (lf 8633995046589074866204) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 1103489671851704356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 98531217821735768226848774) (lf 1810621)) (node (node (lf 3288473609) (lf 98964100350004) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 6051198665889813790732) (lf 1433647) (lf 1433647)) (lf 14027448519) (lf 3277089)) (node (node (lf 118207768879251) (lf 117655797940288) (lf 118207768879251) (lf 118207768879251)) (lf 9002857885867424645268) (lf 1753240) (lf 3359063)) (node (node (lf 121506840682637) (lf 1103463281693196296) (lf 121506840682637) (lf 121506840682637)) (lf 12684992669) (lf 1941739) (lf 8053587979)))) (node (node (node (node (lf 548875) (lf 7896017195049270280216) (lf 548875) (lf 548875)) (node (lf 35736342732817) (lf 1103478675124649996) (lf 35736342732817) (lf 35736342732817)) (lf 139650796011694) (lf 1144045712696787118)) (node (node (lf 1663115) (lf 954857684640202796) (lf 1663115) (lf 1663115)) (node (lf 1351817) (lf 1103512762401538096) (lf 1351817) (lf 1351817)) (lf 13893214411) (lf 3187075)) (node (node (lf 3422740499) (lf 954863184614424630) (lf 3422740499) (lf 3422740499)) (node (lf 16040583343) (lf 7674674273965792755724) (lf 16040583343) (lf 16040583343)) (lf 5839167571) (lf 3424565)) (node (node (lf 10268893333) (lf 128649974775880) (lf 10268893333) (lf 10268893333)) (lf 7010591510958326464662) (lf 69825498701911) (lf 3457387))) (node (node (node (lf 1597603) (lf 918817894920978456) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 1103492969312894996) (lf 2617548835) (lf 2617548835)) (lf 14161584323) (lf 2007251)) (node (node (lf 7527046286980976582794) (lf 7822239241346715402292) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 102816082649251) (lf 1103512763743715396) (lf 102816082649251) (lf 102816082649251)) (lf 1495239061920055308) (lf 3326221)) (node (node (lf 46732801187861) (lf 954865382027067450) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 7305703374689027883040) (lf 1466419) (lf 1466419)) (lf 186922681532436) (lf 3227973)) (node (node (lf 1269787) (lf 116556286394452) (lf 1269787) (lf 1269787)) (lf 66524816023577) (lf 6778806339) (lf 3449251))) (node (node (node (lf 10000375941) (lf 819740902141902876) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 1103473178908606496) (lf 55528894341157) (lf 55528894341157)) (lf 117111747289221) (lf 7986798647)) (node (node (lf 1433739) (lf 1053941275965259828) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 7305631303900850290696) (lf 97318390292621) (lf 97318390292621)) (lf 1695823) (lf 3162395)) (node (node (lf 7822230218758660702340) (lf 1144026463994478656) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1387139475112869908) (lf 7305739408983605051434) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 14430036119) (lf 3490125)) (node (node (lf 1279039888305586188) (lf 8053899360) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 105015911276699) (lf 1630363545429098538) (lf 98965375615028))) (node (node (node (lf 40133852209157) (lf 1053928081825988636) (lf 40133852209157) (lf 40133852209157)) (node (lf 12282290339) (lf 1103503965503078436) (lf 12282290339) (lf 12282290339)) (lf 117661100425350) (lf 140204310388959)) (node (node (lf 5436219409) (lf 1053941275965571124) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 6789068428839538032652) (lf 7449485359) (lf 7449485359)) (lf 14966972619) (lf 3227943)) (node (node (lf 963853893275631750) (lf 128649974775872) (lf 963853893275631750) (lf 963853893275631750)) (lf 31339772698647) (lf 14832722075) (lf 3277151)) (node (node (lf 8117414157133615939724) (lf 1103472077786349576) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823350956091) (lf 1941677) (lf 116557561659476)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819738703118647320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293649) (lf 1103492968776024076) (lf 53330676293649) (lf 53330676293649)) (lf 4362592313) (lf 1941713)) (node (node (lf 81000833945388945089052676) (lf 94566053576748) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515657) (lf 1103492971728814136) (lf 1515657) (lf 1515657)) (lf 15772262603) (lf 3318163)) (node (node (lf 12013707411) (lf 100063611977782) (lf 12013707411) (lf 12013707411)) (node (lf 1369129474381430828) (lf 6789122476433113088020) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 14295916739) (lf 3359031)) (node (node (lf 101715094462601) (lf 139646433263688) (lf 101715094462601) (lf 101715094462601)) (lf 9076653869361651826838) (lf 12913288357382309134366) (lf 3309935))) (node (node (node (lf 1409359877) (lf 1143997876692320280) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 1103472078725873686) (lf 11476967587) (lf 11476967587)) (lf 15235342531) (lf 2023603)) (node (node (lf 647185) (lf 819754096281436212) (lf 647185) (lf 647185)) (node (lf 8633859947400709554314) (lf 1103512763877933126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 121509793849485) (lf 3260687)) (node (node (lf 117108257235091) (lf 1144016568389992506) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 7305676355290286866468) (lf 12282405043) (lf 12282405043)) (lf 14295802005) (lf 3260743)) (node (node (lf 10404224882845061103626) (lf 1053958868151615572) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 12416622745) (lf 128658095751330) (lf 3383707))) (node (node (node (lf 13221666949) (lf 954848888547180572) (lf 13221666949) (lf 13221666949)) (node (lf 12148056227) (lf 1103490771094913056) (lf 12148056227) (lf 12148056227)) (lf 116561454579844) (lf 16577650871)) (node (node (lf 1695919) (lf 98964100153396) (lf 1695919) (lf 1695919)) (node (lf 103915460010125) (lf 7305703361494888349704) (lf 103915460010125) (lf 103915460010125)) (lf 7449747535) (lf 3326235)) (node (node (lf 47830836387863) (lf 116555078336576) (lf 47830836387863) (lf 47830836387863)) (node (lf 103915996995733) (lf 7305793459875714990136) (lf 103915996995733) (lf 103915996995733)) (lf 122609976533143) (lf 3260753)) (node (node (lf 121506840682651) (lf 139646433427552) (lf 121506840682651) (lf 121506840682651)) (lf 855787295844155546) (lf 131407411962027) (lf 6442975239))) (node (node (node (lf 9740205143286557491204) (lf 85769960849436) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416508069) (lf 1103486373450989606) (lf 12416508069) (lf 12416508069)) (lf 40136939708425) (lf 140204243271902)) (node (node (lf 14026940557) (lf 1144013269855305780) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 7453151215494289850380) (lf 4228243495) (lf 4228243495)) (lf 16040845519) (lf 3162411)) (node (node (lf 18143619768341) (lf 128649974808640) (lf 18143619768341) (lf 18143619768341)) (lf 101717107957927) (lf 122060556353738) (lf 3514795)) (node (node (lf 2214846487) (lf 1103483072902791176) (lf 2214846487) (lf 2214846487)) (lf 96111964126363120197550110) (lf 61030076833839) (lf 8053850123)))) (node (node (node (node (lf 1597573) (lf 963853888912883736) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972919787536) (lf 1103469879568367636) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 4362543137) (lf 974931)) (node (node (lf 112710479126669) (lf 954857687056285740) (lf 112710479126669) (lf 112710479126669)) (node (lf 90067113590792198824411146) (lf 1103489673596534846) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 8634004080183119200394) (lf 3227913)) (node (node (lf 14161207443) (lf 1144014369366933558) (lf 14161207443) (lf 14161207443)) (node (lf 1369129474381414416) (lf 6789149499130388987926) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 14430134419) (lf 3522875)) (node (node (lf 10805780629) (lf 112156897706060) (lf 10805780629) (lf 10805780629)) (lf 31339772813337) (lf 139652943757518) (lf 3391859))) (node (node (node (lf 2483134469) (lf 8633850931400998748188) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 1103486372377247766) (lf 12013854883) (lf 12013854883)) (lf 1613893) (lf 1108019663920054450)) (node (node (lf 385055) (lf 837768494790950964) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 1103503968455868496) (lf 1417261) (lf 1417261)) (lf 121510062301325) (lf 3227925)) (node (node (lf 99516071190661) (lf 6443040832) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550856883) (lf 7010591501604692099110) (lf 12550856883) (lf 12550856883)) (lf 12618104422856248672326) (lf 3490121)) (node (node (lf 12550627475) (lf 1144031961552781398) (lf 12550627475) (lf 12550627475)) (lf 1414164371814629418) (lf 195719848296484) (lf 810731505138958360))) (node (node (node (lf 188423) (lf 1053928081825726492) (lf 188423) (lf 188423)) (node (lf 810742502000967812) (lf 1103512761327796256) (lf 810742502000967812) (lf 810742502000967812)) (lf 56630687899719) (lf 2007261)) (node (node (lf 2214731789) (lf 954862085102796852) (lf 2214731789) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 8781478916191355863048) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6375989319) (lf 3522845)) (node (node (lf 84023517546404981246148614) (lf 117654187327552) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 7674737348549831868472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14430150809) (lf 3424597)) (node (node (lf 121506572230797) (lf 139646433427556) (lf 121506572230797) (lf 121506572230797)) (lf 12685107373) (lf 1071986469458690218) (lf 9328951360))) (node (node (node (lf 684626317392527492) (lf 1144000075715772444) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879637129) (lf 1103496269055787046) (lf 11879637129) (lf 11879637129)) (lf 1477220814650114056) (lf 1148553160883421374)) (node (node (lf 11879587985) (lf 954863182198341686) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 6272586616372495335436) (lf 11879702695) (lf 11879702695)) (lf 101553310987325458780586000) (lf 3522861)) (node (node (lf 31337759301641) (lf 8053899328) (lf 31337759301641) (lf 31337759301641)) (lf 135802102669479) (lf 122059885199514) (lf 3457381)) (node (node (lf 4228112411) (lf 1103492968507588616) (lf 4228112411) (lf 4228112411)) (lf 96114251522628260181950494) (lf 110621361574202983892762670) (lf 7822122132363240767512))))) (node (node (node (node (node (lf 548869) (lf 810731500105793560) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 1103464381473275916) (lf 1318945) (lf 1318945)) (lf 105015844192430) (lf 17114718383)) (node (node (lf 1155211) (lf 819749698234925100) (lf 1155211) (lf 1155211)) (node (lf 12416589989) (lf 1103492971191943216) (lf 12416589989) (lf 12416589989)) (lf 12175328513094859710474) (lf 991297)) (node (node (lf 1543675923) (lf 1144014369366474806) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 7231952416195958210572) (lf 16040452267) (lf 16040452267)) (lf 14027432081) (lf 3309873)) (node (node (lf 88520954929301) (lf 112158239719496) (lf 88520954929301) (lf 88520954929301)) (lf 135802505322663) (lf 14832803997) (lf 3359083))) (node (node (node (lf 1597579) (lf 83569326751768) (lf 1597579) (lf 1597579)) (node (lf 10805805200) (lf 1103486372243030036) (lf 10805805200) (lf 10805805200)) (lf 5033746499) (lf 1666396739890462770)) (node (node (lf 6346382602072256233604) (lf 1144008871808794668) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102815948431523) (lf 1103492972534120516) (lf 102815948431523) (lf 102815948431523)) (lf 44535388872717) (lf 3195149)) (node (node (lf 29139004497941) (lf 1053944574500143162) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450157) (lf 6789149504627947126816) (lf 1450157) (lf 1450157)) (lf 186922681647172) (lf 3350935)) (node (node (lf 12416458905) (lf 963886876543598676) (lf 12416458905) (lf 12416458905)) (lf 35737953542169) (lf 1585320401457250336) (lf 3252619))) (node (node (node (lf 10000343173) (lf 810733702887145500) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 1103512760656707606) (lf 1351717) (lf 1351717)) (lf 55531042086981) (lf 8121147479)) (node (node (lf 1187975) (lf 98962489475124) (lf 1187975) (lf 1187975)) (node (lf 1351104630041640972) (lf 7305586267904576503816) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 8707854109071898132620) (lf 3293463)) (node (node (lf 117110136283269) (lf 112157031759936) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 8191183122324250886182) (lf 1482805) (lf 1482805)) (lf 14967038151) (lf 3293515)) (node (node (lf 15944730714125) (lf 8053882976) (lf 15944730714125) (lf 15944730714125)) (lf 103916399648939) (lf 1925227) (lf 963864887586111532))) (node (node (node (lf 1368199) (lf 918820093944234012) (lf 1368199) (lf 1368199)) (node (lf 10847144912192639614982) (lf 1103490771363348516) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 98531217821735768159698950) (lf 134156258083004)) (node (node (lf 5435957257) (lf 1144013269855109172) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 6124985642184786214924) (lf 3288719403) (lf 3288719403)) (lf 14966989007) (lf 3326241)) (node (node (lf 118209782161559) (lf 1144031961552699456) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 1736856) (lf 3408215)) (node (node (lf 6936696433977169445004) (lf 1103464381204840456) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 851282596235411612) (lf 15906726093) (lf 9329115200)))) (node (node (node (node (lf 286739) (lf 810731502253277208) (lf 286739) (lf 286739)) (node (lf 53328528777233) (lf 1103483073171226636) (lf 53328528777233) (lf 53328528777233)) (lf 1144019321196298414) (lf 1958125)) (node (node (lf 1155085) (lf 94564442964012) (lf 1155085) (lf 1155085)) (node (lf 12416589961) (lf 1103486374658949176) (lf 12416589961) (lf 12416589961)) (lf 129206509478091) (lf 3227907)) (node (node (lf 5570224147) (lf 963870382258569270) (lf 5570224147) (lf 5570224147)) (node (lf 8781505959783715651750) (lf 6272568606372032331796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5839151123) (lf 3473717)) (node (node (lf 88520954929289) (lf 8053850184) (lf 88520954929289) (lf 88520954929289)) (lf 9076653869361651925158) (lf 12913153249393488019486) (lf 3539307))) (node (node (node (lf 7158066364012550996100) (lf 954846691940007960) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 1103496267847827476) (lf 2885984291) (lf 2885984291)) (lf 15235326147) (lf 2007219)) (node (node (lf 7527046286980775231620) (lf 7896026217641687826484) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129204361715875) (lf 1103492972668338246) (lf 129204361715875) (lf 129204361715875)) (lf 114912724082885) (lf 3162383)) (node (node (lf 83418980732527781374738436) (lf 963872582892437562) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 7231952427191074488352) (lf 3691421747) (lf 3691421747)) (lf 117112149942421) (lf 3162439)) (node (node (lf 32437539397651) (lf 1144030862041153620) (lf 32437539397651) (lf 32437539397651)) (lf 12416639157) (lf 7181492323) (lf 3187075))) (node (node (node (lf 11074117765) (lf 837755296893321244) (lf 11074117765) (lf 11074117765)) (node (lf 55528357404677) (lf 1103478676466827296) (lf 55528357404677) (lf 55528357404677)) (lf 116561924366530) (lf 7986667575)) (node (node (lf 1695883) (lf 98964100087860) (lf 1695883) (lf 1695883)) (node (lf 103915460059301) (lf 6789149491433807593480) (lf 103915460059301) (lf 103915460059301)) (lf 5436465227) (lf 3195163)) (node (node (lf 7822230220957683957892) (lf 963886874261880896) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387137825643986964) (lf 7231952435987167510576) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 16577650839) (lf 3539277)) (node (node (lf 88521223397525) (lf 139646433280096) (lf 88521223397525) (lf 88521223397525)) (lf 105015911211163) (lf 1630363545428901930) (lf 4832362507))) (node (node (node (lf 9739988966106397196292) (lf 85769960816668) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 1103512761596231716) (lf 12282355879) (lf 12282355879)) (lf 117661570228358) (lf 140204310388927)) (node (node (lf 9731940489) (lf 98964100399156) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 7010429357724455305228) (lf 3154468903) (lf 3154468903)) (lf 16040714443) (lf 3260711)) (node (node (lf 963870386017198214) (lf 8053850176) (lf 963870386017198214) (lf 963870386017198214)) (lf 34638307581975) (lf 14967005387) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 1103473177297993736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 69823350956087) (lf 15906480301) (lf 117656804851798)))) (node (node (node (node (lf 1138821) (lf 837753101628162072) (lf 1138821) (lf 1138821)) (node (lf 87045020344130017658339344) (lf 1103496267310956556) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356162593) (lf 1712305)) (node (node (lf 81000834017446539126980612) (lf 1144008871808335916) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 828759099600830600) (lf 1103496270263746616) (lf 828759099600830600) (lf 828759099600830600)) (lf 13893198019) (lf 3514795)) (node (node (lf 14161191059) (lf 100063612010550) (lf 14161191059) (lf 14161191059)) (node (lf 1369121227842879504) (lf 6789149498030877360148) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 14295916691) (lf 3359035)) (node (node (lf 10268893321) (lf 954875277631717452) (lf 10268893321) (lf 10268893321)) (lf 9076653868811560468630) (lf 17114587351) (lf 3342703))) (node (node (node (lf 2483101701) (lf 83570937610264) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 1103473178237517846) (lf 12013838499) (lf 12013838499)) (lf 14161633475) (lf 1859795)) (node (node (lf 253963) (lf 9371765743541136310324) (lf 253963) (lf 253963)) (node (lf 8633913991695816810634) (lf 1103496271471706186) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 130305886871693) (lf 3293455)) (node (node (lf 117110136283283) (lf 1144016568390025274) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 7674611236765148987428) (lf 12550840499) (lf 12550840499)) (lf 9003002017000365523092) (lf 3293511)) (node (node (lf 102814874558611) (lf 116556286443604) (lf 102814874558611) (lf 102814874558611)) (lf 101717040857240) (lf 195719848542276) (lf 9060286475))) (node (node (node (lf 13221798021) (lf 963856087936139292) (lf 13221798021) (lf 13221798021)) (node (lf 12148121765) (lf 1103492970118201376) (lf 12148121765) (lf 12148121765)) (lf 116561924366468) (lf 8121147449)) (node (node (lf 927837190414745734) (lf 8633995059783214399540) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 130303739076749) (lf 7231952413996934955016) (lf 130303739076749) (lf 130303739076749)) (lf 5302214727) (lf 3391773)) (node (node (lf 47832447000599) (lf 1053958868151468096) (lf 47832447000599) (lf 47832447000599)) (node (lf 99517816152213) (lf 7453367412465659838520) (lf 99517816152213) (lf 99517816152213)) (lf 135804653068439) (lf 3342673)) (node (node (lf 86322065875085) (lf 8053899364) (lf 86322065875085) (lf 86322065875085)) (lf 846779546229620890) (lf 131407411765419) (lf 9060483136))) (node (node (node (lf 9740205143287027277830) (lf 1144000075715608604) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11208532105) (lf 1103489671985922086) (lf 11208532105) (lf 11208532105)) (lf 44535120453641) (lf 140204243271870)) (node (node (lf 10805715081) (lf 837769592960401462) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 7674512144379207122956) (lf 7449468967) (lf 7449468967)) (lf 1712209) (lf 3195179)) (node (node (lf 13745439023113) (lf 8053882944) (lf 13745439023113) (lf 13745439023113)) (lf 105015777091751) (lf 122060556353690) (lf 3375461)) (node (node (lf 4228128799) (lf 1103486371437723656) (lf 4228128799) (lf 4228128799)) (lf 96114251527134608856891422) (lf 13503516619794991923246) (lf 9329115232)))) (node (node (node (node (lf 1204359) (lf 83569326686232) (lf 1204359) (lf 1204359)) (node (lf 88521223381137) (lf 1103472078591655956) (lf 88521223381137) (lf 88521223381137)) (lf 4362477601) (lf 974899)) (node (node (lf 112711552868493) (lf 963864886311043116) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884478223274941366282) (lf 1103490773108179006) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1679437) (lf 3260681)) (node (node (lf 12013756563) (lf 918836583665762362) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 6272613645666841002010) (lf 11879702701) (lf 11879702701)) (lf 1728707) (lf 3162431)) (node (node (lf 10268876937) (lf 112158239883340) (lf 10268876937) (lf 10268876937)) (lf 66524279136309) (lf 6510338129) (lf 3424627))) (node (node (node (lf 4630618117) (lf 774704905868115996) (lf 4630618117) (lf 4630618117)) (node (lf 15235080355) (lf 1103489670912180246) (lf 15235080355) (lf 15235080355)) (lf 55530236715075) (lf 2007253)) (node (node (lf 647199) (lf 98960878862388) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 1103512765488545886) (lf 26941055131685) (lf 26941055131685)) (lf 130306155323533) (lf 3162391)) (node (node (lf 117108257235077) (lf 8053653568) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388643) (lf 7231952430489609371686) (lf 12282388643) (lf 12282388643)) (lf 12618104419007622332438) (lf 3162443)) (node (node (lf 837755303000948874) (lf 117655798054998) (lf 837755303000948874) (lf 837755303000948874)) (lf 1414164371814629402) (lf 61029808136231) (lf 83572212367384))) (node (node (node (lf 319495) (lf 85769960554524) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 1103473179177041956) (lf 1368103) (lf 1368103)) (lf 56630687948871) (lf 2007229)) (node (node (lf 3288473613) (lf 963869284357554228) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 5534689831825006821388) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 7449731143) (lf 3178785)) (node (node (lf 84023517546408279848181766) (lf 117654455763008) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857885867424759956) (lf 8781541992974418231352) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1753300) (lf 3473749)) (node (node (lf 88521223348365) (lf 128650914381926) (lf 88521223348365) (lf 88521223348365)) (lf 12685107357) (lf 1071986469458493610) (lf 6845628427))) (node (node (node (lf 106507) (lf 810742495222071340) (lf 106507) (lf 106507)) (node (lf 1450151) (lf 1103512761730449446) (lf 1450151) (lf 1450151)) (lf 1477224663142137864) (lf 1040505)) (node (node (lf 14027071633) (lf 963870381587300406) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 6272613637970259607564) (lf 12819243183) (lf 12819243183)) (lf 12396576851988690042896) (lf 3178801)) (node (node (lf 18143619751945) (lf 139646433280064) (lf 18143619751945) (lf 18143619751945)) (lf 105015642841255) (lf 1810645) (lf 3506533)) (node (node (lf 6375596059) (lf 1103496267042521096) (lf 6375596059) (lf 6375596059)) (lf 105015911309487) (lf 17114718443) (lf 702645112806801432))))))
set_option maxRecDepth 524288 in
private def p26957 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e8a5d2c08b17492de60348b78815f021c05740ab810e02aa1b0c64106c10d8e3208362893b023424e427180ce09c215dc08b05750ace04582b2856b022c15a42b781160ada5b8c08b16e10ae604582b882d701940b5416f80ca05ba0b8c06502e102a604380a8814f021c05340ad810e02b20b6c06502d914de31f853686bf19041af43658c820d921aec64106b906fe04481be88db01a4236446f80d211ba5c9c641172511a621884689957012c5c44b6980ce2da216ac2d50ccd32a61868c32983f020c60f46f58dea0a7a653c065032205aa615cc2b00dd32962d8802e8d3b1a743d3870306351bee3cc86fa83d301940c7816a83cf07a433281e697f717bc16d431985d603a418c46f797f61bda18cc4170631328e3a8850088e301a42384ca197ea1c8264fc59d193b14642bd4c9b8bfe19ea392c76f0e493266072817d0de1325e1b686f08e931c9c3a446cd8f5e1b3264ac07f01be0b0c01e8092992702246464bd797ae0a82648c04b16f5323e15f86c280fb018c03e426580be099235ac4e70c31030e35a80c2991b0404645c4e701ad322602d8be498bb1cbc34c46af818631743574c878646035a642c6cf0e61320e1d9838e9903104418d4c7f8f3a1e1263ec30d0c1931ee2138c5098f3016c0c1806f000a098a5f8cbf101852f161778bc498ef04046394c758e621d063d8874098e7022c17d80d698db0ca406b459f8b3e16425f9c0cb04511cce0618bf302b51ace06186af0d661ebc3d386990e6631b42304c7180ce0bf406b4c6f88f213f2634c1fd010231a2636c00700e531ae1b786f098d3042c633c36f18493196019809698c71dbc3ca85fa98bf133c02d842718bd318602d8c5f88ee118a62ec7af0ea213fa383cc010ede1c1c18d4c5b8a0e035a62cc3070c191ae635c80c287fb19ac1fe4c5781861abc3d7869900e5315629a818d0acd314e02d817902b531462e4848a989f30a43a94c3982f230e2626c6af01852f265e482648f3b1ecc3ce862698970ba418d4c4780b6311a5e0cc290e0501de5e080769893016c03b4c47806e01ba622c17901c60ba43784c43882e0c6a5eac5a10a051bc602d8c010ede1bc4131800f000a2f52600c05b0d421b1c6004bf197e209a2391c7930e4531065fa86d08df31dbc37c4c3f80ca15240b6472d8f4e1cb239cc7270e71304660880c28d631ac40614bd98776030c5ec81b0985730ac10b4c3d98521aa214ec083053930ee34188cc9873016c07181f5042e05645fa86e2986f1d5c39386ac8d6f1adc061475b8f661d6a61ac33106992e7619883be8deb1bd45ce83128dd30cc41a5468d8d1a1ba2619c4e901ad2fa60778be8986301941bc816a97af030c5eb86f6985f1ebc37a4c2d846216fc13546ed8f4e1bb2615c6e318531e9c34e4c2782f2085a612c05d01862fcc0b04c2381861abc346c68d0dfe0c6a610c2ed06351c5e3da8716914b260433f89828d4f22943534c1f853e1bdc452cbfb062d224e4528683112530763d886a693c31a0c34389e0983716e45e6c627179a1dda60cc7b10ded2fc65f886ec980f017c6034c1781fe064c1144c1583e60714609c0c3012a304635787af0d49303e06f82c3062d2fa60438045014d1a5637486f10d1a1a5434c873717d1303635980c297d32fa40394c0b8f4e1cca604c6f10ede1cda603c23104c93016213853b08cd300e07f82288d87030c357868d0dfe0c5a348c05d01ca05f406186af0d661a3434886990d863006037800302b12ffe049831317fb1a9c5fdc7b10e012fe60468bf789c6035a5f7cbef01852fd63d386c297e71b0c5f8c7a70d652fbe35a8b9502b12fb618c8beb8d2a1c1a5f4c00708c51afe3d786be97cf017401b80e302f22f960378bc181862f0434c46d38f261b4a5f1c30508152f465e886e897c307ec0ac4bdf88320c4a5eec7af0dd11b3e3d886ce8e5f1ebc3974bdb81862f663678bd78f621ac2362c6c50f261bba5eac15900de2f4e35f8bd18f5e1a6235dc7b10d752e1e0228b86979f1a1c4534bcd8f6a1e6a5e3c08b178d2f2e34a86f08f131ecc3c44bc98de2030c34a86b6978f0c1415b4bc58462098a5e1c31301861bfc5e0c7af0d5d2efe064840a97672ecc38b4bbd847a08fc31e4bbb82ce0e4a385c7b30e152ede3208bb6977303fc1134bb7866a0d7a5dac237005d1c563da871497671ed43844bb18c7e0cdc0a0835e975f1604333479f8f3e189a5d6c5070c311d763d6875c8ecb1ed43b24bab87a60f541a182b48d2f0d3438886970ec214a2386c7ad0e192ea63078666974f00a401585b4974b0c141594ba386060ad25d0c50d0a4d2e7e1e983d7011608d418282b48aa315542a88122973b1ebc37f4b9b87ba0f5a38fc7af0e3d2e66065822288d701a42354b978e6a2e563c986c497270f6c19b835c9723033c069802e846f08dc11c863c88d301a42758468971f069c2b34b8780c603fc5c3492f89ea035a44fc89f07ba24ba5c6c9d50ca226ea5c5c4cf0a012e2607b8063170f069403e4b85833a159a3b5c7af0ed52e0e0c3811102952e0644b83dd12552dfe2728b7d80d210a42354b7b80c603ec03e4b7989ca11a25bbc5ef0c5a2dd62c483e50ccd2dce2c4866696e308ec1594b6f8f561de63d9877896db145428b802e96d70ccc1f583bc96d308ec181827096cf13e45b2c45d08f5) (q (ReplayFast.packedGroup 6 0x20c17386b69b0b36141f280a89bc3135c213846718ea122a6efc4db084e16fc2334ddd8b7e11926edc10b0e65376624e85811b1d375e04284d90e7d375607982cd0155374e1e781be9ba303f406b4dcf89e611ba6e6c2350565372e024807c9b9314646b34dc78b5616ea6e2cdb101ae02241eb4dc3894612845784d399a7211826e0c0ff01e22bda6dfc4d108ee351c2324b1985d20bb458c4dbd886a11aa6ddc033094602526dcc1fb021606c26dbc2ff080d36d662784fe98cb31943544db3987a024a6d8c08b060a035a6d7c0e500dd36b6083810b15c112fe25f85ed01551cce02e87329b57015c0174da9813e0b7a37bc2e706261bdc14e429f85ce08bc15f829e9b4f04640b84da58a8e368e278846e9b1313ac6c44da1866a0f8c1af4d9f879e367618284069b370f3c5d24d998b1202940f84d978b5216e26cac50d0a51364e3c18776983716a460d4d9182720d7a6c7c5190aed363608981be9b170c142064d89886211aa6c3c5b708af1dd43c5444f889e007422b4d8581ea02aa6c1c0511b0312cc21584509aff1c4c1a54d7d8c4616da6bdc33707ad18863ad87790b6e18842934d798a2614da6bbc6550ab535d632a83909ae71d742964d71866a0d826b7c65502ce0e426b6c2ab173535ae2c084950ae935a62c18d67837615da0a1c1430a6d31b6289857486430c846364d6587ba199a6b1c60701ad35860a283629abf04b40e54d5d878a199a6adc2ab0bb9356615583d09aaf0cc41e047fb8b5617423efc7df0d0e1fea6aac05f0e6e302c5e58c0d001609926a9c08509b61cfa6a8c08701e2035a6a7c6630cca130263fc5810af5170e63f85c29a9b01440544d4b983a1cc26a4c4631a8f31740394d4581fe322a6a1c05d0a761e7c5cb81609a831afc3524d3f85d6105c1fa4d3d85d6105c35b872507e934ee01c847508c634e662e80709a6f01140544d35823207a2699c5190ae934c608c81be9a5f17bc2644d2d8ca219da695c36b02b134a608f8337037d349e20b81f7185534962a481709a47038401f84a7012d34860df81210ae932962d98ca49a3f05cc61f4d1d8b6a18f268dc5870ccd346632986749a2f10d4219863c9a2b1ce42304bd981060bc45ec4d1387c60d725ebc08305e20eec5eb46278c4e0ef267bc36f19ed34460d382289a1f181433a4d0d845a311c685cbd104c5342619a835c9a0f134c39f4d05806611e425380711a0730f404a4d018322088267fc5e70bc133f62f2866699f7179467cc5ff0bbd31ee17782310106017c63d4cf7820e05643638bcb178933d603280d699e7036c019806e99e30bcc6064cef81aa1422676c3bb03fa06c2675c3e50bda0b82674c2ff1919339e211846099cb180406b4ce38bd6199a654c065195133862a6816d19bf00ac23846e18432025460e86e099bb0b5c22a4cdb87120e0431e492f861a24ba66cc4f10aaa11ba66bc6bd0d5133562f285e099a713c42384cd186620ef2667c4a70129085e3448216802b056c5ca8014999b13942844ccb8c2a199a664c42908a1331e0168452998b14ec0b046278e3a189a63dc6b717961be463d4cc386ce101a65accb5080d33062a4816e997f10a42384c7b84c631ec1504cbd8b0a199a65dc23704b932e66148072996f1a4c3844cb5861a19d2651c73f194532ce328867485bb04440b542d985ba198c16c4cb18ce60c342064caf86da2f143628be098f70d9c63cc3b9080d31be6148c4898d31a740374c65985201ba630c0f5097602aa629c42908a931462f482de8deb020c15f822f0de910b621686a0989b19cc20646a797a601ba217c6a7012510b65f5831685af10bc216863c85ab0b5c16a4c4583fe1cfa616c06f17a62f8238ac7150e11307e17382bf045e307a5ffc0df007a0b0c5ff4c1581fe14221cac17917c10c6615e8318871b0e3431a8394980b302423146f585ce1bd25ffc07f17fd2f2602f8bc897e3017c5f84be781ba30525eac0e318f11a5603086948f6b07d45f347b381ce31ba3d8c4d317a91ebe1758c428f5b021462847a7810a31ea3d2c2f518d11e8e0308c2c8f3f1364602479983ea314a3cbc1f518891e562688c608f2701fc632407380b601ca037c05b00dd01d602d807480e3016c03841b1810206c2131c05f04c5025e03f8096853f020c14f41b3810206ca0dac0810369118e0308462812701fc0494485810a1212230c06108c1119e030846688cb0184232426780be099a135c05f04d509a602f826882c301740b0415b80ba056a0aec05d02b9057e02e815e82b301740ac4483810a120a243c085090d12260428488812b01fc04a42a181060a82245c08509151dee3d6879e8eeb1eb43bd46d78f661b5a347c7a70d1d1af63d386bc8e7f1ebc626468b8f5e1a2a394c7af0e7d1c76394871c8e271ca438946fd8e521bf236ec7290db91dce3ba87728ed31dd43b447618eea1d823a6c7750e991cf63ba873c8db71dd436d478d8f321e323bec7990ef91a4e3da86928f0f1ed43c347838f6a1e0a393c7270f2d1dc639387708eaf1c9c3ab476f8ede1e523b6c7930ed91b963c986e48e571ec439546278f4a189a3d0c7a30c4d1e6e3d086268d271e6c31340158d260052347c68f00291a2e34580149857038c02d8c2a995b0eec0fe82f107e92f1602f8bc497c3042c02e8be097630f6c5d84ba38116) (ReplayFast.packedGroup 6 0x157a798c23b06060aea797c019037d3cb606482bb005206fa795c113029d3c967908581091a124404683dd037a0a9c3eb87f9005e3c94794c1011e4f09641714f2589963c8e02b8325864a0b8a790c581091a12c404f8f2091cf239433f88e68ff30a8c06b47f38ff219fc3f94f2185a60b340468f1f0cce18a433c8c590c313c7e1828dd3003e035a78eca530b422aaa78dc05708a52f660fe8bd897af07f45eb4ed989de3b62370c0dd0dc1396e0738e5a99030bac6404e4180fe390270cc4431c313c66076831a9b7f039c6df4bdf81d22f7a6a1c2031a8533de1008cf699330ba464c4ee5810e3b9276ac0351da93b362f48ecc9e2f03f41144e97807a3a5a78ac1ff0369389e31f8e26897f03d425f4ddd89be3772667c0e1199d3c4e17f8dd09a5708046954d0581c234123d8c0eb0f611ebe07487ae8f5b136c3d647a789ae1e9a3d1c2f30f451e7e030879e9de315fc7784edb899e3b6a6c8c3e31b213b2e0798eca9d4700ec7514e758b1239d2788c1191ca53c3e18582709b0b03d46c24dc98b0637223c9c0db0f25387e09c8e1e96e30c0c5b84f0d8bda17942f58efb1e1a032c77f80ac9e1b17b42f285eb1df6127477f801d015d3bee77d8f0701553c2e027825c9e131274289842b0a6d359e24e802d086e359c15c4b9983262e62783c01b003a3c1615a80d509393c0e33086750cf618cc1e785769e0316fc34a45a38b46086277fc6630cc23bf60dd85770c760f5a77dc0c901960ad4016849c9df313d418380d69def16fc3ef4ef589e2151c65f4ef3849a0b1a778c1bb1dbd3bbe19e838e9ddb0fa47214d499a92099a775c33707b60f4a34acd490d2938c61188e309dd3165c6c74ee780a6053a402c3ad0752201245fc4471b8d20661eb82c9173d202640488bf07562062404c3a9075a20226d9c0331b653b9603180ef125d3b8e0cb8e4a9dc308b417a82629a6f03bc69b4edf8a2615da76ec42916f13b6e21284a109053b662eb8dd8974708ec5d14ed785ea0da45f84db381b636cc0374ed5830201ba753c1831d4d34662058d19080d3b4e08c8c309da3179c2d884930bb507560ea82229b5f00d46d74ecf846609c2766c2ab05b5310662081b49d970b34764c051014d3b1e025807c9c9b16fc7264ec58d4a1ca42414ec38c7e159a760ce9d0acd3afe2c285369d7b18b4314855a9d77074405446e180761b8275cc2470b791b9e10c86e70eae140275bc1c11ba53ad62ad855e9d6707d407487329d630d9c6cf4b0580fe02145824eaf85da1cfa756c2030a76056a755c20118d53aa6291855e9d4f038c0374e838b02131a3ebc7e31d061f5a752c4bd19953a8e0e480dd01293a8635e86d09d3f007c0e983c5037d1b860e486e099af00ec06e8cd69d3b161428885369d370dbc3cb4e998d3201ba74bc2c3012d3a561b38bf09d2708b41314b6b85362daa748c0e505d21cfc3998699000601ba747c23117913a3612683511d1738042de4c0785de301a744c01108cd3a1e2f686669d0b14d422a4e838d0e1fca740c70b1bfd2dce3208b7297cf02045f34e7f8e821baa635c2f518d539f60198be49cf711d45ac4c658066319404a4cd78392335a29ec6250c3e14f273cc035020e1a9c3cc4e77892a176a73ac5ef014a132a739c22d1cb131d62138ddf18ea120a738c4270905376e0fd8dda9cdf0a4430c47e38d0a1a243f14e6d849a16f266bc09519ae04ba56ccb5515b1352600980051a9139ae2d485b696ab11dc23c8b5484c3311c34c82610e7d34ee2118d3a9cd332dc1a54e679afe365a732c26b0d8a0582731c5330ccd36661f28d989cc30f6c3334b7387c62dca72fc5830ccd39760958d949cb71a7c39a847708c2001c0384d3f83ee34fa72cc2e91791325e0be8c968d2b1a541324e5785760ad419e8e5587ba0f4a729c54d1ca3065c0b64e4f845a393617b8264997332e43a94e4b808a03bc03e4e49972211aa723c4f308d5391606580c90ce61832721c6530ced390617680df181938fe05380ab1c7b0f7c5b943fd840a0be41fe4e3b83f6042c0b04e3980ba080c35b4e3781e20744053451b8a3638d621c863c9c67061c0b64e3185de09aa717c20102c138b627785d308721272715c78d0b9538a63c387089c4f1444712c6550c79388e2228e218b5616da34bc1670caa387230ec61d0c3e1a5a70fc3b11b41387628c85751b12156a70dc4430b6d38662d485b7095312a470bc74d0efd35f638687751afa0d326c3c5ab1b0e172a70ac5ab0eee1e1c2e54e1387ca17bc05282de96bf01440574add96b62b7423a8b5e9c232b3c59f84751681383e59c8b430b922d22706c5ab0b7235fe6bf87809c170fa433b47c58f9a04b43e24cf98bca33e2704c7a11c0f1d842934e058b12131a701c5b91c031df43874dff865e0d326fec70b0dd12bfe2d585b895fb022c57e8aff038a071c5894aff95fa021c0458ae903862bfa6fdc5f11bf316ac14d85cc9bef0234044857f1be91d8e3898762963f021c0458b1e9beb144c2bd4b1f8bda0b7a588c77d0b6d2bf6043808b01122bf458f81c9162137ce28c85970af933e6046808b19f137c60118171011a022428c85490af91f6e34287da993b02340448c9c8fef1f9c34487f69bdf17fc30c4ded8ca219e26f5cbd302b137a638b83bc9bcf0904121863c9bcb18f412183d69bc7))) (q (q (ReplayFast.packedGroup 6 0x26bc32189d50dba211c44d89b5121626c44ab88e9849a16a4432ce0310a5211e4ea886512a6223447e824d065e211c387834b073e2562432c9d50d0e26cc44e824d108e1c3c4868853865e0e6c1a548478b561df42dc474b865e0e6c126834a8dbb236c321c0d1135e1b744ea874b108e190c432883d10f2212c439885d088e09342d4832f073635fc2dd46438902275436e885311d216ac433844711ae20fc12688bf0eee1e1c2e585f10cea190c328884d10d60cbc286879a91d31b7443a48538d0e216c41d874f90a61d3c42448478dba1e3e4218687108d1b762c183df0dba1e3c6b3474b8e9622ea255c4ab1c2e16ea448c447012214aa3a5c0d1135e1d2c09689d509023c84474889091db38ac38748e99702111c46b875f0a59235e3be8e209123120406889af13aa1d2c7908977090226bc4ea80d10e963c84792488186562baa388ce011c411b6e47d888b0ff209347014497825a240c448894512e60cbc32487f9012216bc38487110d261b6c24b474b89022e4446b888111d223b422380910b5212ac3a587750b6d2e46240887f90fe23ac46c8447110602444ee487f8d0e2304464887f0122111c4eec4ab1c2e38824c6c4f710f717c430c475d90f61a0c42e474f849a0cbc1cf8d7f117d1b762c183df1df910de21b8e348a5704b4255874b0e9e1d7436e852b092f357c28581ad0aed090648b839b12ed066e4c68f071df62e8c0468d6707be06ec6e481ed01aa125c5c8857703de2eac1208633029a38cc0cd89dc9e5f15dc782c62d0ccd27761c9840c93570934197834e931b00a40158f048e2b013c05440d1937a03444d588bb07ba263424089dd13aa25ec38a8f2d98763c7e342868710b11c560968f2117023c94482832f1e3e25da1b8c3710e2a37fa78fcf1f117e3c9e700834e9e4b04b43348689139a24542d7864d065e0e6c6ff870f0e121e3434985cb0a1a17c45c686749e4304b43428687120225ac19786490ff216bc38787090f1a1a4c2e5850d0be232cc4ae49dd87ba239c4ee812d10fb21f438ec6870e3927767928b6313ba1a0c790897693bb3c844ee4f258d0e19fc4a689791e43111c78f88bf1afb1dfc3c087130ec235f41a74f1f848e36a619382da9afb18942954d7381ea02a26abc7610a5926ae4d589bc96ef10e42da49ab853203444c68481135e27545bb88bb93561a1445d4b7792f62ddc5c08b1b025a30ee437868910bd2c6e58d896f122a271c197839b0ff638a41a64b1b8d122c6a5c0c94b0d12267a5bbc6870d0a25ec4b488591202250c3fd8447025a0e7c6be878a90fb21f4341885e96372c6c4bb4b6392961a0c4d24b1b8ff6111c6b9878a8b9f138c2e749e189f238624eac401139f194c33c498d8b0606ec4c640d1935e03442c08d6507ba18bc1e8848d011a100c3eb89ce93a70c3430c49cf864236a406b49cb8ca218f24e4cc35069a0cbc47b41438b0a11340a149c58f161dd471049bd9e663c8a4d7c9af13731a14343867f12e126be4d786830d1227524d7c9850d0225ba4d5c9810d1227424bdc97b13231a1434388c692f7239434488ce92eb0ea41cf890292c704941a6495b843e0532496c401125924d607f81ec925b194c33e45298f561c2c3ad834d0c4a14a2493c02f068a238e28e863c88af16ac22b8e228f1f17cc687471d8cfe21822f9c6290ccd173e277861881a3173c06885810be503460468491091a1c7405283e503721e3c15d80d105f63c9a3f9cd5717661ba222bc4570ba11e3e010823506420b8a38ec581037617ce5bb85768b9f16043f985770c66274c2f984810b9e189e31386830d1226ba313c9510d02256a2e7c2990cf219d41f485f10c4e236c2e7878f0e3a334449686891241236e461868911b5189e4d5868912ad17ce3f989d30b0215dc316850b1b1e189c49388e70b02123424882bd0cce0b2c16988e3095e11c462c85f30d121a0c4de89c9139e24d44ba89908be7258c4bd868112d225ac49e85f308ba11145b1497b92f225045c0897f12eb16ac71183310c962f324b1c9670d022572473cf3511cd249e240848d0b0215dc285862d0c66274c4934931888a2e82493c6670cf219d416985f1060a0aec01082990b9e1e2c3ae8527087a132c2838db08c4f1fcc4e985810aee363c31388a593c22292068c2bb01a200ba313c8cd0c66142c14c867907d2249c34489b91262272c31389c4924f249c4b1897512f6189e198864b0b52189a479cc3b11e5238e2658619060e115400d82ba919b233434488e293a716044c6c5770c5a3592436c39b1bfd1fe61cf8dfe8fe73c9479087f3011a12347968f1f0b0212442408f391e7612bc14c81ad1a623cc43fc8f2f1e5621b44c689c90cfe271a4c6c5ab0ba21e3c38e8d57126a19fc499486d935621b44e989c5126226344b6812d088a0fb458d4f3b9e5e11542654f39811a12347968f1f0cf23ca6328855e9e4726b4343895091c3263c343893c91771a1c4b647f99176238447185ab0ba21e3c38e83c1065a0ccc45883970ca6239a3f9c58107ba0f3c33386290cf20a9c0de83dd1e4a3c842468491011a3c8c3f987f91e5200ba791c2a7037a0f747928f210b021234248808d09961fcc3fc8f23005d3cce344868512b13c9679285811e66157c32886890d021a144c24f378cfe25e279ac6890d022342799cd311c3a) (ReplayFast.packedGroup 6 0x26541a5870f0efa386c470409d935e26dc45f833711ca22840f7809c936f26dc45d49c5849a3c9c6e349b78d0a02744a48689135e22540f7c8bf0c76161c196824d067a0f7c77881bb0af616640f7813b102a38320f7c5870a6e07bc2598f08929322fc19b897a917f027477888bf0b2e18fc1ef8513037622fc4db8655129126c6225853692930f7c0dd8948917f06ec1ef83d30c7e144c77888bf0ce226da485c25504b600ba46bc5a514d5226e32a83b31775027604e89ae899717ac265409d813a1b6c388809d91620272436c7290d491e3e34488948e9f27144eb409d8e9e027445d8f2312f616ac46b889110da1a1c44d888f12ba2404126850d0f1d21b64dd850d10d9235e1ef81bb10fd21b648a8b1b10d902763a78f3311761a14344897b0b56259428683df0376027443f894b120a111c197864f1c1102765b7862f0376160c4d883df11ae242c5cf83d710a62e8c00d8243013a00825b7c5eb1c791d3e1ef86410b062dbc285874f1176199c2f58995092e3c8a3a7cb6f0a160f7c2c186410cce17ac45d874f1e652dbe0dd8eeb066e19041ef89b70ce235a25b1c4810ff51e86327832f0f4124ee7008dc68e9f1a243a784971275219e19e88671ddd242e1ef802912152c6e327832f196d276e39e877e93af16ac2e649b79bca214a45fc583037635a445f857a8c4b18943ce49b5849a3832365c70b0d9526c62cc848d0af126ae2c381bb1be9256e126895a934b1dfc39e847e91cf06ec47349a39a2e11c24cacb8112e71a1c4a149638a1a38224abc0cb0b39235646a805103dd25261eb8d8b07a52516276849c922f1eac32c48d583d607bc07880aa9163165c6e44829875223f2408c8c7074622c2404c80911aa20a41d3893e9007205440188070746204245fc4ed0b3922b646e88c3074622b2448c891117d236e47983d08043008412282ad01ad235e044802510a5205646b881511b5239e1ef88e6921f0f4c1ea808b11e5242e0db885291e70d0c1a2802e91d3022404381ee902b0ea41cd83a71029236e46d890491cf07ac0f780f10451236e1ce882291af0e7c1d583a9102522fe48a839b12dd228e17d82b4913b0c1c33b489b8c8e1924487489388561272312c50b0c4a258c29b4891873e0ea4480488789e611c243fc33d08020f4a43cc04d014d034606888ba90ef17b46b2432386460a5a436c94512dd219e5d183d090a70f5c1e9830505691c3631c83d08b771c343ba834f10ce16ea3fccb6f0cb1190e215805508a512ae4a68091112d034606888530c8625ec43684ab0afe21dc3fc889490ef15fc34488a10ff317ac24089af172217c43fc44ab81a23bc43218c3b10da16ac429864312f6120443b894b112a024412684ab088624fa43bc86d0b56214c321897b09021a24450899f049a02442558443131d21ce1cd888690db1c44321c85313221a1c36d89af0d0a2754447896b0c862402433c43d024a14da42ec33d07fe0f42429c5ed01a2212e2bf863f1ac9211e2bf851300ae014c29b483f867a0f623c7c32f1cd11d76286874f888a388c703877e8e23271c34489768db71a1434389688c43015c22a4527888e188224bc4470337235c3af852681a303442f6819b092e275446d86db136e243444e89b311d2256236dc687111a254c4aa88fd0c870934197839f1ccd125e313819b917603442f685eb03361b6c4ea849712f6190c388887510ce213442f824d117e380442947118d0e1d3c42d46db8cc23bfc6b384ef1e05190e4ea85eb1e1a17b433186610902190c44c883f1dfe06ec0f78299024a2c6a321c5ed0a571a1c342888e892f066c06886610bd627542f684810a56190c24b86db11222e0236dcf2512ed125e0968687092e16ac44886da8c8704b479088a31132221c44a84470e2221b2295c5eb0bda21fa0cdc0d10bd617b4240819b0a561d742f5866111e6190c3c7889113461a0c4a4478f93b619fc4ec46438bda224a295c0d10bda17ac0cd88e70c861e3c295824d088e20f443e452b81a217b42f5819b0a5621dc341885a8a5714ac341867f12ed14ae068866111ce190c3c78481012214ac2208994908b1a1c4bc478f81a217ac3c7867f16c51e3e2f5878f134920f60968d7d1b8d1e3e343894c8c87034432186830cfe17b444a46438bda225c2f68bce8b97355c3bf419b8cc2066c77f41ed888e16da068c6430b0226bc2e581ed172217c406884810f1e254c4ab87f911191e3e32189af0b9607b44ea80d10f1e226c4d889b511d2242a3c7c581172217c4240878f0ff21a1c4d947f98b560934423478f8d0e22722e5c8db03db190c2c089af03da275406887f90b96211441e887310ba21e4474884a8b9716045c885f103da12043c789170b56172c3c5877512e6275c41d49738d0e275c41f491783da216c34388748ff326bc32180d1090225ec3fc88ba91db1c3c3be8d968ff316045c885f113aa1fe2442c32f0c9a1a4a3fcc12d122e23b42d585cb0f161c343ba87f9112a26ac48247f9825a1fe44eb888491db25dc4b989030b5e23b43fc4917825a1a1c48b85ab0b961e2c386877510da221c4ebc24d15fd245e4eb8241122e16bc4768dfe972319ec33a86330c5235742bb495b865e0d2a4a2c9150e9622820f6c3df03763cba04ec09d03da256c0f748478b961e2c3ba85b88dbb0cac643464381a2)) (q (ReplayFast.packedGroup 6 0xeac4bd48078c8238ac34388069c570ea4342881e97a718a431783991776019c06b81810cb6064c30c80d30c5218b44978e2a947b0e9c4ac48ff9daa041c5e9815c915f041c101815a901b19fc4b34181947a06044578349073218a4317828904fe28d41c98a5f101a0db448948af873218a4317864111be23141d1827f072622ba0c0ca3d03260602406c39f075223fa0c0c641051220340c08fad0692237c1d688c4901b190440688310752207251ecefd1e2d28de51b8a7506da28f277ec62904fe18bc1cc8d5703263bf43098f8c9dfb03f4314862d1dfa0bfc3eb80d7081a166c71586749f5b0a4c4f64a3786d60da451b4fa99f5226ea7d5c0e701ca2a22133c22d04cd3ea634489649f4f12b470b85bc8c47188c1a54c5d98ba3d3a5e6cbcd0b6d3e9617b82e915193e8e60e8ea29f4312ec2274f9f98ba01d27cec4bb1a993e6e60e809490eb1904475812d10e924360738f2e915b19047cd4829905222b4486839b12b13bf6317865f019a3bf42034f9b91be18fc4d38f99825a21aa7cbc59b1a1d327632e8c9c9f2b012c6294f938c7e314a7c8c507089d3e3e0b589cd805209c23f6c68913991f16092865d0cbe18fc32088e90f8a1fb27c6c677135d215e31f8641129e23140968856984703b461143c185360f027c5c09b05c5346e31f83e51a353e262a384689f0f18fc1c98dc91c4e05b27c2cde70569382e2f88e0a998f006c66340af809a02ba7c1c687103d3e0607b8222930b13d44c24ac780b601740308ac697ff105c1758bfe97832f046234f7f8c7e15fc33340ab808a02aa281c6890a053df62c385369a130ebc6844f7b81160c1c6194f798c8218f2603cc09180d3c0626f8f009eef0c1c15d4f7589ca11ba22dc06108b61cfa049c0330125042e085815a9ee7379c1594bc197820c4a7b8c03300e13dbe27188929edb06fc7b5c0191ed5308e1768c228def08bc15f86f68deb2bac57286f515d13dae015845282f705d40bd8aec9787020c17382bf17853da6173831a9ecf04640b64f6581ee08a27b1c01900f921c66aa846310c3003441ac013179120064008971104a082c4304801900221c410488349003084c10888009ec310ac4a24f5f89c217f27aece4b052d22ae24a8c7e9133226447d83a9115522661d1839f118110b6072842d00e5180630088989eb7133c27f4f5980ae097279ec3db06c5222e0a28da08c031a1c44545cf8b9e18042ed477d8b561df43c68f3d0b713d5e02b8e3497ef022407f8bf698af016c62b4f55806a04240e180e303663c340384f5386da2f12645c0fb00c6322a7a8c08b0606035a7a7c4d7084e11827a6c10903e606ca121c2b70566090c2ed4cc5840633127a5c0fb1af93b7e2ff85dc8fdf15fc76f47d38fde0ea43e94f4981ca01ca473c58311cd301626f822d18093d1e43b809c9e8b2d0429d8b469e8718e431883929e830cc43494f3f8a7634e23c4c7790f12365c79ec9d7048e0a6416d4d5987ba356279dc5690bb5356e2f48d5a9e670c1c6f38e569cb7134472d4f1985da3c6264cc36d19313b360ba8f32990f0f8c6434b118b062c4274bc3dd1d9939a606f8e969a7b0f6c734426180be09825f7c05d17dd13160fb8d3c8987131433084c29e730da47704f358b7e377c6048268980b16fc6028e4c9e6707d47194f2f88f200e40384d3982f2396c23b8b950f3200440018d389bb702046ed4f25808e01f2791c3e104ae0d72790c3e10ccd30ce07f8c329ac718146b14dd1891a15d24c2c3011ba12476043808d0991241e044808d0af523461c88275072d22de45b8907073e23423f3c16307251f3613b83928f831f043f383a70f9923d648e8985073623d2055c0ef0155260e5c481f0902b0a6c66848118cfe1a1c1cf89069007224440843a18742205440148b787460ea445b4829905222b23f4c67f0fd125fe4bf85af1305091613682448fd31a1c3f44f0d8d9e1a6a783c4e30a113c0e02a814c927324e44c24eff867a355a162c29b058938a671485cc9dfb022404583d69c6b023471a4efb87c604e410f81f09de3139c2ce4e258a323892775cc9f0af13a4617d82b2999f0a6c1de403f807e333a745c235057139a619b835e9c7b04640b54e35885600ba719c10702b538ae279855a9b1703cc6c54e09860a0aea478c8f11105381e0b683929c0b14ec6ed493992720fac48e4df5866a38926b3c9450af52f5e5eb8d669bcb00d4038492b92560a6c4c14dc9872636ce08e863c91e322f414d88f091c719544714d7f86720cec017433f867e35fa6c5cd8b0c3131860288c609b170324065860c9aff0d040174d7d89ce14226b4c05f1d21359e49483f31209357e0a283649abb195428e83410c79355e32a8bba996f0294702438d82ce0e32643c13906c92f5e1f783ed11f1045e08a81170c792f3e10f80d6975708c45eb4b9181360b7a414c829073e22b25b7ce8b06952c6e2d58e1a9007200c1d683a511512c460dd857a936f0b0c6d94987885211b24a4c02d08d90e8640a8803119e0e8445a493b865e26d2470c44711c1229e61b85008d07225434188a68ebf2c443af44978a1a125a470c445130d22fe20186070ced2276201889d07a1027604e88bf0db6271a45fc6850e22027604e88ba83df24ec1a5409d813a1a1c4a485ab136e22fc19e862f065a22444478b6f049a) (ReplayFast.packedGroup 6 0x18407680cb09ea13bc57c8af5010a2dec57181f90b421cfc60686df0ea2302c604847315e23b1c0d4817315da106410e4c0989a213f47a78dc30a763b1c0cb8ade96f702142688061180a3d6c39b8c0b17963034131820303fe0d9c56f8d3515c12bf6602806115d603b401b80730d321cbc5ee8afd15ce0ba41168cb904c62bec1b384f509de2be457a8dd71e9e080c0ff853915be369c5704afd980a2bac076803700e61a6439784cd0a062bec27a84ef15f22bd40428f4f0a7214ec56f81931f1e3d9c1c28ae115de07f457e4b1981ee37045608c05006e3c5a0d1c17115bd057626e8c8715f101262f8822316322b7c1498aeb009205cc0d18aed02ba158218dc3b9081d057617684df0b7e0db413486ef0de62e5439c8e8902b9012607b8ec715e2108c0248b7b06362bda024c0f71d8e2bc4111804915ca158449bc9370b7e1cdc5e58e4e96332bec11180f7031e3b1c5788efd15ee0a345bd8ae500320a4c14281e915d62b9c58c8367126e30247494efd9ede2bec07b818f1d8e3bf27b7c29315d53d6e1118f4e8ac30a1457342238a7203dc0d28cab0446158478ec5871af13c5e07380729e170bac5774efd95e2108c18d4c0588ee11cc5608cab15e10c6e602831a8adb15b443b4eeb857e0c5a76ac19719213a3e2348af29c57020c7474bb795d2367c570438180ae28140fc81f703ea07cc57c8aef15be2b84273854900ca022408c859d1b4e19c42b88381046e2eda6ccc083010a2ba457a84e31b6136061348bf117ba000474c4d7b80263932697ccb919d70a345604cb981da0bdc659c4771e01329e2578f6e990f135c2688af515ee02346454c85895e2bc22fbc5c70bed30de10281fd186e2be261ec6730b3930de2b98ae086370c6c560450395d60c6e17680ed08ee3c0457384d104f22b9401b80730d421a8c5f587570a060c6a602c2ed01da0a54142828d15da2b9c57285bf180a393c23986ed15e21c0c655831b08322b8a613ccc1035a309c0cb8ac0984f11d423b8af115ee349400c802b023a114c2578c7e97a7141c716419197a62b8c6538191023205bc57081ff17af152457c4bd383e62b840cc8e3c976f0b5c01749799c9a2bca49bc5bf0846137c233492587860f945d2491987ca026c0f846b581ae358c35a8d0e9207194c20083db0cee17fc433435d86ba2edc029814a9037206c48183ab074e252a481c8c1075a236247bc6851f051f462f683270fa11c4636d87108f1f1e3c45043f3923225e41f5893687df0fbc48183f312490fbe1f783ed11ed2eee2a585430c7924e65eb893896eb16a42e24b1381c6309a587c95910be04b4467482d8ab218f240dc82d10160ea440d4afd85d6315a4dfc0e7197226fa562c17902bd053e026814e947b014431f8d80946b01540a749bf89423d6a4a7c94f05c1269e61b84fe931701447c94977802211824afc0f5097a35f2474c11f037d1fa607d8f248fc300b422a47db828a0f8c2c388e887ab0234045808907aa0f64332863b0af51f2634387e919f21f823dfc6870fb51ef63df87bd0f7e0eb43e447bf87520eac3df4953810e022c675494f802e0094193825c921f033c04680891dd51eee043808903ce022c3dd8ac491ff17bc5ba47bb81162bf45898b0f02f21eea066c0cd080d23f60458089080220fa46bc08d01163352456c1c50431215e045808907b635ea428c79f190a3c52424c5190af9204612b8c86901b00ac28f81bf18fd1f8e01781bd121d1f4e22584911a5d1f461f0825705b51f362cb8cb286931a144ae4181830204943e9834907523b0c1cf87dd07321f443e2c68512010d263e983491d8606041cc81250cba197c31f865b0c821f144b2897712b204b44b7885f03e224fc22287d10f9a013c3f18aa91b0611540168f0b196e113a3f1c65f0cba07c4027863f12b225dc49f84450c8213e44a58d991e160a34014802d0356349422a8f1c8f9b235c52547c5830204941cc8ec3101a1f143f187dc8f8b20343e983491d8606043e288110732049432e865f0c7e21244d389bf115a262c0f88445009e1f343e1847710a210645298c5314a9214631f8a8318a62a123e6c6290c5e065c3e648498c5218bc5dd816704ee06aa408ca610832292a406c7d307361a2448a47e38c5218bc5dd816704fa06aa3eec63f0abd1f46314862f1776059c14281aa8f8b296420c8a888f8727ac20c89f28f2730f43c941818fa61f0c31f87c5030228f441741818f8a05cc1a487dd0f8606041cc86290c5e18fc320895910520e6c3e847c583021f0c3e2865b0c3204ac09687e3100f20cc34488228fc72034344885f043e1f8c403480d90de1f5c10f88079ac626ba3e8cbbb02ce09e414287d08fbb3ea43e1c7c30fa719044bd47d193da3eac4f688ff14691f0e1d4839f0692201c0b983990c5218bc31f87c3129e23f43e88bbb02ce35bc1848279050a2f4c4f68a3501b223fa3e1c3a9100e0604092865b025a1f0c40887dd0fa6215c10f86191ac62032408c3a9073e196c3eb8849043e18646b188108fbb04941d4812d0f861f741a48807073218a43178bbb1ade0c244288bd28f87197432f88e90f852146065821f01ee2144222827914ca27b45358b7d10b711dc53347dd87520e7c40383990c5218bc31f895f12061f744a98bbb1ade04b41848bd3043e216a403c641100e)))) (q (q (ReplayFast.packedGroup 6 0x2cc0158029140a0aec2ea840717c60d0447186730e622be408e888715be3cfc57940b995ce0bd457782e50592102c17b8afb09de2bd42798af3084e13d457c801f05de2ba41748aeb05ea2bbc06080bb01720414015801900460ee447983cf07862b8478a86d10daa1d2424585c710322b94116868f006e0a4c56042c985ee2bec2778af509e62bcc21384f515f2007c4a48af705de2ba41748aeb05ea2bbc06080bd017602e41728105005219a430482b505760b241dc83cf15ca2b841168f150da21b543478771006e164456085a11fe5252617b8afb09d231da398c66f0baa18f21bcc6750c62176a11fc2e509a6162c5028ed306f230c4570816f020a046c28e85390a9a153c579863d08ee08fc57a8f4f0e621cd4367876d10273c542ca83b90cd2103a11fcc3100560de40b78ed3047e2bac1fb8afb05ee09ec57343f789de174c6ec423f85da0b9c57d8ed915d108f64a48a05047a08fc5dd41e98cd22b8c0fa836701b20314575806b02f2040c1fb8aed06ee2bbc0f4841707f61c84614827510250fde0bc81f506ce1064600872507ee3ed40ac8b950d3e3fe66238e3a9f6b05e40fa8105000636b47da8c2a9fef0bc45744ff58de62f7439c869908c6001c03a4efd84fe2b9a647cda515e601840248ae300c6139c07d8efd051a184430b8ae515f62bac26f82ed01d23fd42df8c8e9feb0124571861715d603a43088afb05da137c1468ae501f601840318ff5191f2b9c7a88ae90106323a7fac04915c6185c57580e90c222bec26f828d15ca1f7c7394fdd81ce03ac7ee4ff380922b8a7f8c47319cd3fbe14a817a9fdb0a545764fe989c2136457d8fe915e93fae30b8aea9fd310c47234fe78c222bea7f2c28915c93f8e6f382ba9fc30a145604fdf81d203947eecae300922b027edc02d08d53f6615f8fd596d22ba27bdc0e5188d38ee13c8ae49c730a0c5734d1788de2bca643c4df09c2136c5798af91f122bd2621c28315d93066176829c9027311c57247c784f62bb2383cc4315d51586103815115de09cc13a8aeb15da06ac20b836b1025088e65f8af083d30bac17c8aeb15f604042748c70831f133c2128484819b0dac11682f504c61bbc3768b95181a00240ac4049831e2bcc02480cd15dd063e2b0818f15f6391c00e8b88831f1c1c577829515da0a4c5758369031e088c56f418f81ee0a34572870715de0a545768f390dda1c0c1498aeb08223c6457b84e5031e01f400e846a819b0a140f48ae68093012457d828515ce0a341498ae515d60334274875115ed1c1e71c80cc862b345c235429d84fe2baa111c20105d610446438ac101ca05f438341e9851a2b9414a8aed1e721bb4381829315d6104417a804915f607a45748307011603dc0318f7b15ee1d4406b41e9851a2b9415f8314819b03dc1468ae5045a097c0318db115d20bbc149829515d60b640f482bf04c61bac3778c19172a0a741dc8fd515e6012457d830d01ae088c0448017019a1f1c570807d02ce38ea7eac06301ee36c4574828d15ca0a4c57582ef045a0a5412f81e904c61bac60c829f1faa2bec2e48fd79b122bd271cc56109d6139427884cd00c603dc7ea8afb1ede0bdc1468ae5045a097c57a808515f22bdc0768e3915e20a540f482630dd61d0476d4e3995ca08b412f80f71d8e0a540c781e915be098c5e58e389fab0c3472384f3004e035a0f4c36701ee2b9c576836d15be07a40c78f629fa70eec0da426b840201741b78e65181a3094376800f04d53996004800b1cc93f462a38af89f9f3f1410e4fcd83ea07dc7e5cadf070a2bba7e4c2e71dd536ce08d8db297a32f440394fc799622bea7e2c17302f23f0e0b58ade9f830b9c15f8c790539068e29c853b03453efe35f8b6906ce0e141bb8adf15da05f40af4e3b9c762b7a7decaed04ea2b927ddc5c70575056e39a8737172a2f2c0ad800f04c93ee603180f901ad0fde334836707721004577841307ed3ede1dc8fb5838206fa7d9c10115ee03645788f2f1f631a643948eda9f5f07dc175873e9cb32bac103806b020605cc06c8ea7188e001457283811cb209e45734e5795c20ee40df456d861608ec2eb8e57056a15b47bb4fad81060bc46064f93978a2ba25e9c16717a62bdc26884cf15e62f562348af497a7065c56084cd02ce01945028f7515e6137426b84df15f22bd457d8bd5011a167457386530ade0e0c185863d17a6035a5eac0bf018213340b3816306ce3e4c5778f8d15c6066457684130b3a19a41fd872118521bb45ea4c7785d20bbc5758c7715d13e4e0b384cd09ba137c57c8c3d15f53e3e2188b789f1b064c61f4dab85ae36aa7c1c067140a311c0378ae5006208cc01c802f05ae2bc27b2caed06f62b7a643c1a51ec92dee03084cf010a03ac5bd8c0915f20a4c5758c4b1dfa303439f8c0b190d3bf60fa81f31df93d6e2a48f6696f703ac03084cf010a0a4c5758c4b16f630340fc81f503e62be477ecadf15c23a2608c8197187d2dee6258c0b1e9e14e43768b7b03ee07d40f98aef15be2b846d38367070a2b9c7498d35851a2b925bdcc4b00c2021426780eb0e7e2dea643cda515e6321c5bd8ae2990f30147ad4c09810a0a4c5758c4b180a2b8c07584d100c207e439f8c0898970ba42b04c09980a2b8c1498aeb01d62dee37f8295050a2bb4573841918951d4611682e909a2) (q (ReplayFast.packedGroup 6 0x16541dc8539090e0aec5748cc31789121e2e3848b110e109c579445f8ba61d121c4c66f0712103213ec07715ce09f422f8ae9099a0fd4577811915c2121c57984f109d613cc57c8af515f607fc2e48c7a890f121c57b807715ce09f422f8ae9099a0fd4577805f02322b8404080b3020a155c57d84f515f207fc06186b70da61db45e58f15178a0ee41b3840f0cd2167a2abc231099a046457080b3003239342df86f31c561ce40ff855715f2109c2768af4890f09f422f8ae9099a032c1fa8aef00ee2b9c08c8ae10166008c2728ca909ce2bcc57d8af90b7e07fc715427d823204747ee827c88bf133403b8ae702322b84059845f03fe07cc57c8ae309ea13c4273804915f62bcc57b8ac10b7e301434a445f899a01dc573805f02322b8404080b30032030c35b8c0d0d721b4c5e58c0b0e92117c57d848709d6138c5798af70b7e35ec2abc0cb0f2a2b040cb807c890f046457080810166133403b8ae700be030c36986b90e92117c57d8c0d1816032c082801900522bd424382bb07723c5457c84f109ce2bcc57b85bf084e317c2318ac1184e058c03e448795ea133404080b300be1ae43a485c7099a00ac00c848b090e109424f845315e1117e2668105005213cc27a84ef15e62be457a8f15084e18321fac07715ce017c08c8ae10102046c059810500520fa40fe845f0afa1c1436983f5099a13cc27a84ef0d722bcc57c8af50e923c5421383bb0b22122a1fac023003e035c38286d308be15f408c8ae103fa0fa403b8ae7023a046c082802b00520fdc2ac8af50aae0fd22acc02b08be15643838af30afa04645708081016607f403b8ae700be046c08e8023003e035c1fb86b90e921c1436983e9020a00a4213879107eb0fd47e98ae88f23171c245455988be15f408c8ae1010202cc0fe807715ce017c015811b023a008c00f80d707ee1ae43a487050da60fa40828029140a2be43c88af51e2a0eec57483f50baa171c31e848b084e2bcc2ac88868f232b842ab8745893a16042bb455780be171c2eb8bab15d10fde502855715f2137426c8af315ea221c1fb882c8aaf28143838af309a22bdc2ab84d715e9155e28389451c5a17fc31e85570b391c1e2aa88868e0b117c2be811915c207f403b8ae700be0204059802b01861d1457c870509a2133c5798af50aaa11a2382c02b08be046457081fd010202cc03b8ae700be15f40618023003e133406b874515f21c1457b8dc1191a1c1c571474589ba391c579457d803e008c06c8fdd01ae13a457b445f82322b840fe83e900ee2b9c08d80b3020a007c011802915f6117c06c8fdd01ae2bdc27284e709c62bcc57c8af50b7e19ac2be87910e8a3d7c3d385918b8e0fd4574457d9fba2bdc2738af9016a1b4c3b681b30b2207041078b9915c5117e57d811915c207f403b8ae700be0204059845f181a302c2be85390a9a2bcc2df883508cd15f608c8ae1010202cc0fe807715ce017c22f86b70ede00ac40e8af90afa16fc2368af28afb19ac0598f5f0b8e15f240ec07715ce0464570808103fa117c0158cd315e616fc40e8ed715d9207640e819902dd207603b8ae70b7e04645708081016607f474a457d82322b840fe83e900ee2b9c08d80b300520fd45748e2b08bf046c08c802b09c2135426f8af915ee2bcc2a88b7887eb0aec72a82b480ef046408e801f004601dc06c8fdd01ae09f657b84e309ce15f203bc88115e6018408c8ae1139a0e1457781fd06f62bb408d811d140a0e2c31e8367010202cc4a48afb00ee2bdc26886b70e4a0fd4208841315d62b8c139827d180a2b94560803718ad0fd60fe80b3005232b41fa8ae9077217547bb407782322b844e68367070a2bbc1bd8aed11022bcc4a48afb00c207f40b18169010202cc00f8023186613a457180d7082603ec56081831042207422f845d00ed252603081fd010202cc00f80230052137c35b80c30e4a2fac3b6892715ee252406b8dc102022b8c5758bdf082634fc15e8cad07720acc574494995ee137c0fe80b309ce2be433583fb0d121642493c2851582238e13f8502910304644e6811d02d200ac234847109e215f2306c48b01730ee47dd40b385ca00a405c80b304e11476662816115f214e42ce40b386820d9c3068afb0a3a02e40598a0504fe2bac17382eb15d22bbc2ea8385070e0ddc31e8adf15da04845708fe102fa30b401b8e3a903300dc35381588e6300ac235460d983202e228ec0b90a3a306457d451d81720b9408280290a3a13a427984f509de2bdc5798af915ea09c41b3858f0c1a2b7c29d8cc5172e3d3a306c02901720b941388a05023204741c5838515de3ccc7fb458f88ee3024560451d85ca007c011802901ae147415d8ae905ce220228ec02305ca007c06b80b9005209c4306832b08023c2c57540bb9caa2e8c1ec40b985ca007c011802915ce0ba41778aeb15d202e405d8321056902ee57382ef15d20bd457780bb079e00ac011801f003223cc05c82f715f600a450285d50b1e2be461e851d124e155c091458f95ce0bbc57482f715f6175c57a85c705ea2bbc05d83cf15c20ee41748aeb004602e400f8f1315c6252457b80c1017a04142d08f150daa1d243b8848b090e163c2138dc3059314e465f8af281772b9c1748aeb00460b9405c8fb915820bd4577801f1e262b8c4a48af705de2ba417b8afb0182) (ReplayFast.packedGroup 6 0xe24579805f15be02e457d8aeb023605741b385d515ce0dbc5778cb115f214ec7ef81fb0166020402e81650d721dc435886cf020a204a0b2c05f15be1754573815d06de2bbc1b3811b01722bec1c48af309ba313457c415d95d6046c2ea8ae707122bcc02f8adf003e008c0b284cd09a2057406b8dc115821e5c571416595d605945778fdf01722bec02f8adf03f602041c48af30166041461282878a7214ec57c81b189ea30f20b2c11b1fbe02e457d85d515ce017c56f81fb01020e24579805d016600a40b286b10b3e06c43a08ae907720aec2e385d715ea109c245416587122bcc02f8adf003e008c26684d101ae2bdc07d8dc115823a6c571411b81722bec2ea8ae700be2b7c0fd80b3020a0c341838aef15d20eec08d81b481731754573805f15be07ec1c48af3016616fc26f816501722bac7ef86c506de165457740b982ca0e2457985d515ce017c56f81fb020a0bec17f8ae915de0eec1b780b90f4505961c48af30baa2b9c2df805f15be041400f80230c1a059406c8fdd0bfa035c57b836f09ce138c5778af915ea31e4428416587122bcc26f85d515ce16fc02f8adf03f6020402e80b30d6e1ae45e587390d8a0a1c57581651c9a2b04009800508ce055c5f2428780be2b7c2ea8ae70d8a0db4576838915e6137c0fd80b30102017435b8bcb0b7e0a1c7278ae48d8b0e2457984df00be2b7c0fd80b30102175457385bf17e118361c48af309be175457385bf00be2b7c0fd808101660d9c5f885fd87122bcc02f8adf020a007c01180d91fba035c57b84e709c62be46a18af48bab175414ecfdf053917560d685fd00be2b7c2ea830306120bf45748aef15d6167c1b5c36b1885175602f81ad005217522fec38915e6017c01484df15f60c2c2eac2710682048e29081228363017c56f808103f604140598bef02e6017435886cf098a06c457181c10449167e02f8adf010207ec08280b317de05cc02e86b10d9e33b41dd81c1098a0894571459585fe0c145758ae91fbe38aa2c8c36f0ab332c4577455780be2b7c00f80230aad0e26015838908d5155e674810115de31c41b78ae68aa300e44df83f78ae62bd21fac3cf15d10e2602f8adf0166041400c80cb099a13c427584e515f22bd457b8203010a3f741c4873302e601f41148ac102f22b8a1c4c02b0a7211b218dc17302f2300c571427784ee01ca13ecf4904ef0014131411d8d8a38c208dc6d10dda08c403bc36f04c5017e03b805f15f60c2c573830d15de0c1c574811b178a0da4576819900ee017c57d830b15ce046c1838ae901920c04575830d15de2f141b48aed02322b841dd8fdf05162b9437b841704522b8a08dc07700be2bec08c8ae1061a2bbc1838ae90776046c08280b981721baa02fc2770dd601dc02f8aeb05fa2b9c17d8ae9046204744bc427782322b8403b805f15d60bfc57782fb15d20eec08d810501731b3c0da405f80be0474579405f80be2b9c05c8ac100b60464570807706122bbc1818ae91fbe046c06480810166041426f86b717b22fac0e08277082e10445718d0115d909de7ef8c2081730464570807700be2b9c1848aef06062ba41dd8aef00922b8c20b8fdf0dee09dc572405f9fbe046c03b80d502322b84040802b01722be4270805f158205942358af282cb3f7c2df8e731a69017e08d805f02322b8404080b3181a302c35b8bcb023a2bcc2df8e4d17e2004c002836708ce2f9429c817302dd047603b80d519c200ac0b284708173321c02f8fdf023601dc08c8ae1010202cc01586b717960474577811b02322b8404080b300ee035401580b915e616fc5f88ed706ce2bb40cc8cc0823b03541828ae90462393405c8af2823701dc06a80c902322b84015801f004607fc0f981fd15f22b8c577892f00923c4c1848afb15822bac57380b915e632e460b8af681731554238407784fa01dc3988af280ef02e457a838915f6008c00f827d01ae03641fa8aef00ee2b9c02f811915c2020408e80b3020a00ac2df84df0aa22b8c0f980c30d6e16445f886d30ede1d141b385c70bfa19a418d81b481730e2457d8023003e09f406b80d900ee2b9c02f811915c2020405981050052136c1fb866902362bcc2df855115c607cc06186b70b2238ac369876f15f22ba478a80b90bf9154606c80491b82121e6028f011581046e13e802b08e20fdc334838915f6136c011801f04fa035c06c807715ce017c08c8ae10102046c05985390aa22be40ff80c30eda16521fbc38915f6136c011801f04fa035c06c83f515de01dc573805f02322b84040811b016604141fb8af3090e05a42a8840f15f20ee40ff8bdb1e29121e1fb8af304fa337a1fbc38915f601dc57385bf0ab10e26011801f04fa035c1fa8aef00ee2b9c08c811d023600ac50285570b3e183457a838907ee18f42ea840d15d20d9c0b48bc50dd61d04243438987ea0e24577460d8ba60e2431e459f8aae09f41fa8c7d15dd1566011801f04fa035c06c83f515de01dc573811915c202cc08284d70ab22be42c881f315c601246e08c050d2a2b022c8c08117e221c41b38c268ab3017c04081ff17e2030c1b386d3081e0ee478a45578046007c13e80d701b20fd4577807715ce017c08c8ae10102047408d80b3020a00ac0148a050cd219bc339863d15f207fc22f8af509b2030c35b86b90da61db45e587491e2a))) (q (q (ReplayFast.packedGroup 6 0x1e5c74d83670ab102ce33980bf099a167429c8c410f31017e185830d15ce3a6c577401f87122bcc05c8ae1003e137426b83f715f1007e05c8ae100be2b7c0598105003e008c08e8af902ba047c0b08afb02ca13d406b80c315ee370464980fb15c62bac56081791d65030e08f811d15f2058457d8165024205741c48af300be2b7c059810501862b8c0fa8d390e663fbc56040c3823e058457d8165023a2be4090815d01862b9c1c48af300be2b7c02e80b3003e008c0248985180a2b0457586b302f61cdc39c8bcb0d4609f40a98c4882f70e245798c05023a2be40ae80b915c23d3c1fb4161823e047457c801f01722b840b08aeb19262bdc1c48af301862b9c2df812102ba017c56f80b3023607d45718049090d05861c48af301862b9c2df811d15f2047c090815d00be2b7c059801f0046046c0fa8ae3009235145608cb915ed047e0ae80c315ce047457c80b915c2017c56f80b3020a15cc57a8085023e058457d830d15de08046334161823e02e4570811d15f215cc57a815d01862b9c1c48af300be2b7c05985bf04d6378457785c9060a2ba208fc0d502ba047457c805f15be04140588fdd1fbe2bdc575855706020bec0b08afb15d21b043a0811e82bb030c573811d15f20e24579815d1fba3f7c0908af715d603542ab830105f62bec57485bf1c6239fc08f415d87122bcc02f8adf0a72030c573811d15f202e457080b3003e008c0ae81f504022b8c577804903622b0457d817b1a8a2bdc6028f0082f703240dc822682bb030c573817b06ce0574577838915e6047457c827b01862b9c05c8ae1016638ac6cf8ae884f70d9c2df8fc682f705745778539023a2be40bd822183622bea0aec38915e6017c56f80c315ce0174059836f02ba05ec57d8165181a30a4376822108ba3b8413b8ceb15c9088605980c317e22b9a0bdc0c315ce0e2457980b30b7e2fc41c48af301863bdc573415d81862b9c1c48af302ba020c57483071dee2bea0aec0c315ce017c56f805d01663034376815d15f60c1c7c9415d87122bcc05985bf04d1030e08e8af901860c0c574830b15f6020c05982fd15d63f7c02f8adf00ba0c2457782010d721d2408fc0b915c20e2457985730f4e2bd2061c11d15f202e4570805f15be02cc08280290242030c08f8afb02ca09c41b38c2504022bbc33981bd0815047e0bd8285051e2b02061c17b07122bcc061892715f5030e02f8adf02ba05540ab817b09ee047457c812101722b8408f838915e601740598105003e008c014816509ea09c439f80c301ae1a645ca851d0ce6194c468839115ca09ec1408b19020505767f0805f15be14e408e8af9024202cc0828029044205741008aef03622bec0bd828f8712238c5794221823a2be405c815b15c105760ae8bee82f7047457c812101722b841c48af300be2b7c02e80b30056007c0118af71a8a139c57180d703ea03ec56081790ae62bd404284270d6232243a08039006e120c5788ae5093e3c6a0adc08507ed048600f802301b23f7406b84e715ed0476014811d15ce056c184812102bb0d9c1384121823a2b9c0ad830900be2b7c101838915e614ec05c8ae10242047c05981050052281414e8c25010602145748af5079e3cc413885d9070e18f20adc11d15ce0a74577815d07122bcc082805f15be056c6628bf5023a2b9c101853b01722b8408f805d016600a46128fad15d20c0c0b2827115f60e446ba86530cd61fc20aec11d1c71056e08e8ae700be0dac56f411d82b60574575838915e605ec57d85bf023a017c56f82030a7602cc08285fd1cca30920adc15b15c60574575838915e605ec57d85bf00be2b7c059836d15da0884071828e8443080c29d811a82b70574575838915e605ec57d85bf023a017c56f815b077617f41b3836f080e2bba08ec38915e6017c56f810505f60bfc5748aef06de0474662415b82f62bec0ae8aeb01722b841c48af300be2b7c08283b9036e056c17f8aef06de0ff46508cc482b7057457580fd07122bcc0bd8afb0b7e017c56f82030a7602e457080b3003e0eec7ee8af717ee2bd43cf822102e6056a1ddc38915e605ec57d85bf00be2b7c101853b0166046a0bdc15d15d6017c56f820307122bcc29d80b915c202cc08283010afa05943998c2502f605cc1b3836f15c62bbc07e8407036e08820b2c0b915c200a4041808515d2059457a417b82ba2bac180857d00be2b7c101838915e614ec05981050e6605e40bd828f851e2b020aec05f15be080c1c48af30a7602cc0828fdf02ba2b040248ae30b222bec1dd8fef0e650eee0148083010a2ba457a83bb0bae3dda2c8cfdf00be2b7c101838915e614ec059848b8b7e046a1ddc0b915c20e24579805f15be04141dc83cf15de0dbc6628ca11a7d05767ef805f15be080c1c48af30a7602e457080b30052046c2df8afb02ba020c0428ae915ea0c1c0b2c5d7037a0aea0aec05f15be02cc1018c9715da0e24579853b01722b8408f81050e6630940b9836706de2bbc1db830d080e0a2c79e411b9aaa218423340b9823602e457d85d515ce017c56f81fb01020e2457980b3020a007c01183010afa057406b8fb901fa04045608ae315ee05e42688e0517de2be41b3859082bb02e457d805f15be07ec040838915e6017405984cd09de13d427486b915ea2be457b8739084e14ec2c784608237) (ReplayFast.packedGroup 6 0x11640f4801f01a62bbc1868165032a2b7c67a808915c207fc0f98af91f1a2b8a0cac30d140a07ec10181f515c22be4571808901ae183c74f856b0ccd05960398ae70462020c2688049158211dc06182e91fbe016c00f873f181a1acc34c86ed0a723124131817302ae0582069c07315ce08c404184d100922b0423b80c305d23f7c02d801f01a61cfc60686b30d321bb429c8c4904c605cc1b7816182da2b7a069c4d100922b0423b80c300e62b9c1748fdf003e080456f80d304c61bcc5ee86991e923124003817302da14e468a40d384022b7c0398ae706ce0da40b2407381860c440248ac101a60c2c57d816115ee01cc2818af280e7058457b80d306122bbc1818ae905ca0354061804915822df4578803908f201ca0c8cda515f10586069830315d20c24577830b15f6030c0b08af31b12064457a416181a60c0c574808306122bbc1858afb05ca030c7ef80491582016c26f8161032a2bd4653842b095e171c2298c3700ae1adc57286f9053d0656069830915de0c0c574830b15f6030c0c8cfdf06221724141827915da104437a416181a60c24577830315d20b94061804915822bc401c847500e73f7c0248ac1050609e40398aed15ca1a8420882bf17d9034e03380d315ee2fe457a80d315ee019c061816115f2139c7a88ae90c222bec2e48ae91fbe307c71d416181a62bdc061801f0c222bec0b0817b03f2080c5718adf032605aa0b0c2ed1fbe0124560805b1aa61a6400f827915ca311c0b98c0315c605747e240d381a62bcc061827915ca0124560803703461a845f58fdf05063f245748b6900ce030c188804915823d440b08afd15c5034e0618fdf00922b0402d801f04f236945728af9006e134c0698afb047a0bb4138828306ce05ec5768d8915ea0214348826b17c9034e2798194819f00e413d40c39fd62bdc57582770c2e030c5798af701a62ba40458c71019e2b9a0b2c19115d9034e0698af515e62bdc77e828100922b046038c5e81a7030c0468c7115ce2bdc57980cf8c262bec17b80ce81872bcc14080c2819f01245608fdd1965030e06a80d3019e01245608291051209fc5768ae515ce00dc0b28afb1c9e1bcc5ee87390d323a9c57181a315ee32342718af915ea1e7c6ef80c315bd068e23b8f1682cb01245608037003e184427a8af715f23f746df847703460d9c0b2428184fe2b9c1408af3052b16fc147c61315f50a0613b861715ed09de0248ac105122b9401b829115da09fc5738fdd04ee13c427584f315f22bd457d82f704f62bc4214846d0a9a2b7c1018c9684f711e44df427780922b041448ae5006e09fc573829115da2df457884791e2e1a645ee8f3915de0bfc0ca426b82e6086c56f42679f8a2b8a0cac06901ae009c235416584ce00dc5e840cd85da3032031c165037d01260248ae3032a2b7c0318af71fba0a4c142828d052a2bac5738ae515da312c20c836d0d1a3a4a031cf6f0c222bec0ca8adf00922b8c07d8fef191e2be4270828d15ca07d402e80631fbe312c142829515ce2bb41b68e93019a1bb45778d99181906561358539032a2bdc146861115ca2bec0cb854d19222bcc1428af1126e2b9a0cac26b00922b8c0ca81f903e62be4570855515e62dec1fb426b803e39420cacf6f032a2bcc0cb801f043715340b641959fda01245718b7b15ea007c0ca8af100c6012c71a84d100c23f745028419032e0a340b68ae50a9e15145e18de715d106562688061189601245718fdd003e11cc2118197187e05b457c85390b4211840ca8c0b15da303420c87ce832b01840248ae3003e06540b6816b186214e41b38aef08c2105c39a8c0b0dca1c8c606821b1a7e02040e08e5683d32bcc573826b15ca08b40f48afb1972393456086ed00921c0c5718f1908323fb2135c2e900c23f74266801f1a5e2bec27784f515ea2be404284270b1e09ac35b873f181a2f2c34c8c0b08c2068c1b3827719d509ae00f81f904062b8c56f804901862b047a787370e722f2c3518c4904ee05cc08f41e985d20c442778af509ea2be42c780851fba133406a8751158200dc57e8c57036307e4571417b840608147e54165877234fa0b0caeb011609b41378aed083205747ef816115de0bac0b282b3057a2f0471d416582ba3f341b38fdf003e0ee419e8d3f0e421c946148c011f060e2c56f416195da10640ae8fcd040e0d9c7ef806b003e0e141c3837f15be06ac6008beb02c22ba43dd8f830d321a7c35f86e517c22c4c75b8ae082c310647ef8f6882bb05e40c18f64824308ac7e08ae8823f0d9c0b5411d8852391a061c01f0a7203060c9816c8173016c5b48ecf15d22b9404182f1006e2f9205ac5e905c5017e5718ac102f202d405f80c100be019c57380b915de32c41b386f0817302d405f8067016731ac573405f8166017c1808c8c8167007c0128017004e023457a84d71c922bca02fcae315822bac02f84cd01ae02e457380b315de04740f4836715c6105c560805f017e1334502859d018614e432a85191b5a2b8456286c10d8e1b3c3928beb036a32b41dc8ae906323dca08ecaef082e2b040bc80b5018215845728fd91781030e26680c30b3902ce5718ac101722b9c26686730b3a02cc061c57315ea135c2a38af281671334339859d0a72017c0bc80b5003e36b457080b307721e642078b9506fe0e1c34f8f828173)) (q (ReplayFast.packedGroup 6 0x2b0423b8ddd051d02e613f800c80e7019400680fd15c6040457b806901b20124560801f0d321534579847700e63f14624407380ca00340808af701fa2b8c034854915f216840398ae70dbe03640248ac1070a0dec0ae8fcd15de2bb4209821c80e71a64032800d01fa2b8c0808af700d214e406c8049158215342a48af315f211dc26881f9189202e40b9818305ea2bb411f8aee801b01a40d380d301861a645ee872f15d601cc57382e9009201a429c8065003e152457c84dd001a11840f480130206098c0c9811e81a7030c34c8aeb00e62b9c17480690a720124560847715ee07a42a4800d15f1030e0248ac100d2019406c801f018605ac0b9806f189200e423b8af115ee15747c840c395d601cc57380690a720d9c5eb82e900922b0403284dd017207e45718dc1180a068c13e80071a2a1bca05cc06501b20124560805b023607a457b847701a501ce57580690a72019406c80c500922b0402d801f00e605ac32a838507062bbc17580b915e6030c34c8f831a3e057457c8ae309ba05ec6e08c0501a71acc00081a2818702e45798aeb00e61c7c0248ac1003e05ac1bd8aed070a2bbc20882eb06ce019406c805b140a09e45728c3f15f213740bd8bc31bae0fec5748af50cd615b457d40b98a9a01a2039c069034e05cc03280d900922b0403986991ff101ce034816702e601cc57c8aeb185e019406480b915de09e45b4827102422b92006c4dd0e5e019406c80491582016c232846708ee00346e081b10e7d02e626e806501b203240248ac1040a02e2039c01f1a4901a603280d9018a0124560801f02e205b40b9807315d601a4573838506f60e2c1c18aef15da0bac208869d1f0501a6039806915e6007c0328049018607a40608102818701cc57582e900922b040348af3003e05c40b68bd302e60d9c03280d91a761a541348d8115e211dc0cc8bdd016e370457686991cb22b8a039c06915e6007c0b8816d17a605cc1b3806501b20124560810115ee11dc0398aef070a2b9c624869917ba0a546a4407380ca007c0b8816d02e60d9c06c8049158209fc57382f51a1a3f92034c01f02da05cc03280cb00922b040608cbf1eea040c7d98bd480cb007c0328af301a601a42788af903f2080c5718adf036a0302034c06515e6030c0398ae701a6058456f820115de01a46d88ae905d23f7c11186990d422f745f58f531dd62bb41458ae482c306d40b08af700ca2bcc061807315ce0ba40248ac1003e05c41b382230d322f74131800508d232fc57a827b15e1088e0da816115ee019457980491582059411141b581a6019457981b515be080c7e841b580ca069e2a68af281a7058457b80d300ca2bcc061807315ce0ba40248ac11fbe069c578803908f2315c0428fd6834f034c0328af3018601cc57382e900922b047ef805b0852069c606806515e6021457a84eb16f9069e0328af308d61bb40328af308da0124560805b01863f7c069807315ce0ba40328af309d62bd404286b10d9e03541188ae9034e2bbc11e8669081a2f8c1b383b9079e098c570800f036908f6061807315ce0ba47ef80491582016c069806515e613ac57a80850d721c9c2798afb0d860af406a823115d228142fc85c70a86152c7c241a7818601cc57382e91fbe0124560805b00ca2bcc2758af509e22be46eb86ff19021ebc5768ae3034e2fca118c16115ee034c0328af3018601cc57382e900922b047ef805b010608c46f18c0d0df21dbc614816515e210a46c48e4708d62bd457d80d50b92308c15085f907da31ec5774165807211e478b41618c22019457984e500d2012456080c300e62b9c7ef823d02ca36c45748b7f15e200e40b0874318521bb40378153178905860328af309ca11ac210816115ea2bec034823d02ca36c43d68ae884d707d4571423d818601cc57382e91fbe058457a808500922b0402d80d300ca2bcc5bf8f7515e200e42a68be506362b7a0b2caef0402081456f8cd915f1058603281559b122bca069c06515e6034c7f48af881a7321c57d806515e6151c6e74065803e019405f80d302ca14e40b68bd302e1019600f823d00ca0d9c0aa8adf02e205ac2a4819303622be20aac23d00ca01cc57381f506da2b8c6888aec82a70d9c00f817302a63f0a032c23d00ca2bdc0248ac101863f7c0398ae705d207a43088afb0d2a11d457882690de61c9c13581551e6a2bd42fb8ca682ab05cc00f853902aa0582135c07315ce019457b81e900922b0406182e904d22f7434c86f30e4e1ce411e8fdf0c222bec34a847515e2007c686806f15ca001c1c0846715c614e40608adf04062be4273859d0cd217ea11ec07315ce019457b81e901860ba40248ac11fbe007c06981650a7205c40b6836702e636020f4c5bf1fcd05960f484d709ba2bd40b28af883d3019457b80c300e62b9c1748fdf09163f9a0b2c06515ee139c0248ac102ca11d4642850882cb019457b80c300e62b9c174804915823f7c7808fe681a72b7c061807315ce0ba40248ac11fbe016c0698afb0b7e137c24587df17922fc439f800502ae3a62069c0650c222bda032c459018601cc57382e900922b047ef8cb903d211dc2688afb01a62ba4045830701ae019456f81650f6e065602d873f181a315c35986990dda0014624815704c50596100819515dd034e0398ae700922b040618cb915f6) (ReplayFast.packedGroup 6 0x2c640be8fbc801700041758aef05ce2ba41748ae7017a003456f806501b2032c06280491582007c5028b6906ee0dfc1c38aed134605f429c8f831f7e1a62000c0650002003c57980630002012402f80650206002c57a800f02a9002e0068adf0092136c26c800a80bf0004032810115ee003c02f8af280c7370402fc4d30321003e0068adf00ca012426884df09ba2bdc6e0800b95f6017c57c400180162b9c007800d15be01940648049158200040b9817d15da0ddc13a8407076e002619b8f3c8003003456f800904d6002405986a117d61a64397800d15be080c57c81fb15c2003c0058ae70002018c575801f00da0dfc1c3807315e601dc57280b715d208ec1e78dd31b363cc449280b4816f019406c8fc880ef01946e080c7018a0124560801f140a02e457884790846118429c8503044101ce0068adf04060642036c065001202cc34c8c2f001a2b7c0fd8ae1001e002c573800100c62bac0648d9f15d201b47678ae480db08bc7e04009801e002c5738001001a2b7c03280d900922b0402d8be5000600dc5f78ae506ce0482000c00d15be019406c80c900922b040418081016e00040048ae915c201bc1e786990d7e330c0ac400b80922b0403b8ae5045a019406c80c9001e030c34c8bdd04c60d9c0058c2f00da2bac7e08ae904ca003456f80731b3e09840fd8ae0801701dc572822d01861a645ee8263001e019406c80491582016c0a9800b0e7d030e03b8ae500922b0401b800d15be019406c80cb00de05e45718dc102ca068c0618af080ef003456f8049158201dc0be828b15d9002e041808100162ba45708eb104c501de0368aeb001e003456f806501920124560807300ee07ec10181f515c22be45718dc101661a645ee80d315e632e457d8cb10ce60d9c2058bc507e9034e032800d15be07d45718dc104062be40fd8ae10196031c06280491582007c502857101a6046c2a88af08237015c214802f046e154c65f40d380ca003456f81f515c637041018af900922b0423c8ef515e102ce032800d15be07d45718dc104062be406c804915823cbc6248af1180a3bd4579407780da2bac0068adf00ca036406580491582016c39f8c0d17ca35a434c86ed000a14e4624826508ba345a039c00d15be019406c80491582020c04080b715d22b8475886f080db003c0068adf00ca03640248ac101fa2b8c0fa86f106ce018c0418081176d018e0068adf00ca03f457181f502022bdc06c80cb00922b0402d873f17ca1a64001803918921ccc57884770591003e0068adf00ca03640248ac115de08040078aeb01fa2b8c0bc80b3001a2b7c0248ac100ca003c57580fd15c605e457780d904e62b9401b87b500de002434c86bf1a561f1a007c06501b20124560805b001a2b7c577820100e630343768bf50e7e1b7c34c80630196046c57880d315ce0dbc635827d00ee047c036800f03460b2471740d380c6012456080d3006e2b94090c23300ca032413840d380c6003456f8aef04020124560805b00ca0364039873f0d32046c578801f17ca3f140be8ae315da09d40698ae4823701245608039023501ce0318aef001a2b7c03280c700922b0400f8083010a0004004800b15d22bd40398ae5046a3d5c578811b0d321afc5ee807715ce09d4576817d1a55046e03280d900922b0400f816500de37041334073810a2bd40048063001a2b7c577806500e62b8c08d8ae706de3b843778bdd172a1a647178b190a723a3a08dc06301063f52039c04915820204570808515ea0024000800d15be080403280d9003e05e420b8d27188e070434c869f037e15cc38f86bf0dca0ee457c87991f9e16341fc4063801a2b7c577820100ca036406380491582007c1b3807315ce046c041808500122ba457a823b00c62bc47ab8ae50242370457181791031048600f808315d208ec0428af500ca031c7ab8ae501022b840048367001a2b7c065804909ee09fc08180d30d321afc7178539197e2bcc662857315f1034e03280cb01a5018e08d800900020d9c0068adf0402019406c80491582018c575810101fa2bdc571847902f237ac038406382360204570808315d200241b3800d15be080403280491582007c0908dc115c605e420b815918721b1c0e0872500c504861888367001a2b7c03280d9009213dc08181210d7e05640b9815b0d422fac18b82bd044a239c5b8415b80920594560412180922b0434c816482370d9c0068adf0402019406c80491582016c39f8c0d0d321b7c5fa811f02360594578411f801a2b7c100806501b20124560805b003e2bdc6e0810115c62bac1ca8417098a2b847db8b128237003456f820100922b0402d806501b21cfc34c83670196031c062801f140a13dc13f8aeb02061a44576837506fa02e457280d39632030e5be8af2817308cc6d54073801a2b7c577820100ca03640248ac118d60d9c0068adf15de080403280d901960124560817915c6370407e8aeb00e602e45788cbf15e611dc0ca80010016342c7a440b98072059423c8c570d32002c5ee826280e701245608065001a2b7c0bc8ae304be2bbc10080d9003e14e432a87a5072e2b8431d833d037e160c03985471c3901ce0248ac100ca37040068adf01b22bcc6bb847702b60652034c5a10b25003600680b915cd003603481a700e61cbc032800d02022bdc03485390092))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5c066476f8fae2fe23b6c7d71b551d8e3eb8f568d6b1f5c35a475f8fae1f8a3a8c7d711b51d163eb8bf68e6f1f5c6b147318fae2f3a393c7d71c691c963eb8d7e867f1f5c19f47238fae242a390c7d711e51c7e3eb8c728e1b1f5c6d847078fae3712382c7d71e250c863eb83208df31f5c6a846f78fae351237ac7d7125d035e3eb80d6805f1f5c01746f38fae2db2378c5ff1ab60aac31c863119f62e6c2b986748ddf0a2430c46ed9ece0e422fec33d080235ba131cbb30e9504863eb85eb0bfe33e424a81210bfa1b641528321175a098a36cc5eb0bfe12540908155048618c418280d28bfb1f5c06a80cb0bf91b4e2ff8c9b0cea18cc31886530aee367c18843b18ca20ec2367c2471ae1149e29389168d9718d431c83390d8f034c5d2831086f323fc31483270b2a384c11a83790d8b0aec7bb83050ced0de63eb83e511fe0c9c58f8e130c5617ac2ff8379054a316c30c46b38d6624fc344898e8d671a1c342893c833714340cd469d8fae22ac0de8d6b092a17941e781eb0bbe24bc283869581323a0a348c2ab0e1a0122346c3df1cbd19ae4c488e11325188e31e860f8fae3292306cc290e8515563eb8255121616c42aa45fd8932098a0dbc5730bb504c60db81308bf704440b645f99b6605b2211c423089117de2f584fe8bc733f404e41298252121a2eac7750db1173e2bf8d788b931344230459f87ca0b6a2cac3e5014a164e2f782e2816302c40384591828a0f8c7be863b06bd01b62f6806c8b1f11144b1458d9bd21dda2bec09109f2110c25643078bb617841838f728adb022406b456189aa308a1a7c26b025a0d3a2acc3dd07a1155e5b685368aab18f4290c5210a3e00ba2a9c3191e1a1332154c5e90b660aa42ee455187ba0aac628454386ea352c691452d81163be228ec08118890f361e688e88a0716c42d9838689ff18fc65e41e781a20c32098c13103cd13c62d8849b0bc5133601a80e302fe01ba262c3e104ae0d92259c4c701e61162245c3af1b41121e22385cb03d911662638ec9098110be2d48e1a848b0aa42d98244882f01ec14b427388ba192c33187770efe1e0c39e8273131a2d92209c3e5187510463438922881f39a45fe8c0e881b021c16c42ff88160bfc4e943f9900a0fe41d3881687fb21041d4884c87f7094c12c802e87f3201445e43f787ba0f941fac9af07e7165c32883b703090fbe1988e0c876f1464332865f0b2e1f3477483b70aea13bc6988dbd1aed0fb613f8f3105b10eee7b58388853f226446c894b073624220e2c1c5053d08fe2968763047d0d3e3b1834e876f146477488e913950ec670e85491a62363a1cec3ef07e50e562ff87cc871718d4317863b1fc50e260df857a870f04d409f802e857f07cc15f41b583e606d20bec11102f90e062bf87d286fb1244406437b8c8a2dd21bcc5e50b9d0dde26b8e70831f12840c7437589a23fc2039c5ef00e50dbe0cf8f2486d716144d84343876a204211cc2391eb10c6e06d8f708633070c7a643118bca3b7a033c0671ea10c362bf8c6c861319447cb430381ea3e72010c34300410c061a08dc885fb0bdc79a424192ea090217dc6411be90bd63de87c085e3139460a42ef81e23532170c0f11d750b260298bb4857f037445642b99c9615746c1410b83f6042a15bc7390d4601ba049c2c10125080602e82010d6d0a86028842b0966114a14fc0df085d0a7656c8b5c84ef16a413b42958852114a147c9db16cd0a1e2c18f46850317b468d427d8b32343a13dce1b0886269213bc75f174109d60d6857a84e716a42e0426b825a14b2134c0570fc20972133c8b711e9099603f805b01b639f2131c0d70b321824131866106f1098e2bc85751a4218cc31b892d0cfa367c2f142618ca6381a0f0c1e10449055e02a8e84824f082c0ab8126847f0cc41a7423d87be06ec429423b964e2c740bc8ace84670c24138423186661e72117c5970b021a5a111c4d109fd0886126821d8ef21c2c102c6230b7100de01b8637115507ae6528cd483d3134469c41b582fe3d520d8c0b30b6a2e9c00d8148834f0cc45b74195803600a40a5419180a233720c5c0e51d4e106434e4185996a19e20bec18b02d5059623a816482f7136424141659a8e3d3a0b0c05b05d22f920aec0c9080d056e0268d72824f049c1ce81850d9637fa0acc803112223920aac5e71ced054e01682b305720c1c7684121892a33ea08fc5b3006d046e0cf87e881fb17a415583dd05c1034e2ff8676819b180c67240c7889a3afa061c335076204f41b040bd866a0ec46b740b987ca07aa05bc3350762355a05ac3e104ae3422059c02b003a052203bc08d09da035a039c58100db1904790406587c63582031c6bd025d017e21e8eb8809317a415585e0806f125467f401f81ea029a007c5ef196d003607480cc801703ac6834001801a2b9c13f8049001600040328aeb02060bb47f3400d8016000403280c9003e0bdc17a82ef15f62bbc574800d15c20f3c6e9858312320adc2ff840a801b003456f800f15da0db4000806505d22bac0248ac100162b8c0bc80d9185a00dc7f2400f80020ba41488aea8017000403280fd15d60bac57782e715d20bb457d82e915ce02f40068adf00922b040058af3001e1a641438fbe801f01946e08049158203f4575800b15e611dc00082e915ce003456f80d91892) (q (ReplayFast.packedGroup 6 0x1edc2018213072a0e6434388910e2226f434285271285084e2f285ff106a39ba105c20b0ffe084c43747ff9046082c42f40d581aa09c2108c2110ffd0eee40283ba92132474484490b8c821db41b049098a2e14da47dc90911ef1a1c47d48139de2204a402cf611009238e56588e3165d23d6748829691d302ac4c147518b5217046c985b88687095c1a1875091cf239c47489b291e7365c6e389de91d3110422289a091cf110c22289988417082c104896e842320cc108882291c711d459848e1805615fc46dc49b07111c9624d88028ba719042cb87cd0a42212424d85d30e4a272a462ce1f0acd22fe4d48441133922ce2218445132d156e0c6855a916300ac22a488185760b7a438c5f708a50fd61fa808d0856172a410c821159d172e39285ca909b16142644821968211dc5a245dd8bba177c046860e8fdf015422a47c581ca31a23d3cb51169e11d456947879b9e10ea3b3c02b003a052a30fce1515fd000601a803300010fd602a805706c90a7614e83f51cf62b6a2e5c7d706bd15ee22285cb1c450fd65aa847315ad0e96289861f085615ea1a8c943088e2542098c8b1026107b61858676818f04b41a8400f8f8a22ec34383a5018e07b400786410ece0fd43bec5eb175d1d9e00781ed0bd60f6c3208bae874b003c3dd81ec82631944459400f8ece04c41d280c703da003c1fb85eb0e4e26bc78f89bd12f61b6c3e6812d1bfe0c9c2f8877d0e1d04c61d2855d018d003e1fb871b135e02942c483f70bd619441bc8309117e0c9c3128731106a384c4268131046a003a38dc5ed0116021c4a782de83db1a1c0f6462592a60c847c580d683db031c1d2871b0c4a1b6c32485ab0d0a26bc44789430aba26f40f684870a4e1ddc09283990f0e34f44918dfb0f99189638d83a50d0a1b6c4a185ab0f4e26f424381250c491e9e0a086248ecf1a1436d897b111e056449d47278d0a056238dc6490d0a056439340c78d0e031a29fc6dd0c3114961b6853e873f16ac5e640c7818e1a1436d86b3137a0da63ae895c818f1fbc1cc83a5073e2ec40a086490d661a1436d87bf12ba248c2d584c5066625ac447845d0536031c3b387850b8a0db41b48541077a162c3d3871a818f05043bc85251636142c06389428fdf192432c87ab0ef21fbc36d86b31c4626f23f7c6490cb21eac3bc839f074a050434286db0d6614947108b1b0a1610f475f89428c4b0ed426245258b56192411888811245056e0ad82e2873f0e7c32486590f5614944bd86490e4e161432c87ab0ef21b6c2d58e21087a1892393c6590f561de434286db0d662c6c4a1439f873e25ea292c72712f6192419788710ef216ac710879d0a4a26f2393c75b1d021c9a3f1c02d064e0fec2f683dd0fc51c9e4618d951189187e2898d670fdd017e02f88d087170fdc333434b8696187c32c400f9cea1c9c00743298bda0324194838b05b51896385832f0c490e963e283a511751d7e410814a874b1b6c3af8649074a196446cc7ab0ef2211671186b2902319fc4a6475f937a1a1c1d285650db6192432c87ab0ef21a1435989af1636250c2c28651108238f47744751864e17b43a843a5874a23da3a8c2db05c62da47ae402380461d42049c0db012501a6269806888bf18dc22f41e981c607a2348c3dd0d210dae28a836a82c303940b0435d866a0d72010c0250041059601c81648b5b03a47d7400b83f2002a034c1f900d1117e21c845e87ab0f543af443f887e16b42db43258d0e2302026c5ef013e0c92023c04d008e0fb414b449d900612746c688108c7719fc42286870c4e22943ae89668a2f18ec28b85150e460d82063c5850a6e0dac063843d1d720d82050c0a100b1017e02f859091a30f8c6af43398c760dac063c3390fae031c392470788061c1a1e0c333078110b6174842c8ea30f7401580190ea20a8c06b48c981a215e245bc7371a5922ce2cb81849123191444843cd879a36341af48ad9256225a0cac33903291f1634387c49123191c324891091030ed45d8471581ea1c52438c68512d121860648d7c874725d445983a31191214632386450d0e2582426c04f00a607c2420c5970afe3872303c4050c0e390a38ec5971a6512ae34384ab0e3920d6283850501ad20b6065822690432e9c08b481d8d0e3cda40ccba71ab9205e1938e969027255c22c48118fde13b4401480d8486177a402c5cf1eda1fba401c5130afe1fee1c481130af51fc631f85130c791f9e02385368fc70a9c16d47df87fe035a3ebc1470fad1bb619e8eef0dda02ea0c8c4c10322131a3e7c5130f9d1f5e09b802e8fa70d043f347cf8c7e211c65d47c782220e4a180c3011c0d030e12d80c28f7b19fc3de47c18936176a3dec68712811eee2f58b728f6f17fc2f280d3193618d431881b707a51e9e3c687a684eb120413a47ad84de0c3a2f1c2810c7e161c2f147a796c60c323d2c6510b2e19e22f1c3df0bc51e8e3bb878713ad1e7e14d87fa8f2f3c241c443b18b2e0ec23cac0c9044d166e2cd80d68eeb1dd43c8c79109461284583479196ae129c5854775961a2d842528b58828b05142454771892a26aa0d3c24d034d06560ca8362815b03cc05645578fae155a296c7d70a5915b63eb856c8a431f5c29045038fae140a164c7d705910fee3eb83fa870f1f5c1c346dd8fae1b720f5c7d703d501de3eb8076819b) (ReplayFast.packedGroup 6 0x26bc0898065016a044c02f81451189017e08981310266091c0048147024604cc359811300ca15946c88635065a04e412d825507c616443ed858711aa0fd447481ad1b4e0c340d5858b040e087c39b867707d20024388805f0eee1dfc5c087170ee604f41df89328267051c08983e300ca0d944688132828f044c1f186410bca397a05ac3e3016a0d0a09ec4f90b4d044e4d7806502262e4c12d885704aa148469e83370c8204f40a389cb0ca2165c0ad875f06ba16d20adc65104b6095419b88570c8215540de85d2828f157c09ec06502262e4c12d8255066e0f6c42b86410afe172c09e86510a361c7209ec06502262ec42b24113822626ba09bc8e70cd5044e089865100ca0c241ca85970a320fcc33c83cd1092376421c82fb030904ce09284170d6504a620380d28227159408981410abd048e38880c311e61dfc4de876117423ea2089c1130abe144c2bf83bb0b9d044e2af8065098a159428988e11bee173c6638f6b0e4604f207ec6370b62114c29b40c39702111c4de40bd84e208cc0f640b78fda25f2032c0b706a60a2c1da80bd00ca159a05ec3af135e01b405b87b706a60d6414583b50c8202f40ca87670b6a14644e540bd8ca205f442040b7816e0ed42b340b7875e26bc3db828b076a01b432880b7067605ac42040b78a22194432083631396199429b8cc705ae16d2036c3b50ac9009e4ef89c304e639aa004c009004e02d400785e9135e0f8412b86410bfe0c9c30c8ea505c5002601380b5001e095c05b806d066e00246b681d701f901b601380b5135e003c2f483e104ae01b42ff83270fa2186417182a512be101c33d40b7804e02d400785e9135e0f8412b80b70bfe0c9c0ad8618816f009c05a800f135e0f8412b800906c618d431c80d31b3a0c42013c7ff0c82048c19a8133004e215c1ed8b931a7a2e7c12a825b022600bc05e86550a36219c3b683ff016e16042f58835098102f60998123066a009c1ed87ff1726095469e8b9f0226215c12d802f120602dc2f5809d0b02124429088130ae902de3ff8123004e240c099833507b62e4c69e8b9f035a049412380b7111621f440e867f114a12ac57f85d5039502de0998123004e1ffc69e81251206121a013c13302460cd43ff80bd018602dc0948025004e16d471341298aba222c2c286550bd60cd43208369028e04dc09487e9003e0984225851b09910986017872304da0b1a094c369026e051c1308585111619542f5833505fe00b42258129099634240538279177e0e3a17fc655066a00bc13682ff071d0da61b58368816f048c46280b70acd0da63208d7110321c8a180c01706bd02de3208123066a04cc05e80c3016e09b448540c381861592094c641028e04dc29740c3825202f44d781410266048c3ff8d7104aa161406183350ca61efc2ab42c78c2e0a5a094c1330d0a1a1c4de88bb0e220da435940bd825204cc09187ff017a222c40e867f0d0e229425588ad12fe253444b89411c36110c3c089dd0dfa120416388030d9d04a63ff8123017a04a4130c88b0a6504a609186410ffe0cd4099812904c209e409187ff066a04cc09480bd111635c409b89168253048c3ff80bd0266190419a81411ae2194c12a8926817b04cc09183010916048c1db8133060202f443e881d0cfe1a1c313897f129a04a441240bd816e09bc05e448b89160494243c81d0cfe1a1c313897f090e25321dbc301026618ec3de435d886a156a180c13302461acc180848b024a105a180c1230abe1ffc19a83b704f2355c320813310320fcc1ae42778d0a1a1c4de871112ba0d4413b896a84c3194c1308ba706010ede1db81230ffe35c409281330f7a2074313857b114902f620580bc876f048c68487ff066a344c1db855e882f22ec4de857b0e2104ce09989ae86bf009c1adc4551239090e48888d683d700bc24d81ea84271774045860f0f8200ba099c5e502460cd43ff86411206194c67c813304aa096c305839504f21f4c2b2413399f21ffc09183350c8235c40998567028e04dc37941339ae217fc30389030bca030c09985dd16e2105c1214123801e084c00786c70a2e1ffc12a89af0bfe190436c812306b633f41af831119f618c42b4867486bf17fc2f286ef1b9a2e940648d7d1935048e4d786d9072a1b2c2ff85e50dde096c67c835f0cca0f8c369866302de048c2b98cfb10c2090a363c517135e003c2f285ff0ffe2e4c36583611a261b1c0a381370bba2dc42f285ff19f2051c09b860f0bb617745c9872509321f5c15786dd01ae186407d82968d8f003c1ca85628a2f26bc0078cf90ffe1b1c2af8bb10282145c3658d9106be0d84332853704b633e436c8f6b0cc51b1e4d78395001d105e67c84990dba105c06b413d972617942ff86c706c204f40cf81330bba2dc447a46c78c6a18e4363490b86fa16d471248db8ca61014137838e8cc7095429088db0e45182e307802f086e176c2f0860b056514be3328663124a16d4017863d0a5e24722abc5170aae3de45d3890a924f37dc3f885cf174e1db2492c663089610dc426801f1a9d245e32985330fe2200c130826d16ed1bce329860f0c7a3e1c13686f2922318dc48347ff875e003c3dbc9af076a0e542b245338afe0ec2293c6490a4d084e1ed864119fa084c69e8533135e0e542af421387b60a2c004864119fa14cc4d7885707b6))) (q (q (ReplayFast.packedGroup 6 0x61c1b5805906f2028c19f826d0b6a1fc20c3c399015e02842f689af10960c9c32981870b9e3dac2bf851304fa1e5a0c3c6070ca6034c2ff81231a322ee464581ab0b9e0eb41c28f1b06710096012802e815f02841cc80af135e194c2c2863f0012338c1f3833d0802034c7778391067609b42da818d06d5050e43c884c815f028404d8399015e26ba09dc37f052d02be004813b015e194c0a18653067a10047218391030e06240a341438d662e04221897b0a2615fc092863f07ce0d943fd849d117610dc19689c50f1d04ee00486530c7e173c663813b067a100416b823d0fe104ee2e78f6b0a2615fc1f38365100a0e22050c281073226bc11f8653014200243e740a182760dac050833f11b6194c2c3832502861fc406b85b500f609b41958296814304ec03c844d014108fe4d78653027618fc00483990f9e173c2898cc70ca6181c13e80d70e621b7403d81ab052e0e0c1c282d70c7a08f606985b481371efc04d4167891e203204dc009013609da0aac65308021bb204dc0090d0a1a1c1cc809b02aa15744de897b135e14ac12685fd12460cc40b38859069e08bc1a84167935e09bc18480d700f61a1434385fd124626f439886b3047a1114092823e82ab002435981730d0a1a1c32b809b12f626bc295896b12ba093432985a908ba365c3a887770be21c5c3b287831c8619d42e283e90802162c49185410a7a2e7465783bc80b3096403c80588137002413b8337013608bc4d7409b801209dc4d7833707ee002438d83270bda059c0aa865507321acc30383090d6a1894398809b00f6091c12982790206051c16f8eff1e8613dc15d85db09020bec22184a90b79055619b83f70caa00241cc80ad04a60a2413c828d04ee3bfc1c687d30aba3b9c11e8bb9105a1e5420586f90bda055444042138bda194c2ff87d30552084a1c0c481087a361a19bc00904ee157c19b8585064e17b431f8399135e1efc43b86530c0e0de4051838f05ab027c35a40a3864e194c2c2863f0bda0ce43e9825304b20b541c0802e80b3028c09f844d00b10dee2258ed109261e1a1bcc83502450ce63038653052e01ec35a4337864e00244bd83a90bda1acc34282fb12d62574221842f04e63dfa183c4011ddd09de342827685ef022c2064277866e09da0dcc1a70372029400783270aa20de44d741b980120bdc295415582460c2467c86dc828718fc2f385130ee212540a188ab1ad606e430781550cda0c1a17fc5e70b120f7c78282fe864b144c2cc8dd085ff125458841a7834e003c09089ae85ef25ec3438685049a0bda090ccf90bfe04840aa86370c621a740694049892a012434886370d39069e00481a711320bfc056824711ee0cbc3438e67128d0bfe19281a78d0e1c9c0d380ad048e1a1417bc901065e0a96733896a834f22a432483af0d6502b636d82fb00121a1c17f8173034e0e6432b897b1e3e0ce4342895d054a26bc3298f1f06ce1acc221896b1cd616a422e87770efe1e0c39e837b0b8211f423d825f05ee17c403584fb052e19d46868327015a368c295809116010ce634286b3088625ac735877f0ec209ac2ae895085ff002434381a70d0a09de19c88c6834f0bec00482a5034e26bc13b86870d0a27544bd863f0afe165c43b888f04420bfa1ddc4010ca6034a13bc1a7054a26bc4ea859704ed069e34381a70d0a22ec4b58645076e1fe471043b788861aca0d3c6870b8e0a940d383b70d0a1f244bd8331135e194c2f485ff0c0e034c1f483270d6a18644b580f50b521acc16c8e1b053216321dbc6851245069e1f381a706cb17947bf41a7834e2484461888d066209347338954834f111c3428365034e231c0968e8d0a55069e42181a710750d9645c888906ca213a152c0090e4e0bec00785e5076a1a1c34289af120217fc197896b1cce09342958327102e186427b86b31c32120467d85db054a18c409443b5801226421d7c68711961fe421742ff8f560bfa05ac5e501690eb628988e0804b00943f143a58afe0e921d5c4ef08bd011e0298046871f09e41f643698d0a0d4a1b2c12d1d190d867008e6c86bb111c2de435985da328a1a9c8b3117d0d0e044808d0af10cee19e87f086730eac40f433787520eb4407425b8b06096a137c40504de0e3217fc8510cb10bee3428972858f14cc2cb81e684c3173c1c3856484b7165c34b42578ade176a12ac5db0ade19f211ec1ab02ce157a10fc21f0b9d08ce096861d0a52196210fc0b3093907b63c98cf283371994171419583323ad20c2c09b126905f616b813882b71efc3fb4141853605020a3c6130c22040c39b41458bfe084a0a0c7a315fd04e611b8d1c80bf26b44e389d11376017c0cd41338bda1892091c5e51bdd044e6f386c4816b17fc0698c9b0c623cea036c6871201019603289130c96246a032c64d0c9e270202fc9ad088e267a004c00907b6017c320877c8013017c3dd89af00be01cc00440278bd617fc67c88350a7d0026004864100da017a004c55f0aca017c2f58065001219042c281410bee1acc484843d0db237dc19c836104aa3a2c49380270a0e1414257830d106a1cdc36e867104f20c3a013cdf70dde17c4302866d061a120436e87111b0e009a032c05f0c820194036c5eb0b020fcc333406580ca0ed42b140658a6601b202fc06500be0cdc7918b93022609540a3823c80bf) (ReplayFast.packedGroup 6 0x1e44582805d16762c0c59382370d4a1ca43b5800b031e01a417385c70cd2316459c4239807a032c5a4835104722d1c04b8b4509aa036423c8acf01f203bc07b8b3b16062c9c25382370b42229a11cc097168a135401e80d901963bd47c48547167e2d0c2388479010a1284015801d159e2e2407c80ef1ca62c9c59d8b03163a08dc176805d03ea304201ec097168a03644108b4101f203bc07b806109a211cc59d8b03164e2cfc03f82390d4a307401e8b4905da1ac400581f303ea2d1c062cb211d122c7201ec0f91676018404b8b4509a203dc59380ef160608e4352872900960a3c1ab8b47007a0ddc5a1403d81f22cec07b8b2701de2c0c03f85ad167a0b7459c803d01890dee0cb8b1c86af03e459d80ef1606012c04b8b4501ee2c9c11c828f0d5a1d5c26880d90b42140216ec5d71c8900f601e807f012e2d141738be700162c84160c573168d0a3e04b8b45093e128c5a1842b08a508e6025823709462d0c2158156846f39a4062c28d1665025e04b86111691025e07d8acf01ea2c0c01980ff164e03640628237168e0a3c708809700e204060b9823b02fe152411c4097851e2d0426f8237168e040459d82ed01f62b3c02d80f5160601fc07f8b2701b21a6404b873f03e62c82147c237168e031459f810116760bb407d8acf00b603d4581803301fe2c9c2a3828f08d22d0c26d84a517ce2c8404b8cf2846f03140808b3b05da17c407d8acf00b603d4581803300fe03fc59380d909c207e47208c0b185208dc7088c89051f03ec07f80cb02e6338411d4237959e2c9c18d8173047605fc58b85fb0a7215341478b40812f1a6c60e8699018a2cfc0808b3b05da03ec567805b01ea2c0c019807f01fe2c9c06c82370b5a1cfc59e81f5163a046404b84a50ae62d0a04bc097012a0b040e08dd3167108de26f84db168236245a140c586f62d0426f810116760bb407d8acf00b603d4581803300fe03fc59380d9018a08dc7208c29191213340b9823b047317ec58b420980fe2b3c02d873f0dfe1ac460e803316762ccc1048c88846f03fc59380f5020203ec53981f903ee07cc0fa8b47167a2c8458e8da71eb6255c2b5857119b606342008d311df6246411c8296818b03fc59380c503f207d45a381698a922c72062c37b1682137c0808b3b05da03ec567805b01ea2c0c019807f01fe2c9c06c80c514e63904358873f1852307437f8c89099a05cc11d82dd04122c5c2a2854f02d22ccc29a82370eda0d5c781415788a6055c24f8ea3162d0dee0808b3b05da03ec56780f5160600cc03f80ff164e036476e8ef50a9a2d1c11d84e103f232221b2cacf168a208423c835196fa2cfa16ecb27159e08ec0bf82dd162d0d3e41a8e82867f09342dc8e010dd10cee73f837685ff0bfc04e433982ee07b20f5c1bd03d50cde49c81b907390cb601388288627009c1d1430781ba168a17ac425094a05ec436809485ab139c06b42bb8a6a3c0a009c5ed0b3d001626f85bf1fea393400980051f3e118a041c08319e10a3e673846516b616fc59f427b853638a461a42778f56091c6fe426f800201c2136c72107b101be000806e84d7018404284d71819082607482c3192a0824189425b810e02342634259804e0e82122c235001209720ddc1bb1cbe18bc5cd423f809e361438a84bf1cbd08f626784a10f65088e2398222845f1afc397853b09ba25dc7564189803222c20c3c0c919dd060e5848ac308ea2c1a059c0b302920cfc3e341559b46373c33a4141968213745a3407d80fa3b1c3f3413f9b4611a423684330ae904f641a84c6804f009c3884135906a132a095c7170be23bb466840af8b9e26b202cc54519b5009e004802700b20bd204dc5f9174e05b2013c027013626bc2cb89d4813701641cc89af0ca610040698154804f026c0048059004e02bc09f813512f61a24411812b082e202209ac135072a26ba09ac09b0012016411e8027015e061c2d4813f0312192c286897b0d123d0441187591cb9009e02c80090732009c4d786530802178c06982c702a9009e04d800900b2061c11789af0c0e2024004823d06121b7409f897b0d1204f42f585f7004e20d41fb81350c3222542f8824d028104f641185a9103610bc4f084f904f61dfc24081830ee604f42c5830c847b0fe4494422f80b21592109c443051e10ba0c4c8df10620e9c4b24187906e25f41d388ee827f25bc41983a711c904d64668839074e2602057c82f12b20e9c46e405981361fdc02c800901360e6409a80af135e181c35985fd0612111436e81870bda0fdc117844f12f602dc5c0842f0eee1c5c09f896f1266107420d841506620ef459582990df20b7a09fc395027d061e3598445073217f404d839512f622ec71087770e2e04fc4b788a11266105440a413f91761114710877f0ec21a24135825b10bd04d602c855e815f01644de40a3809e007a050c653060d016602c80af0c7e0e640508585026a26bc43b80a31e6209e43038653064e17bc16a82d8826b157428181870a2a0dea050c399015e028402c809b135e04fc2f6884b0d66194c0048327026a049431f857f0a260e2424e8113090210dc1968b8112f622ec2218189048e3c9c479418985b2023c4ee413f826a04fc31f81870a2a26bc32980d30c460dfc1094187826a04fc1c383fb067e091202cc0af073226bc3298607064e)) (q (ReplayFast.packedGroup 6 0x11a470840f7800e024c58b80f71642071c10d8acf167e010c02c810d093e085a10dc1a50ac903de03f8007162e01640318b1d020e15cc5a3820301ee1d1417284691682050429d873301b6037c0abcacf05262cea07bc063163a15cc5a38007162e041c0498b3f00b22d1407b811988d22d0207bc47309a20386756853b0d921ce46734093800e2c5c02c82a11606086c2348b41046e2d1401d80e10392071c5938b2119562b3c410826f0d32018c58e822f0581018e08c80c0807f065c104403b968a03840038b170076002c04980630a7200fc5a080f7167e32ac763821b164e065c5a18b1d09463b346a0809481ef134407b403f81c2001c58b803b00b2151c2a68b47163a08ec08386c1183a1aec01f8095025e2cfc24f852300963322031c093168a03840038b170076018c5a084691686128c26780950d4a1ab439487570a02055c6558ef5164e16845a3415788d22d0c5a28edb167d018e5a28007162e00ec2688063167e03de253847301ed018e5a28093000e2c5c02c800b19563b1c5938197163a041c0318b4309463aa466b4063800e2c5c049800b1d8e065c58e810719562c9c025803b00b210ac0ab84550d52148c0314093968a001c58b803b00b22b3c6828b3f047a0c6c08686990d46128c36687571686023410d846916820a3c5a3857316420c640498b26851f01643d8822f164e044458e423d968a01645678d05167e03844108d891dea2d0c5a38dbb0d522fd44c3823b800e2c5c02c85390a9a22bc58e4239959e2ccc02c89b71675086e6c4821b168a08de257817484371acc21584f70a72001c58b800b1042012c15c8cab1d8e15742288b03164e065c24f8ea3163a1aa45fa8ecc836701fc0038b1700b2002c08382030e660b942b64093800e2c5c0e381090d321a6c3668c1d012606ca10bc007162e2c840e38acf00b22cfc6828b4509c63052049c007162e071c00581ff03fa2d1c59e84ed0e1a1c14049411183260442104c007162e072406e8059163a07d4104849f1d461b8435586e5042d082658e81e103d3002c6668d7d1e8907860fa8007162e072402c800b1d9a1b045fa8c1d0dc63a8c24f8d7d060e2d1a0ecc007162e12c40ef8b030d521aac60e807f01ba2fd437281e1164207647888f8f163a14e476641e181ba001c58b81c900b207cc10b82be83b315cc5a0806100162d1c0a081f903b21ac20efc007162e127c2588ea316050766172876e839f14e429d816b1ece2c720c7cb1d020e3ab20b5c53b06f5057e4868c4f0479052e7c48b4681272ce40498b3a822b07ec02c86bf0d9a1cfc5f08db905ca0fc41b383b9080e2cf2087cb4905da2cea086c31b01b6340a04bcacf00b201d201ec0eb00b231bc3a940118016127c25281870ede2d0a003c6b300222e145938567031a2c740fa819f159e038c2af8539000e2cfc02c800b14e6063c7088b4509ca151c3088617199a00f45a38b491676045427082ed1bb62c840868d29012d04362c481d91995025e56780e31dce053c1048b0280ab127c6664007800e00442af40078022002c02a8007089d01560cf8ec6800f14e40f08b4100222b3c0038b4518aa2c7402a8b85164d0156567805909762c0c2578b4302d6135c21380db160a127c02a846719e607d434c845b0d7e1ca43cc815f090a0434087864d0b5e17d42e14055959e036c0198059056d001e29c81e11682016423b8007164e025c0f48b47163a16840c68826800f01640f08b410a72396c5ca80e708ee134410d805500220674003814b0e72077c351831b1605001e24f81e116820154008805900163d3c2308b43000e360c0388b030d36073c60e8b21012a042c0e08b831639086e008818883c301540088c52839f073c113401180222d1429a8b3f0d66063e005847906de2b3a008c00b0022063c6be830c831f00440bac00b1e0d05b616181ec82d7317418d40118b0a127c291853502d600440f085f680232cfc08d8acf00b229cc59380e3002238442728ccb0c22185c5a48b3b05da159429c8547007a0fdc5a384e102da15345908ddb163905b61aa81d907920f9a0b5c535167e046c5678523033a157459380111eea3842008c0e30072016403886990d361afc395842308922d04210801109ca11c429c854d0f322c7202cc059164e05cc088c00b0451040621487ee81ef03844d3809480d3030458e405982e6002c0348acf00b22c740ba8f25162d01660348acf02e6016407b8b4500163b1c59f8f670a723c4414682931682392c5998b3b16060b0c2a140f780b202240348acf02e6002c14687e91c960a4c5998b1716062cec03f80dd03922ffc64a8b3d0d4a3c447ad8ca916822d1c0a08b4900c207e4757405980d22b3c0b9800b01ee016207cc00b00b33d8c61f8b47162e002c7638b3f00862c840e18a731b96392c5998b0301ba0bd45a1829316762ffc64a8b3d0d4a05ac0b68e5300b22d040a083ab00c214741768b4881ef01a4567817300163c92034c20702e601ac0bf823b162e044410d806b040e01a40a08b4102fe2c5c11d811101c605cc0b6853900120aec59f8e110072351c67340978a8e025c5a040cb83ee1aba005c00b0d65025e29c854903d22c72034cb2702022b3a01ec54b0629002e01e8097168a032c11c811d1b9e2cfc29c854d0a8e0d946c48b1d168e03e407780f71686) (ReplayFast.packedGroup 6 0x2b3a041c4290a9a221a040c03f007a2d142d080eb00222d0c3a98b8a80ab001c58b8107008a2cfc01f803d168a168407580111686136402c85010ea62fd47668ead0a72261c5a04045807e01a4581803d168a16840758011168613640fc8085000e2c5c02c84250942057c5678e4b008a11cc5a0819705262c7459d805d06b22d246e7823b0d921d5c5c540458012010c07584fd0ea61d5439686e50892086409688d2807f020401f80ab00222d0c0418b3f084a001c58b8043007a13640fc805901722c0c02a8b41008a09ac0448c0b18521d04241844100e23d3c03b8ace80ab00445a184d9001629cc049823b0d821d0402a8482817310942528ec51d45024e5bc801d005612fc66684bd0cce076c0df8d65014d02260558011168600f426c81f9010a018402286b0810300fc0088b4301062cfc212803d000e2c5c02c8b2106321b4436a8bf50e9205ec24f84a508822c0c0da8acf1dc62c740f4810a807f001c58b8083167e010c02c803f164204240e180b9025d011607180e902ad00fe04480ab000e2c5c0418b3f008600445a1803d09b207e40428059008a024c04080bf007e2b3c02d8c0d18522fd40388e1109ca08ec237403f807e2c0c0558011168600f426c81f9010a34dc7718be9106a2c7415e831f00ba1b0c59d40bf841a083c4a84081808a020c04988690102085442a408180b2020c04987fd0102218c055801116862cfc2128007162e010c01e84d903f202140058c0d0d621af43a0812f020e2c740cb848300aa384201fc0ab01062cfc0088b43007a13640fc8085000e2c5c06e81c9094a020401f4093800e173a022c083000e024c78e8083167e00445a18059017e14140228b03094a08240cb882a808b29cc0228d8503ba332a05fc0890156020c0088b43007a13640428007162e016400585090bd616242648ee3163a1b740838b3b0abe14e475940b99d420c6203bc03d000e073c29d816b00ed02ae30b8611021d020e0558b1d007a020c05c800b03c22c0c25d8c610a120c9c274810e817300f40558b1d0106001c58b810700222d0c26c81f9010a01643998eb301ba2cec581832718c1020e29c853b010502ae76a8093959e024c590808901c6001c58b803500222d0c01e84d903f2021402c800b19120b9406b84e916920bb430b8b3a812b153476e4093959e001c2a98b1681073b745a0403f9f461ac201ecb4700222d0c0428da51682018426b86b3007e2d140348821160600f41498b3b01062cf47728b49083e1582041c011168601fe04280578f5e16b437f403f8d662d1c0088b431b4a2d0421384d700c202140038b17001629cc2738509093e00fc708803d0c2e184459d8b4901d20bb435886b70e8230745f584851d46171c7078b03008a3a9416987af014e02745e38b3c807f2d1c273800b0a12127c0088b431b4a2d0421384d7000e2c5c25c84bb1606072475186a50e52121402b803f1d8d015e0088a730c2e184466582391c1e015c167824480d3001c58b81c9007500f60f981f50189004600880690295004601e8b0300222c9c0038b17039200ec0498b3f008601640ba849f03b22b3c708810c80d30044593803d1606001c58b81c90076138c005846904761b0460e81df0a1100f60088b2701062d1c0fc807f09622d1404184b7096a024c59f805914e601a40e0803d012a1a644868acf07162fa201ec03d0231020e01e8f89168101a60088b2701d601645a380690b420862040c05900ba016c3dc8b1d032e2b3a01ec011164e00f459081f30102020c03f84b1168a127c0498b3f011a002c05582e501ad02ae23984d100c203ac357403d8ae601fc2588b4501262cfc23984d100222c9c075849f000e2c5c02c8b4700d207e42d0821909fa070c3a9803d1642302c56781cf06e9020e246807f81062b3c0558d3700fe004400385730b0602e2041c175168a024c59f807f00222c9c0038b1700b2243434c86cd0ae60c64590407f80222c9c0ba8b4501d6024c59f8059168e07e42d080690432070469b8acf08f200f43d840698dbe025408c86df012a01a402c8093167e1b8c614890d159e302c5a38011164e001c1ba81cf02d608bc03bc0f9163901a60498b3f08e60462008c011160601a427184b1182901a65a280bf023201640498b3f00fe2b3c48686a30eae30a4073805b017e0044581800b00d22c74060819300c605bc00c8b210102020c0ff81fd168e2cf42768077080a1672041c4d101262cfc046800b181a0b9406b84ef1692020c1768b3904462cec24f8dd480d3134405f806900b2024c59f807f159e243434c86bf1852039c02d800b1d5a2d1c2b9807716420b9404081fb181901a60038b17020a041c03440bf81262cfc02c80950d322434567807f834a01fa04ac53901262cfc39786bf06ea2d042a3823b168d01fe0088e4b16050046049800701ee00440d2807f007607047c0407f834a138c7608c14802303dc29c808f00fe001c58b805900162b3c06d8011038e2c8404a84eb0862151c2a6856d168e2c74172810704061ccc2708e4716910256567853901262cfc0038b1700b22d04708826f0d321cbc35f8ce7017e0504719816880232b3c06d8007162e024c59f804300b200ec04a8e110022043204ac03b01ee001c58b8093167e010c1788547093e2d1c04a8d41047503de049821b01ee)))) (q (q (q (ReplayFast.packedGroup 6 0x1254248803b005215bc02b865f078e008431e8de70b6900860058005092a12342c085eb007600a40338ba30922120404582990c6226bc774866d0d66186428384af0042098438888bb08ae26f2033c08b0db9015e00284950b0217ac01d8029091a022c00586670c5e214c1e982ad106a26bc339853e809319047304029805215da01dc3cb0ae6199c32080d0805303443168e60800b160400585eb000a1a3433383cb078600a422c85050c2231fc31985810af219dc64f40298bd600142c08667079631fc2898633078e141c0c84005811617ac2c0849f0c5a197c31786290aea001474184c90a0a141c41a80670e3e14b4172889d1de214e45bf802914c22a345438a71150a08b419d8e4c805300a453d8a0b14f2297c1bb886d1cd100a6014803b081e284a01dc22d00761bac3808e4d181e286a01dc741183a0ddc7348a14805329bc5348a6709be31d2002c62d18fe0f3c0de85810aea2c44314862f0cbe18fc320808b00162fa40a780290a0a141c00f88350606019c38f852d003a00c444e8ef1044e14e4235800514ba294c5258a55126e2932002c46b007601245418a8d13e629c4542847502fe0012024c049153e27ec55a8aaf14f207dc0bf808509b60582024c0e900ae01244f6816514d1015e4fc8aad154e2a7453b817f09be02140fb8160809303a40248abb02ca280a024c061126e137c53d807f14e900ee5188a29143e28ac49b8a20805318b4588863f0c8231fc0de814f00162fa41e78581011617ac24f84590982032406c80f301e2026430c811d0052171c158802f084200ec024805700b613345118a2d144e28bc515847705d6021426780ca80af27fc4f989f713fa27ec04284cf00c2015a024c6990d421ca45f58489150e1ebc550403b943a27ac52b8a5914aa00d40d1860d091100a631f87e10569002e2f583dd009201cc38d832700160b8c16d809f054614b401d400b801617ac2c083dd0cce01cc38d804900520a8c168834e80530c9c31783dd0e3617ac16f8559013e1bd430c85050e0e26ba005c04907ba17ac2c08573091a002c33383dd0c5e0c9c72a83d70e1a027c283806880170124248848d0ae602342c083dd0bd600a400c834507aa0f5c38683210546027c17181350032002a024c581068601242c083dd0bd63c142ba4049809201cc068406987ba17ac16f82e309960a9c3b1405982e600fe0048258807b181c2f5803b906a1862008c02d003a0972005c8710c41001e01d8acf007e00445a18085000e2c5c02c800b167e00f429c8069168e13640388479168a153458e8107040602ac30b873301ca2cea038c069168e00f40038b1700762b3c01a803f04762e5434f809680d300f42a3803e807b00fc237800b167e00ec567803f00222d0c02c84e5168a3ec4486400b807e002c29c89868017001c58b803b159e00d401f805900162d14073803d1dea2d1c353823a807b261c01f400b807e002c666803f093e00f404a8b1c807b002c01f803d160613940088b43023a2d2426d803b159e01a40388b4680d300ec56780db000e2c5c01a8059040606cc7198b210d82071c7cd403d8976333201dc069007a2c9c0088007162e016400581a51956392c58187750986002401d880b038e04b4590882b0a26075403e4069807e00f45938007034a32ac17885671d3a086a01fc03d164e044401e8b27001600fc0d2822880ab13d43398c7c808b0f3c704403f963a2d040088b43000e2c5c02c8acf006a011401f80691e9d00fe0228055000e2c5c5678035007e2c74083801116862d0421384d700c2021402c88210c222d240388b4704063ab400a86c10d9208ac3a08739090a119c2e38e0f0bea1ccc07280db16762c0c16688a280e300f45938059001629cc6be84bb0972332c0558b0301b6376c59081d3044d011602a8acf007e2c740088b431682135c29c853b168e0114410845d1de219a430880ab06ee2d246318746808b001c58b803500222d0c5a084d700b201145a280e71b6a01c2022cb4100222d0c02c804509760ddc581874318520c6a02ac007162e2b3c01a803f00222d0c5a080591c220ddc3a18c2900e901160058d7c807f001c58b8b1d020e00445a18b4109ae00f4593805914e6127c01f8b45008a2cfc2528b03010e015470880e1168e1bdc11f832280d31cd439c8b950d4602c47194055807a2e1c5934045963a00fc5a2849f168200f459380551606011406d8007162e041c0088b4309ae021402c800b1afa07a45a3820301561cca02acb1d007e2d1401e8b2714e60c0c0f281e3199500fe24f8011168600f459384a309422c0c59f805105de0b840e08b21007e039c022ccab159d00fe27b8007162e00445a18b4109ae018401e8b27010a01646558acf104200d403881150d3100f60038b1700b2002c01e81f9007e2d1403480eb0b422c0c0228b3f00aa127c6a681c104321b8c5fa8081168201dc0c74081807e01a45818045167e015424f80510529015601f80691606015402e805b163a3b8c5674055807a00fc5a285a101d600445a184d903f20214651803f00d22c0c0228b3f007a2d142d080eb00222d0c26c81f900b2015458e808100ee020c5a482ed05e62cec59c8ecb03821b9a03bc03f00d22c0c5a080771dc6208203bc0111686109c6148c0b007e2d140758007162e01642e480771bca) (ReplayFast.packedGroup 6 0x35c2af407f8d0201fa099c8731129035e14980d7007e0a4432e863f0cb627d430b8a970d6611e423b8a911526113c6c4898b098d04be26d826481af035c317865f0c260cac4d783091a5a1c1c6db412b8d6618fc23c847715262a940c0842b0fde28aa073ca9708ee2a4a06bc27f0c5e226a063c337151d00560fa8014810b021445d80850db626f400788d90075021606383bb010a0322063c0850192021400480c70c0e33e41bc8327025e1b72064c1a70db5031e056824700761eac385802712f63c7c06389bc810b0324794812b0172179467c85ff0c0e160c13e80e701ae0214058412f8bce18240b3412d864217b41f28b910d6904ae01d87ab0ef226f445d88450db502e629580b90db5047e14581aa8193032438841158c6218d408a41198b5216bc4ec41159ab219bc6ad4111820e042a04bc621012d04161018104807b185c308803c81630c8430c40698a561e3a01dc0270cfe1a1c34289710012181c4bd8111061225a401d888f015626f40588233048e01a478f41118d0a009c343895d0c8e1962065c1d1177101260658048802b032c00a410f81960802006c0cb001904360658c888217032c7594109819635a2082c0cb0e6503fe065868a81f3032c35c40f781963032079c0cb0d1d03ae06587b480871594021856681d32c9459184751591039e1f285e90b06397c2f9862b036e19d2070c8030b9d0376126886481170fac04540d98d1200ba06ac077088a0cb2065c0cb0d0e0352068c56901a1035606586850fb1033643f856b13a9032e3f286890fe9031605c81a7018a032606081b90d0e1a144de807d0a4e2402062c2810a550306004868500cd02e64d78685007700244bd824d00ce00ec036832f1cce02e201dc00912f6093403380c10d0e3c7c01d83bb005e0cc4152403b8faa1f64004897b057a02744b6802f0b56012401d40c18382069c004897b049a009c11087ab016102e6342868712d502c601386590696186c7014077862601dc47540ab87ee02a62f68f7e808f0fdc2f6830906420b8a021c2810aba02a402380b10caa144431f8e27027205f421a80b9001206c414682250caa009c15e827905120e4c0038549008602ac35986750c220a72021c8e3165e2b2c58a8b29008610b205cc28b01530fdc02380b906c602c42f6832705b60b8c0548281058d02a632a85110c7e389c6f385b5003a0b5c1b58f7d015203d46c540b98bda0fdc05c40bf9cea185c2ca4047817e173c2ae80c501620cf40608327008d031619a834105020522060c29105160bdc1b9833d01620fdc19488b7135d02fe31f83f70a623a1a05cc63f1cc502c62f483f71efd02be2f48d1a8157200433f820b0421029e4bd86e9005d028e512866681330d844ad4097889e11540288592812b029c05483f717f5024e236846f005a0352036c06d1229023657f88cc81170cbc1b840898c0e035a043c02707f902161f281848107002c36c4081804e0a7a03fc02704cd01f617d8b8080ef009c120407581fe35f2032c89100c901ce0ca856680e318cc12a406987ca04ca033c02702b1015e092812d015d012612685ab06620a6c37487f303de1c3c38480430df61e3438b8ef3058a17342e88cd101be071c25282f909b607f4609403b8536009c61a827b02561c2201bcdf91c16333a017c411126500a624f80ac804313e42568e17085d006e00d8acd01d22b5200dc0e501c62cb2005c00b05fe001600285810bd601240058021092a00a41228011108e006a010c0050b0217ac024800b002200bc01085730ade00dc32f89af0b2e015c09c803b048a211c2af40578c6a1f3c2af40378cce18bc5cf4021805e002c01080050b0217ac0248011051209e400d84ff0a26211c3e78c7f048a0f1401b8611061e20d201bc5eb00ae19b4377401b8bd6006c31084c0805f001400585810bd6012400880d103ce23242ba862d0c66199c1e2867900ae006e2f5862101461322002c0050052006a010c5eb0b020082014c5eb0b0212541218037023e177c0f58603019a20d434a4021802e37dc1af401b800a006c014800f004100a62f58581067a00a4033871d0802181c32989cf11fa20fc7218835032215c40de8737098e13042258099005e15945de8c8280cf002c04e858100ae141428386170c22243c3ef87ad1069015e2f584c71b161162014c33d0bd6002c04e85810c5a197c483857507a2217402a883509661862010c01b001617ac2c08029098e130402880211b16116471f862d162100862f58581003600a426384c100a2012438e805708aa147c588802080af16042f5801b00521304359871d098e014421e825b009202dc1dc863f03ce13fc2898325089631fc36e8721037a0f1430c8565005e19b45de8c830e2225ec735878104e61c4c489889f0e962592014c01b000a16042f580490016141c30b861105fe26bc3e68227004237dc289803d106a31fc2018da7061e0a141418565035614d40a1401b800a16042f58049011a123424880d10ae600ec014801b04da015436e8619106a100c4d7403b81a218d41ec8671135d00a62c085eb000a012406885730052197c31783d680532ddc2c085eb009203442b7857309220234346863d067a1c842c080291dd226ba014c029089a0982014c00f00431c44359897b117626f42bd875d1f3100162f58581000a)) (q (ReplayFast.packedGroup 6 0x127c06b89f30cba197c32d8611098e10ac310809713da103c17482e713de053c4f8400380060076000800d8c7e151c2af40038d6618fc001800d06d2239a006c6b30c7e113c00080d700562a0c55280751afa1844529855f0ace03d455685390a9205cc50882ed09be28fc019818b02162a4408381a11451000e359800101ae18fc24f8003001a11e423a8ab1150a18442af8ab50a920bb4520801d14ce103c50984b101aa2abc54984db029203ac52a401d88ea03541458a92801b1acc31f800101ae00ac5418aa501ca18442af8567155a14e42a4817305da137c51f8ddb149228fc06b8a830c222ab4176849f001a2994075840f14a6032c508400d81ae2a0c3088aad05da05cc07280010c7e19040068a11009e007415e80a5062e3cac3818a29185236ba00ec04f003e38dc0eb811e801b197432d808f0ae61322001c49f01ae18fc3208003150a003425d8567142605cc0f682bd058609a4533400d81ae2a14072863f0cb6197418080010c322ac42af85670a7215240b98a41001a131c5578051099e1154016801d14f23aac0848a9f03ea1bd40788a54803b0c2c1418271004e2a4a006c63f0abe14e455880d70cb618643598001085628f409587ef0c42284c5c78a2b02ae295408186f50392050a001c63f0d6611dc24f800101ae157c2b3854902e6000c5448a43001a2adc2158a3d0c42285c0b68a6a801b1acc23b80d70cb6186431f865d00021204263805108aa00b406b8fab02e618bc0b08a7d11363aac6588aa28007002c25d80db095e18fc2b381730002157c2a481890cb61974180849f0c5a0e2409e81c105ca000c6328a148007036c0b9805b09ae0ddc3a18749185203e4679806f140e06740fa8a08800318fc00180010c5a18a400e8b7f00e5000e02e801d0002000c0a486290c7e18b4039855f0ace050429c81730342003402d80d7149e28cc50e80e50c22080c7198a5d17ea0bb427080f6801b000431f8567034205cc02e801d000600d401c80d701c607e40068a230c2228c417684e10219003600181f90c7e159c0b9855f0a720004316862900e6050402e801d00b6035c266869918521afc7198a390c22003452340358292035c314863f0c5a2a0c52980e500e6157c2b381410a7205cc0d08a3f1cf228a2001c00100ba0074314863f0c5a000c522814100e5000e0a48a5b02f207d406b8a8b0c222afc17680e50d66000c555803908ea043455984db1b122ae2001c0d715160bb431f844f095e12ec55c812f14310006000803514a22a64001805d003a1acc0fc80d71502039402d865d0cbe18fc32d8ec30abe06342a68c9d01462a4c23a8a91089e12bc24f8135106a2a5475182e51bae1a9201ac01d182e000a000c63f003a017400180cf0002113c60b80d715062aac01f8a5303f2106401a818d145100d6320807700b2009c31f8035185607040734001803a033c06b865d0c5a000454184af0ae90006001803f031a007402e8003019e009c6f88835020200d400084bb14510406172805908361f12067c0d50d65000e359800301aa1f7400e8ebd00ba000c01c80cf01ae18fc51d8a810406184454d82ed09c204040b985668203035c54080e50219000e3ee8ebd00ba035c32e865f0c7e196c0018a3b15022a444c58429089e188450787ef093e298c05182c30671000e00e805d0fba3af406784e50a72035c0808a8301ca01640138a3f0406326453b814b155a0bb4270810500060432080c01d0fba2dfc75e40cf8d66035c31f8a8b15320164067849f01aa2aac4c584290c4228640b68a6c81ab190431f80d4819f2a6431f844f02722aaa02ec7dd019e280400e8ebd0d66139429c89e7040618fc320856702e601744fa810113d6067460a89e5093e38cc3608c1d029a03544fc414d81ae27cc31f898b085218844f18e6913d904064fa86b30c7e190410381ab137a01dc222810113f101760b9820300ba035c4f98149034227ac4f28e3317ea1844501800d89c20032067c63f0ace066400e89f5007e06340c980ce81cf069c58740cf8c8201dc31f832d01ae1f0c4f2865d0cbe1acc0608445161e27e47d081f0803b00743ee8539019e279c07389f5007e06040c689e481cf033c00e89e703323b0a067cec301ae196c30c801d0fba033c29c814d0a9a06640c686b301ce0604517414d8d66035c32d8619003a1f7406785390c5218b423b8479029a04742ad8a2b03320604073414d8a9a00aa067ca431d7a1acc08e8479147d00ae5528aa908ee27e200ec7dd02a23af46c4815f005600741018abd1402033c55c402b81ae2a244f980cf150d007632d80d702a23af46c4861902be391c210801d005600b429c86b300ba05344ff8a0113fa03b4250816505ca0ba44f7828304e2059e01389f482cb134c07c87490905053631f864108f22af455b84d902c229f4084817302ee0534517416185060c2c1388027152d057e06b865b0c32054475e8e47003a00ac016811d0a722aa44fc8a831556134c101815f021229dc141830b04e2009c548415f8c7e19040b98177029a28a2076c0d71f5603b44f941598c7e21d44d9415790b629aa0a7c5d71745052e7ed8f0e829318fc5c7414381ae2a1454f8a5517fe284a0a0c63f033215342b140db81ae039406d8a0c827318fc3208077065a111c0404135952212ec50740d78c7e) (ReplayFast.packedGroup 6 0x93c12480591ef61de43ce8699087e143c07f4073817a00542858072809b017402688ba80bb2da418886310b6602f2026c0090e2202dc034824d1b2e1e04389804d00ce029a026c711016e01a412686b304f22da401d8689001e0a6c01f809308ba2cd2024c6b304f21c445b4825f016e00242f285eb0c2a22ec4bd804d049a00ec198829b009226d459b84f900cd012603a88fb00ee0204024864d011501362f68068808f0134036402d830e322a007c6b3135e0024328897b02b600b4123824d00d202ac4de844500ba22ec0238ded0cea0fa400e80b70be200ec7358d870eee120438b800f1739011e2f683f7001a0c24190804705b6257c14c80c280bb17b41fb800d0ca20c240038321008e257c091404d8d120172016c9af001225ec1ca87cd0b2e1e9445d85f1005a0fa405b803b1b2e1ddc30f871709022e740d68df2805b22ec004897b005a002c0f3804d1e5902962d4824d06620d1c32586b31b2e1e042c78713065a1ba2039c79b0ef61e3438c803680770364042401d803a0f74054401d87ba17b400e8da90012002c00e83dd048e26bc20186f111761c4403983dd0bda01f44de80c10376125c01d40738e361c4479485ed061204b4190807d05be25ec05289bd011e20f47d3807309f21aca00ec2ab00120f3c1ee85ed135e00747bf80d11be6157a061c87b0e9d03064bd804d814a20f44de40038006013205fc003023102e6001880680af000c02b40b7800602da057c00311e1017e001805e815b000c09b40a58006030a051c0030825026e0018b8c812f000c3e54095800626ea046c00311bd0216001892880ff000c4b740798006266a03bc003129501d600187ea80e7000c437406f8006233a035c0031179018600188b480bb000c482405b8006225202ac00311f10146001885e8097000c441403b800621aa010c443004100be1ee80cd0039000e00186da801f06b442440038182012c0178003015a0a0405c4003848e003c05c804b015e091c00181a700761eac3bc83b70b79003e004800f00761eac3bc870b00a1010e1d98042800700bc34388110d0e012c01780b900122304140800300aa247a001c0b90502000a02ac02f034e02b413b803a80970314042862700761eac3bc804b048e02141ae8687005e2042025c0b9005e02b4022c3e5009500be0058581017217bc022805b00aa1a140174055837200ec3d5875b0d6624c432383b50e161de43d48331186a049402a85ab1c421a4c21e850b1d7e26f202ac0551175016e343803e80ab06e401d87ab076a0154123821c80ab06e405c832705ee26e4303837880a30814046404f874a173a026c0270265012e2f68032808b0fdc00640418cc2066a01fc34912c900060008ba88073000404d40358002044a019c0011cbd00b60008286805700041644029800233f2012c0011ee5008e00088fe803f000408b401d800221da00ac00117790046000863c801b000433340078bfe19d2001c009010a0324329800b015a00042bf88770f9d0006006801d0006000406b865d0c5e197c31f865b0d66186414684e702363d2c761855f0022069414280791aae001c22a801f096207c42cb801514c60354532401f8d6618fc22a80010cb619741808003051a18ac2ed800f003e02fc04e8131081200a200fc0030cb618ac2ed800f0cba132406b861909ce000407d8be9012a007c386802900460092014c939018e035454e401f9a5a0c142cd40078002000c06b865b0c3203ec27b86b300d61974315862f0cbe19043168ed1001e02dc248843b087a001c23f81f10e761de438589af1cd634b4383807711d605644e4400d801a007631480030cea26ba00ac65b01ae197c17186b3003a005450880d5141d007606b8a8301aa2a0200ac00301ae00541768fa514fd0056161840f00521a0a001c003002300040d48ec2800f18fc7d040038cba18b4483863f0abe0004003803f032e000c75e864100ce01ec37a88b700fd000e00380d7007e00040d280c10d6603540cb802709e6000c0a58a771506294c51f841906da2412003c0010cba18fc32d86b31d86184454b8007152604746e78a911b12151c26081a515320d4c2d08a50800f2a5c76181730d66000431f80610abe065c29c8a3b000e11cc54840078002197432f863f0cb6012c2278455084210ac26380ef06de0a341428cab0146298c0038a51008208b408380148007000431f8f9480031acc001801113f2000406a89f48003000c000863f003a27ec359801113f211cc4ff855f0a92279c3088a0309be035c4f982ed0ace05cc29c8149034227ac08889e48023000c000863f031200444f38549187e05c40cc8166802318fc227800301ae27cc32d801f0976014451e861913fe1154076801100560ba417389ef13e20a0c0b38b68805727b44fe84cf01ae27cc000862b0cb600ac01689f10bc23f2402a8beb021e27da016c00b02a500ae00080d70cbe196c026852d05b5004631f805108aa035c32d844f0976186432e830103120004320828b002209e44fa809f014a0b444f780590dea28d44f889f719ee279200fc00302a218fc227849f003a27ec06b89f30c56197c32d864113c6037c00f8619140612bc76182ed09be157c4fe85db02e6103c29c89ed1bb61884145801104f227a401689f505be27bc0228a3705f9007e4f1863f089e))) (q (q (ReplayFast.packedGroup 5 0x2dc45d8711017e1acc33b85f10f121e1400780650092170200ac02f117609f400b80151126113c7b58803037e013a00ac009004e00bc38888bb04fa005c01b82470086009400a85ed007e199402082db01ea34dc01a8519007500fe0048027005e1c4445d827d002e00dc1238043004a00542f683b1001a00fc289821f006a01ec16c80f5007500fe3598711016e02b402f8e6b0d1209cc01f4043864e0bda00bc711005e17b42c0837d0086005c6fb835a8087160430385ed007a0094058809f0be2132c1c0813c80770554359802700860a7201bc03b07de25ea00dc03b00d2006c4bd40258ca609f40444023801e1c4200ac65304fa0c82009c013002a22ec67c802301060094318800701a609f436e812302ba35f2012c0830622009474882b3030e048a012c5e50bfe176c24c831101060e5467c8235004a034c05a80711e521b746638054804b0c4415785e50bfe176c01b86710ade009201bc0071e5215fc3694023802a22ec19386b3024613dc38885ff0bca02dc0118187025218c42ed8481006e38644ca4037802a22ec2f285ff064e048c0118187025218c42ed8481072a1acc38880b7006e278403c4037802a22ec01186b30e2202dc109868900ed008e011812080370934374870f0e121e3438b8331006d0056023803b0036005405b80690e22012c026800f014a00fa026c7110b5e093419885130afe16ec38c878b078209d43cf404b84c62daa00dc00912f500563598711001e02dc00d801500931174026401b8bda0134388875d1efe26f200ac0650026013401d8047001225ec38880b70b5e0ccc2c780a3064e005444287a104620e7c60d87090ed21e1421e82470b8a14941a680570096144c4de40158e2202dc2d783330b1e0f943328009064e142c00d825900ce0e6c196821300ee0df40248907002a094c130401b8a1616bc199858f0cca383412389bd003610f402ac0150ac9012e33285af024e02e44de8015009310f400dc2730b6d005629b819f03420a5a009c009016e097c5b487110b520a1413f82790d66012402e804b071e0af400982db0cca0fdc0518065012625ec00d80bd002a142c026845d0b8a1e143ce8331065e0152026c03f0d12025200dc0090d6625ec33486331e52006c22e803f0d12026a00dc6b30b5217143c287790dae1c2c2178d97087e39ac1258251087a14dc2b28125033a063400d8ac7011e07340e5803b00fa06bc61a80f300ce107407087030b4a12c418e8b528097017445d86b304f20a0c13f8285016e1c442d4800916d2097c026809700c201ac02580af0c9a0ccc0398651011a024c22e85c5166a2d2c5a68ad10f0a) (ReplayFast.packedGroup 4 0x1e30080dd11f5001622180690d1202640364001801e00440008007001a194c00483e708020cf44ea800505060ecc1cb8549007100160068653000e0cf420088fd00221844359800f004e02841c88285017600143d2813f053a018c5af81468023001c0068653004e390c20080091176006c388400f804615fc2af4007801a181c32980090bca17fc1dd8007101a0f9c2b48028801b17b4007801d001a0fdc0128f750bda003c2ff8015000e004431b82568023003c00b83bb002a001c00c8d8d0bda0074006802b004a33e401e80d30d66181c16a80f509ce30540168617004e17fc15482bd0ff6190c2ec801f002205141b9803101d22b7447181830f4e0bb40e240198bda0074006802b059e003c00a80d319f2005c0128007007a00b430b85ff0032176c2b7801106e604ea00cc5ed003a0034015800f002e009467c803d07ee0eec31b85d90712006407e855e8057003c00b85ed003a00340128cf9007a0fdc00a80070c0e0b5407a86170bfe002418882d909e218dc13c8f1b005614dc2af402b8c6e0a2c029802b1e86058c0594025802a001c67c85ff0bda048c05882cb09da33ea00ec6650bda00747bf855e803b0e540074017801e1bc400940158ca60454009400f8bda003c3298f291096004a007c5ed002a004c1ee8327003a)) (q (ReplayFast.packedGroup 2 0x2001c001008a004c0138085001201bc05b805b0e2216a419f400180020024001897a800302dc00080130016003402d807f00a201dc04886b300421c42001c0010026002c05b800d00121c442d486b3000e10bc3bf874d000a019c1cd80030afa021a002c00d0002004c0058711016e16a400380050d65) (ReplayFast.packedGroup 1 0x135e000c00480b70002004c0028711004e25ec0348689049a23b40534001800e0002001c0010006001e1ef8005013a17940194005808a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26957 : (runProg 6 (evenMask 217) (s26957,get4 s26957 0) p26957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  intro h64 h79 h84 h96 h108 h109 h112 h116 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s26957 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4750,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z722 7),Z6018,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1592,(R u120 Z2854 120)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5204,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1004 84),Z6494,(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z1871,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u71 Z370 71),(R (R Z5436 u96 96) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z6952,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2054 u56 56),Z3546⟩,⟨⟨Z560,(R (R Z5648 u96 96) u124 124),Z560,Z560⟩,Z1379,(R u126 (R u109 Z2382 109) 126),Z3783⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4833 u96 96) u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z805 u79 79) u96 96),Z6118,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,Z1659,(R u57 Z2945 57)⟩,⟨⟨Z291,(R (R Z5296 u112 112) u124 124),Z291,Z291⟩,⟨Z1049,Z6578,Z1049,Z1049⟩,Z1925,Z3357⟩,⟨⟨(R u65 Z431 65),(R Z5511 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1212 120),Z7322,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u121 (R u109 Z2128 109) 121),Z3609⟩,⟨⟨(R u108 Z588 108),(R (R Z5741 u114 114) u124 124),(R u108 Z588 108),(R u108 Z588 108)⟩,Z1400,Z2463,Z3839⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4937,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),Z6206,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1723,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z316 7),(R Z5341 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,Z6713,Z1079,Z1079⟩,Z1971,Z3424⟩,⟨⟨Z482,(R (R Z5597 u96 96) u100 100),Z482,Z482⟩,⟨(R u121 Z1277 121),Z7590,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2214 u44 44),Z3663⟩,⟨⟨Z652,(R (R Z5809 u115 115) u124 124),Z652,Z652⟩,(R (R Z1472 u30 30) u61 61),(R Z2634 u52 52),(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4990 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z6358,Z935,Z935⟩,Z1787,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z338 7),(R (R Z5397 u112 112) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1127,Z6885,Z1127,Z1127⟩,(R u7 Z1997 7),Z3470⟩,⟨⟨Z519,(R (R Z5620 u96 96) u115 115),Z519,Z519⟩,⟨Z1338,Z7754,Z1338,Z1338⟩,(R (R u108 (R Z2290 u100 100) 108) u112 112),Z3713⟩,⟨⟨Z690,(R Z5871 u124 124),Z690,Z690⟩,(R u126 Z1544 126),(R Z2770 u125 125),(R Z4456 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4787 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z770,Z6042,Z770,Z770⟩,(R (R Z1602 u79 79) u96 96),Z2865⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5222 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z6514,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R Z1896 u45 45),(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u1 Z392 1),(R Z5462 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),Z6994,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2078 u100 100) u112 112),Z3563⟩,⟨⟨Z574,(R (R Z5670 u100 100) u124 124),Z574,Z574⟩,Z1386,(R u126 Z2394 126),Z3803⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4847 u100 100) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z6138,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,(R u65 Z1689 65),(R u121 Z2949 121)⟩,⟨⟨Z295,(R Z5314 u96 96),Z295,Z295⟩,⟨Z1056,Z6610,Z1056,Z1056⟩,(R (R Z1945 u46 46) u54 54),Z3375⟩,⟨⟨Z453,(R (R Z5519 u96 96) u124 124),Z453,Z453⟩,⟨(R u120 Z1224 120),Z7434,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3620⟩,⟨⟨(R u108 Z592 108),(R (R Z5768 u112 112) u114 114),(R u108 Z592 108),(R u108 Z592 108)⟩,Z1407,(R u57 Z2509 57),Z3858⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4953 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z871,Z6262,Z871,Z871⟩,Z1734,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z5346 u96 96) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,Z6769,Z1103,Z1103⟩,Z1975,Z3430⟩,⟨⟨Z487,(R Z5604 u96 96),Z487,Z487⟩,⟨Z1302,Z7596,Z1302,Z1302⟩,(R u108 Z2222 108),Z3670⟩,⟨⟨Z663,(R (R Z5842 u112 112) u114 114),Z663,Z663⟩,Z1479,Z2735,(R Z4264 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5014 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z942 u20 20),Z6378,(R Z942 u20 20),(R Z942 u20 20)⟩,(R Z1813 u100 100),Z3211⟩,⟨⟨(R u7 Z342 7),(R Z5404 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z6889,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u71 Z2013 71),Z3498⟩,⟨⟨Z535,(R (R (R Z5632 u96 96) u112 112) u114 114),Z535,Z535⟩,Z1346,(R u109 Z2323 109),Z3722⟩,⟨⟨Z700,Z5966,Z700,Z700⟩,Z1553,(R u126 Z2807 126),(R Z4468 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4797 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z774,Z6070,Z774,Z774⟩,Z1611,(R u120 (R u116 Z2910 116) 120)⟩,⟨⟨Z267,(R (R Z5241 u96 96) u114 114),Z267,Z267⟩,⟨(R u116 (R u84 Z1014 84) 116),Z6538,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u109 Z1902 109),Z3322⟩,⟨⟨(R u65 Z415 65),(R Z5476 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,Z7056,Z1182,Z1182⟩,(R u121 Z2112 121),Z3569⟩,⟨⟨Z578,(R (R Z5692 u100 100) u112 112),Z578,Z578⟩,Z1390,(R Z2425 u45 45),Z3822⟩⟩,⟨⟨⟨Z35,(R Z4874 u124 124),Z35,Z35⟩,⟨(R u1 Z823 1),Z6166,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u65 Z1698 65),(R u121 Z2955 121)⟩,⟨⟨(R u7 Z304 7),(R Z5320 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1067,Z6634,Z1067,Z1067⟩,Z1954,Z3384⟩,⟨⟨Z467,(R Z5568 u112 112),Z467,Z467⟩,⟨(R u57 Z1242 57),Z7446,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u108 Z2173 108),Z3644⟩,⟨⟨Z620,(R Z5775 u114 114),Z620,Z620⟩,Z1423,(R u121 Z2550 121),Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4979 u96 96) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z884,Z6310,Z884,Z884⟩,(R Z1760 u100 100),(R u121 Z3056 121)⟩,⟨⟨(R u71 Z328 71),(R Z5351 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,Z6822,Z1108,Z1108⟩,(R u7 Z1984 7),Z3445⟩,⟨⟨Z493,(R (R Z5610 u96 96) u112 112),Z493,Z493⟩,⟨(R (R Z1314 u30 30) u58 58),Z7690,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2226,Z3689⟩,⟨⟨Z680,(R (R Z5848 u112 112) u124 124),Z680,Z680⟩,(R Z1495 u125 125),(R (R Z2744 u54 54) u61 61),(R Z4432 u96 96)⟩⟩,⟨⟨⟨Z163,(R Z5041 u112 112),Z163,Z163⟩,⟨(R Z969 u115 115),Z6406,(R Z969 u115 115),(R Z969 u115 115)⟩,(R Z1817 u115 115),Z3256⟩,⟨⟨(R u71 Z362 71),(R Z5413 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),Z6893,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u71 Z2021 71),Z3505⟩,⟨⟨(R Z545 u79 79),(R (R Z5637 u96 96) u112 112),(R Z545 u79 79),(R Z545 u79 79)⟩,Z1363,(R u109 Z2334 109),Z3757⟩,⟨⟨Z704,Z5982,Z704,Z704⟩,Z1564,Z2825,Z4619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4826 u96 96) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z780,Z6090,Z780,Z780⟩,Z1623,(R (R u120 Z2928 120) u128 128)⟩,⟨⟨Z286,(R Z5266 u124 124),Z286,Z286⟩,⟨Z1023,Z6558,Z1023,Z1023⟩,(R u109 Z1911 109),Z3351⟩,⟨⟨(R u65 Z424 65),(R Z5498 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1206 u56 56),Z7106,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u121 (R u109 Z2121 109) 121),Z3593⟩,⟨⟨(R u108 Z582 108),(R Z5715 u124 124),(R u108 Z582 108),(R u108 Z582 108)⟩,Z1394,(R u109 Z2441 109),Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4899 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),Z6190,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u65 Z1704 65),(R u121 Z2962 121)⟩,⟨⟨(R u7 Z309 7),(R Z5327 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1074,Z6662,Z1074,Z1074⟩,Z1961,Z3390⟩,⟨⟨Z478,(R Z5586 u124 124),Z478,Z478⟩,⟨(R u121 Z1270 121),Z7568,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2189,Z3651⟩,⟨⟨(R u109 Z632 109),(R Z5798 u112 112),(R u109 Z632 109),(R u109 Z632 109)⟩,Z1447,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3973⟩⟩,⟨⟨⟨Z87,(R (R Z4984 u96 96) u112 112),Z87,Z87⟩,⟨(R u84 Z902 84),Z6330,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1765,(R (R (R Z3095 u44 44) u52 52) u58 58)⟩,⟨⟨Z334,(R Z5371 u124 124),Z334,Z334⟩,⟨Z1123,Z6841,Z1123,Z1123⟩,(R u7 Z1992 7),Z3454⟩,⟨⟨Z514,(R (R Z5615 u96 96) u124 124),Z514,Z514⟩,⟨Z1326,Z7743,Z1326,Z1326⟩,Z2235,Z3707⟩,⟨⟨Z684,(R (R Z5858 u114 114) u124 124),Z684,Z684⟩,(R Z1499 u125 125),Z2764,(R (R Z4443 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5047 u115 115),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z6422,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z1831,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z366 71),(R Z5429 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),Z6898,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2041,Z3524⟩,⟨⟨Z551,(R (R Z5642 u96 96) u114 114),Z551,Z551⟩,Z1373,(R (R u109 Z2345 109) u125 125),Z3776⟩,⟨⟨(R u7 Z714 7),Z5998,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1577,(R Z2849 u56 56),(R Z4670 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4784,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z723 7),Z6026,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1594,(R u120 Z2855 120)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5206 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z6502,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R Z1893 u45 45),(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z386,(R (R Z5437 u96 96) u114 114),Z386,Z386⟩,⟨(R u71 Z1167 71),Z6961,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2055 u56 56),Z3547⟩,⟨⟨Z563,(R Z5649 u96 96),Z563,Z563⟩,Z1381,(R u126 (R u109 Z2384 109) 126),Z3784⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4836 u96 96) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z806 u79 79) u112 112),Z6126,(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,(R u1 Z1663 1),(R u57 Z2946 57)⟩,⟨⟨Z292,(R (R Z5301 u114 114) u124 124),Z292,Z292⟩,⟨Z1051,Z6582,Z1051,Z1051⟩,Z1928,Z3359⟩,⟨⟨Z436,(R (R Z5514 u96 96) u112 112),Z436,Z436⟩,⟨(R u120 (R u84 Z1215 84) 120),Z7354,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,Z2136,Z3610⟩,⟨⟨Z589,Z5749,Z589,Z589⟩,Z1401,(R u64 Z2464 64),Z3840⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4939 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),Z6214,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1724,Z3018⟩,⟨⟨(R u7 Z317 7),(R Z5342 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,Z6721,Z1088,Z1088⟩,Z1972,Z3425⟩,⟨⟨Z484,(R (R Z5601 u96 96) u112 112),Z484,Z484⟩,⟨(R u121 Z1279 121),Z7591,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u108 Z2217 108),Z3665⟩,⟨⟨Z653,(R Z5812 u124 124),Z653,Z653⟩,Z1475,(R Z2635 u52 52),(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4992 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z938 u20 20),Z6362,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1788,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z339 7),(R Z5399 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1128,Z6886,Z1128,Z1128⟩,(R u71 Z2007 71),Z3471⟩,⟨⟨Z522,(R Z5621 u96 96),Z522,Z522⟩,⟨Z1339,Z7802,Z1339,Z1339⟩,(R (R u108 (R Z2292 u100 100) 108) u124 124),Z3715⟩,⟨⟨Z692,Z5954,Z692,Z692⟩,(R u126 Z1545 126),(R Z2771 u125 125),(R (R Z4462 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4788,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z771,Z6050,Z771,Z771⟩,(R (R Z1603 u79 79) u96 96),Z2866⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5236 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6522,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R Z1897 u45 45),Z3317⟩,⟨⟨(R u1 Z398 1),Z5469,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),Z6995,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2083,Z3564⟩,⟨⟨Z575,(R (R Z5678 u100 100) u124 124),Z575,Z575⟩,Z1387,Z2401,Z3805⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4849,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,Z6142,Z811,Z811⟩,(R u65 Z1692 65),(R u121 Z2951 121)⟩,⟨⟨Z296,Z5316,Z296,Z296⟩,⟨Z1058,Z6618,Z1058,Z1058⟩,(R (R Z1949 u46 46) u54 54),Z3376⟩,⟨⟨Z456,(R Z5520 u96 96),Z456,Z456⟩,⟨(R u120 (R u84 Z1227 84) 120),Z7436,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,(R (R Z2161 u46 46) u58 58),Z3633⟩,⟨⟨Z593,(R Z5770 u112 112),Z593,Z593⟩,Z1410,(R u57 Z2512 57),Z3859⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4962,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z873,Z6294,Z873,Z873⟩,Z1743,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z5347 u96 96) u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1104,Z6783,Z1104,Z1104⟩,Z1976,Z3433⟩,⟨⟨Z488,(R (R Z5606 u96 96) u124 124),Z488,Z488⟩,⟨(R (R Z1310 u30 30) u58 58),Z7636,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u108 Z2223 108),Z3674⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5843 u112 112) u115 115),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1481,(R (R Z2740 u54 54) u61 61),(R Z4305 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5027 u124 124),Z141,Z141⟩,⟨Z943,Z6382,Z943,Z943⟩,(R (R Z1814 u100 100) u115 115),Z3231⟩,⟨⟨(R u7 Z343 7),(R (R Z5406 u114 114) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),Z6890,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u71 Z2016 71),Z3500⟩,⟨⟨(R Z540 u79 79),(R (R (R Z5633 u96 96) u112 112) u115 115),(R Z540 u79 79),(R Z540 u79 79)⟩,Z1347,(R u109 Z2325 109),Z3750⟩,⟨⟨Z701,Z5970,Z701,Z701⟩,Z1554,(R u126 (R u120 Z2812 120) 126),(R Z4545 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4800 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z777,Z6074,Z777,Z777⟩,Z1612,(R u120 (R u116 Z2911 116) 120)⟩,⟨⟨Z268,(R Z5243 u96 96),Z268,Z268⟩,⟨(R u116 (R u84 Z1015 84) 116),Z6542,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,Z1903,Z3323⟩,⟨⟨(R u65 Z418 65),(R Z5479 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),Z7070,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u121 (R u109 Z2115 109) 121),Z3570⟩,⟨⟨(R u108 Z579 108),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u108 Z579 108),(R u108 Z579 108)⟩,Z1391,Z2426,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4887 u112 112) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),Z6174,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u65 Z1700 65),(R u121 Z2956 121)⟩,⟨⟨(R u7 Z305 7),(R Z5321 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1070,Z6642,Z1070,Z1070⟩,Z1957,Z3385⟩,⟨⟨Z469,(R (R Z5570 u112 112) u124 124),Z469,Z469⟩,⟨(R u57 Z1248 57),Z7491,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u108 Z2175 108),Z3645⟩,⟨⟨(R Z621 u45 45),(R (R Z5777 u114 114) u124 124),(R Z621 u45 45),(R Z621 u45 45)⟩,(R u84 Z1428 84),(R u121 Z2551 121),Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4980 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),Z6318,(R u84 Z891 84),(R u84 Z891 84)⟩,(R (R Z1761 u100 100) u114 114),(R u121 Z3057 121)⟩,⟨⟨(R u71 Z329 71),(R (R Z5356 u100 100) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1110,Z6829,Z1110,Z1110⟩,(R u7 Z1986 7),Z3446⟩,⟨⟨Z499,(R (R Z5611 u96 96) u114 114),Z499,Z499⟩,⟨Z1317,Z7713,Z1317,Z1317⟩,Z2232,Z3691⟩,⟨⟨Z681,(R Z5849 u112 112),Z681,Z681⟩,(R Z1496 u125 125),Z2757,(R Z4434 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5043 u114 114),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z997 84),Z6410,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1819,Z3257⟩,⟨⟨(R u71 Z363 71),Z5414,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),Z6894,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u71 Z2022 71),Z3506⟩,⟨⟨Z546,(R (R (R Z5638 u96 96) u114 114) u115 115),Z546,Z546⟩,Z1368,(R u109 Z2336 109),Z3762⟩,⟨⟨(R u7 Z707 7),Z5986,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1566,Z2836,(R (R Z4666 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4827 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z782,Z6098,Z782,Z782⟩,(R u64 Z1624 64),(R u57 Z2939 57)⟩,⟨⟨Z287,Z5273,Z287,Z287⟩,⟨Z1032,Z6566,Z1032,Z1032⟩,(R u109 Z1914 109),Z3352⟩,⟨⟨(R u65 Z427 65),(R (R Z5501 u115 115) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z7137,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R u121 Z2123 121),Z3594⟩,⟨⟨Z584,(R Z5723 u124 124),Z584,Z584⟩,Z1395,Z2444,Z3833⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4924 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),Z6194,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1706,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z312 7),(R Z5333 u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1075,Z6670,Z1075,Z1075⟩,Z1963,Z3413⟩,⟨⟨Z479,(R (R Z5587 u96 96) u100 100),Z479,Z479⟩,⟨(R u121 Z1271 121),Z7578,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2207,Z3653⟩,⟨⟨(R u109 Z635 109),(R (R Z5800 u112 112) u124 124),(R u109 Z635 109),(R u109 Z635 109)⟩,Z1461,(R (R Z2585 u54 54) u58 58),Z3976⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4985 u96 96) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),Z6338,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1771,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z335 7),(R Z5375 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1124,Z6843,Z1124,Z1124⟩,(R u7 Z1993 7),Z3456⟩,⟨⟨Z515,(R Z5616 u96 96),Z515,Z515⟩,⟨Z1331,Z7747,Z1331,Z1331⟩,Z2241,Z3708⟩,⟨⟨Z686,(R Z5859 u114 114),Z686,Z686⟩,(R u126 Z1533 126),(R Z2766 u125 125),(R (R Z4444 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5053,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1001 84),Z6426,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R (R Z1839 u44 44) u52 52),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z367 71),(R Z5432 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z6900,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2043,Z3531⟩,⟨⟨Z552,(R (R Z5643 u96 96) u115 115),Z552,Z552⟩,Z1375,(R (R u109 Z2346 109) u125 125),Z3778⟩,⟨⟨(R u7 Z716 7),Z6002,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1578,(R Z2850 u56 56),(R (R Z4703 u115 115) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4785,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z725 7),Z6030,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1597,(R u120 Z2859 120)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5209 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6506,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,Z1894,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z387,(R (R Z5441 u96 96) u124 124),Z387,Z387⟩,⟨(R u71 Z1169 71),Z6965,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u120 Z2059 120),Z3548⟩,⟨⟨(R Z569 u44 44),(R (R Z5652 u96 96) u124 124),(R Z569 u44 44),(R Z569 u44 44)⟩,Z1384,(R u126 Z2391 126),Z3786⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4837 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z807 u79 79) u96 96) u112 112),Z6130,(R (R (R Z807 u79 79) u96 96) u112 112),(R (R (R Z807 u79 79) u96 96) u112 112)⟩,(R u1 Z1666 1),(R u57 Z2947 57)⟩,⟨⟨Z293,Z5309,Z293,Z293⟩,⟨Z1053,Z6602,Z1053,Z1053⟩,Z1931,Z3372⟩,⟨⟨Z440,(R (R Z5515 u96 96) u114 114),Z440,Z440⟩,⟨(R u84 Z1220 84),Z7355,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2145,Z3611⟩,⟨⟨(R u108 Z590 108),(R Z5752 u124 124),(R u108 Z590 108),(R u108 Z590 108)⟩,Z1404,(R u64 Z2474 64),Z3841⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4948,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,Z6222,Z859,Z859⟩,Z1726,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z318 71),(R Z5343 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6736,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z1973,Z3427⟩,⟨⟨Z485,(R (R Z5602 u96 96) u114 114),Z485,Z485⟩,⟨(R u121 Z1280 121),Z7592,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u108 Z2219 108),Z3666⟩,⟨⟨Z654,(R (R Z5839 u112 112) u114 114),Z654,Z654⟩,Z1476,(R Z2637 u52 52),(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5008,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),Z6370,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1790,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z5401 u112 112) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,Z6887,Z1129,Z1129⟩,(R u71 Z2010 71),Z3472⟩,⟨⟨Z523,(R (R Z5623 u96 96) u124 124),Z523,Z523⟩,Z1340,(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124),Z3716⟩,⟨⟨Z693,Z5958,Z693,Z693⟩,(R u126 Z1546 126),(R u126 (R u120 Z2800 120) 126),(R (R Z4463 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4790,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z772,Z6058,Z772,Z772⟩,(R (R Z1604 u79 79) u96 96),(R Z2877 u115 115)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5237 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6530,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u109 Z1899 109),Z3318⟩,⟨⟨(R u1 Z401 1),(R Z5471 u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1175 71),Z6996,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2086 57),Z3566⟩,⟨⟨(R u108 Z576 108),(R (R Z5689 u100 100) u112 112),(R u108 Z576 108),(R u108 Z576 108)⟩,Z1388,Z2407,Z3806⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4857 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z6146,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u65 Z1694 65),(R u121 Z2952 121)⟩,⟨⟨Z297,Z5317,Z297,Z297⟩,⟨Z1060,Z6626,Z1060,Z1060⟩,(R (R Z1950 u46 46) u54 54),Z3380⟩,⟨⟨Z459,(R Z5544 u112 112),Z459,Z459⟩,⟨Z1235,Z7437,Z1235,Z1235⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3635⟩,⟨⟨Z599,(R (R Z5772 u112 112) u124 124),Z599,Z599⟩,Z1413,(R u57 Z2515 57),Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4964 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z882,Z6298,Z882,Z882⟩,Z1756,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z325 71),(R Z5348 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,Z6786,Z1105,Z1105⟩,Z1977,Z3441⟩,⟨⟨Z490,(R Z5607 u96 96),Z490,Z490⟩,⟨(R (R Z1311 u30 30) u58 58),Z7645,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u108 Z2224 108),Z3677⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5845 u112 112) u115 115) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1485,(R (R Z2741 u54 54) u61 61),(R Z4308 u124 124)⟩⟩,⟨⟨⟨Z156,(R Z5038 u112 112),Z156,Z156⟩,⟨(R u84 Z945 84),Z6390,(R u84 Z945 84),(R u84 Z945 84)⟩,(R (R Z1815 u100 100) u115 115),Z3254⟩,⟨⟨(R u7 Z344 7),(R Z5408 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),Z6891,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u71 Z2018 71),Z3501⟩,⟨⟨(R Z541 u79 79),(R (R Z5634 u96 96) u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,Z1349,(R u109 Z2330 109),Z3754⟩,⟨⟨Z702,Z5974,Z702,Z702⟩,Z1557,(R u126 (R u120 Z2813 120) 126),(R Z4584 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4811 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z778,Z6078,Z778,Z778⟩,(R u64 Z1613 64),(R u120 (R u116 Z2916 116) 120)⟩,⟨⟨Z269,(R (R Z5245 u96 96) u124 124),Z269,Z269⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6546,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u109 Z1905 109),Z3326⟩,⟨⟨(R u65 Z421 65),(R (R Z5492 u112 112) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1204 u20 20) u56 56),Z7072,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,(R u121 Z2117 121),Z3572⟩,⟨⟨Z580,(R (R Z5697 u100 100) u114 114),Z580,Z580⟩,Z1392,(R Z2427 u45 45),Z3824⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4888 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z6178,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u65 Z1701 65),(R u121 Z2957 121)⟩,⟨⟨(R u7 Z306 7),(R Z5325 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1072,Z6650,Z1072,Z1072⟩,Z1959,Z3386⟩,⟨⟨Z470,(R Z5571 u112 112),Z470,Z470⟩,⟨(R u121 Z1265 121),Z7505,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u108 Z2177 108),Z3647⟩,⟨⟨(R Z625 u45 45),(R Z5779 u115 115),(R Z625 u45 45),(R Z625 u45 45)⟩,(R u84 Z1434 84),(R (R Z2556 u114 114) u115 115),Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4981 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z892 84),Z6322,(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R Z1762 u100 100) u114 114),(R u121 Z3060 121)⟩,⟨⟨(R u71 Z332 71),(R (R Z5361 u100 100) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1119,Z6832,Z1119,Z1119⟩,(R u7 Z1987 7),Z3449⟩,⟨⟨Z500,(R (R Z5612 u96 96) u115 115),Z500,Z500⟩,⟨Z1320,Z7741,Z1320,Z1320⟩,Z2233,Z3692⟩,⟨⟨Z682,(R (R Z5852 u112 112) u124 124),Z682,Z682⟩,(R Z1497 u125 125),Z2758,(R (R Z4441 u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5045 u114 114) u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z998 84),Z6414,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1822,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z364 71),(R Z5417 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),Z6895,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u71 Z2023 71),Z3517⟩,⟨⟨Z547,(R (R Z5639 u96 96) u114 114),Z547,Z547⟩,Z1369,(R (R u109 Z2342 109) u125 125),Z3763⟩,⟨⟨(R u7 Z710 7),Z5990,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1574,Z2838,(R (R Z4667 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4829 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z783,Z6110,Z783,Z783⟩,(R u64 Z1625 64),(R u57 Z2940 57)⟩,⟨⟨Z288,(R Z5275 u124 124),Z288,Z288⟩,⟨Z1044,Z6570,Z1044,Z1044⟩,Z1920,Z3353⟩,⟨⟨(R u65 Z428 65),(R Z5508 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1208 u20 20) u56 56),Z7217,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,(R u121 Z2125 121),Z3596⟩,⟨⟨(R u108 Z585 108),(R (R Z5732 u112 112) u114 114),(R u108 Z585 108),(R u108 Z585 108)⟩,Z1397,(R (R Z2452 u79 79) u112 112),Z3835⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4933,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),Z6198,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1712,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z314 7),(R Z5338 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,Z6678,Z1076,Z1076⟩,Z1965,Z3415⟩,⟨⟨Z480,(R (R (R Z5591 u96 96) u100 100) u112 112),Z480,Z480⟩,⟨(R u121 Z1274 121),Z7588,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2210 u44 44),Z3658⟩,⟨⟨(R u109 Z644 109),(R Z5801 u112 112),(R u109 Z644 109),(R u109 Z644 109)⟩,(R (R Z1469 u30 30) u61 61),(R (R (R Z2586 u52 52) u54 54) u58 58),Z3988⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4987 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z915 u114 114),Z6346,(R Z915 u114 114),(R Z915 u114 114)⟩,Z1773,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z336 7),(R Z5380 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1125,Z6847,Z1125,Z1125⟩,(R u7 Z1995 7),Z3458⟩,⟨⟨Z517,(R (R Z5618 u96 96) u112 112),Z517,Z517⟩,⟨Z1336,Z7749,Z1336,Z1336⟩,(R u108 Z2272 108),Z3710⟩,⟨⟨Z687,(R (R Z5862 u114 114) u124 124),Z687,Z687⟩,(R u126 Z1535 126),(R Z2767 u125 125),(R (R Z4448 u96 96) u114 114)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5056 u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1002 84),Z6430,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R (R Z1842 u44 44) u52 52),(R Z3263 u125 125)⟩,⟨⟨(R u71 Z368 71),(R Z5433 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z6920,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2052,Z3534⟩,⟨⟨Z554,(R (R (R Z5645 u96 96) u115 115) u124 124),Z554,Z554⟩,Z1376,(R (R u109 Z2347 109) u125 125),Z3780⟩,⟨⟨(R u7 Z719 7),Z6006,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1579,Z2851,Z4741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4786 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,Z6034,Z758,Z758⟩,(R (R Z1600 u79 79) u96 96),(R u120 Z2860 120)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5220 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1007 84),Z6510,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R Z1895 u45 45),(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u1 Z389 1),(R Z5442 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),Z6993,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u120 Z2072 120),Z3550⟩,⟨⟨Z573,(R (R Z5661 u100 100) u124 124),Z573,Z573⟩,Z1385,(R u126 Z2393 126),Z3801⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4842 u100 100) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z808 u79 79) u96 96) u112 112),Z6134,(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,(R u1 Z1672 1),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z294,(R Z5312 u124 124),Z294,Z294⟩,⟨Z1054,Z6606,Z1054,Z1054⟩,Z1937,Z3373⟩,⟨⟨Z452,(R Z5517 u96 96),Z452,Z452⟩,⟨(R u120 (R u84 Z1221 84) 120),Z7413,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3613⟩,⟨⟨(R u108 Z591 108),(R Z5759 u124 124),(R u108 Z591 108),(R u108 Z591 108)⟩,Z1406,(R (R Z2476 u44 44) u46 46),Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4950 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,Z6230,Z864,Z864⟩,Z1729,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z319 71),(R (R Z5345 u96 96) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6757,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z1974,Z3428⟩,⟨⟨Z486,(R (R Z5603 u96 96) u115 115),Z486,Z486⟩,⟨Z1288,Z7594,Z1288,Z1288⟩,(R u108 Z2220 108),Z3668⟩,⟨⟨Z657,(R (R (R Z5841 u112 112) u114 114) u124 124),Z657,Z657⟩,Z1478,Z2719,Z4220⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5010 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z941 u20 20),Z6374,(R Z941 u20 20),(R Z941 u20 20)⟩,Z1791,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z341 7),(R Z5402 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),Z6888,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u71 Z2012 71),Z3475⟩,⟨⟨Z529,(R Z5624 u96 96),Z529,Z529⟩,Z1341,(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124),Z3718⟩,⟨⟨Z699,Z5962,Z699,Z699⟩,(R Z1547 u96 96),(R u126 Z2806 126),(R (R Z4464 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4792 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z773,Z6062,Z773,Z773⟩,(R Z1605 u79 79),(R u120 (R u116 Z2905 116) 120)⟩,⟨⟨Z247,(R (R Z5240 u96 96) u112 112),Z247,Z247⟩,⟨(R u84 Z1013 84),Z6534,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z1900,Z3321⟩,⟨⟨(R u1 Z402 1),(R Z5474 u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1177,Z7041,Z1177,Z1177⟩,(R u57 Z2099 57),Z3568⟩,⟨⟨Z577,(R (R (R Z5691 u100 100) u112 112) u124 124),Z577,Z577⟩,Z1389,(R Z2423 u45 45),Z3809⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4866 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),Z6150,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u65 Z1695 65),(R u121 Z2953 121)⟩,⟨⟨Z298,Z5318,Z298,Z298⟩,⟨Z1062,Z6630,Z1062,Z1062⟩,Z1951,Z3382⟩,⟨⟨Z462,(R Z5557 u124 124),Z462,Z462⟩,⟨(R u57 Z1239 57),Z7445,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2171,Z3642⟩,⟨⟨Z605,(R Z5773 u112 112),Z605,Z605⟩,(R u84 Z1422 84),(R u57 Z2518 57),Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4966 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z883,Z6306,Z883,Z883⟩,(R (R Z1759 u100 100) u114 114),(R u57 Z3034 57)⟩,⟨⟨(R u71 Z326 71),(R (R Z5350 u96 96) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1107,Z6808,Z1107,Z1107⟩,(R u7 Z1981 7),Z3443⟩,⟨⟨Z491,(R Z5608 u96 96),Z491,Z491⟩,⟨(R (R Z1313 u30 30) u58 58),Z7689,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u108 Z2225 108),Z3679⟩,⟨⟨Z679,(R (R Z5846 u112 112) u115 115),Z679,Z679⟩,Z1487,(R (R Z2743 u54 54) u61 61),(R (R Z4423 u96 96) u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5040 u112 112) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z948 84),Z6398,(R u84 Z948 84),(R u84 Z948 84)⟩,(R (R Z1816 u100 100) u115 115),Z3255⟩,⟨⟨(R u71 Z361 71),(R (R Z5410 u115 115) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),Z6892,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u71 Z2019 71),Z3503⟩,⟨⟨(R Z544 u79 79),(R (R (R Z5636 u96 96) u112 112) u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,Z1358,(R u109 Z2332 109),Z3756⟩,⟨⟨Z703,Z5978,Z703,Z703⟩,Z1560,(R u126 Z2818 126),(R Z4614 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4824 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z779,Z6082,Z779,Z779⟩,Z1614,(R u120 (R u116 Z2923 116) 120)⟩,⟨⟨Z270,(R Z5246 u96 96),Z270,Z270⟩,⟨(R u84 Z1017 84),Z6550,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u109 Z1908 109),Z3337⟩,⟨⟨(R u65 Z422 65),(R (R Z5497 u114 114) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z7097,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R u121 Z2119 121),Z3589⟩,⟨⟨(R u108 Z581 108),(R Z5710 u112 112),(R u108 Z581 108),(R u108 Z581 108)⟩,Z1393,(R u109 Z2439 109),Z3825⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4896 u115 115) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),Z6182,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u65 Z1703 65),(R u121 Z2961 121)⟩,⟨⟨(R u7 Z308 7),Z5326,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1073,Z6654,Z1073,Z1073⟩,Z1960,Z3388⟩,⟨⟨Z476,(R Z5576 u114 114),Z476,Z476⟩,⟨(R u121 Z1268 121),Z7507,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2187,Z3649⟩,⟨⟨Z631,(R (R Z5781 u115 115) u124 124),Z631,Z631⟩,(R (R Z1443 u96 96) u124 124),(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4982 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z901 84),Z6326,(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R Z1764 u100 100) u114 114),(R u64 Z3078 64)⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5369,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1121,Z6840,Z1121,Z1121⟩,(R u7 Z1990 7),Z3452⟩,⟨⟨Z503,(R Z5613 u96 96),Z503,Z503⟩,⟨Z1322,Z7742,Z1322,Z1322⟩,Z2234,Z3696⟩,⟨⟨Z683,(R (R (R Z5855 u114 114) u115 115) u124 124),Z683,Z683⟩,(R Z1498 u125 125),Z2761,(R (R Z4442 u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5046 u114 114),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z999 84),Z6418,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1825,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z365 71),(R Z5425 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),Z6896,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2030,Z3519⟩,⟨⟨Z548,(R (R (R Z5641 u96 96) u114 114) u124 124),Z548,Z548⟩,Z1372,(R (R u109 Z2344 109) u125 125),Z3775⟩,⟨⟨(R u7 Z713 7),Z5994,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1576,(R Z2848 u56 56),(R (R Z4668 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4831 u96 96) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z795,Z6114,Z795,Z795⟩,(R u64 Z1626 64),(R u57 Z2941 57)⟩,⟨⟨Z289,(R Z5283 u124 124),Z289,Z289⟩,⟨Z1046,Z6574,Z1046,Z1046⟩,Z1924,Z3355⟩,⟨⟨(R u65 Z430 65),(R Z5510 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),Z7295,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u121 (R u109 Z2126 109) 121),Z3606⟩,⟨⟨(R u108 Z587 108),(R (R Z5736 u112 112) u124 124),(R u108 Z587 108),(R u108 Z587 108)⟩,Z1398,(R u64 Z2462 64),Z3837⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4935 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),Z6202,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1715,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z315 7),(R (R Z5340 u96 96) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,Z6706,Z1077,Z1077⟩,Z1966,Z3422⟩,⟨⟨Z481,(R (R (R Z5596 u96 96) u100 100) u124 124),Z481,Z481⟩,⟨(R u121 Z1276 121),Z7589,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2213 u44 44),Z3661⟩,⟨⟨(R Z646 u79 79),(R (R Z5805 u114 114) u124 124),(R Z646 u79 79),(R Z646 u79 79)⟩,(R (R Z1470 u30 30) u61 61),Z2632,(R Z4000 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4989 u96 96) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,Z6350,Z917,Z917⟩,Z1782,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z337 7),(R Z5388 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1126,Z6884,Z1126,Z1126⟩,(R u7 Z1996 7),Z3469⟩,⟨⟨Z518,(R (R Z5619 u96 96) u114 114),Z518,Z518⟩,⟨Z1337,Z7753,Z1337,Z1337⟩,(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),Z3712⟩,⟨⟨Z689,(R (R Z5864 u115 115) u124 124),Z689,Z689⟩,(R u126 Z1536 126),(R Z2769 u125 125),(R (R Z4451 u96 96) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5195 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z6446,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R (R Z1844 u44 44) u52 52),(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u71 Z369 71),(R Z5434 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),Z6934,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2053 u56 56),Z3545⟩,⟨⟨Z557,(R (R Z5646 u96 96) u115 115),Z557,Z557⟩,Z1378,(R u126 (R u109 Z2380 109) 126),Z3782⟩,⟨⟨(R u7 Z720 7),Z6010,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1590,(R u120 Z2853 120),(R Z4749 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26957 ok26957)
