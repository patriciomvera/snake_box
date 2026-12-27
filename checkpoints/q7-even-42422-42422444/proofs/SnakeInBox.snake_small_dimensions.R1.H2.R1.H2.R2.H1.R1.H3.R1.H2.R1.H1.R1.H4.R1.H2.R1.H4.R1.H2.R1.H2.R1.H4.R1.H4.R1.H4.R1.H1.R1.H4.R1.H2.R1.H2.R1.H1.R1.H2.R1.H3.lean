import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s21376 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98960341893164) (lf 90117) (lf 90117)) (node (lf 15503581351) (lf 675616915825278988) (lf 15503581351) (lf 15503581351)) (lf 7449731147) (lf 3162383)) (node (node (lf 81605370723245044590002182) (lf 98963160858676) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369121227842879504) (lf 7305793441184017317910) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 8120901719) (lf 3195211)) (node (node (lf 84023517546408279781031942) (lf 1117009263874179136) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524816023605) (lf 792726998811541546) (lf 66524816023605) (lf 66524816023605)) (lf 15504007363) (lf 1008889885857349639)) (node (node (lf 1279039888305586188) (lf 5903624711100845686792) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 55531042086981) (lf 811091) (lf 9150287705672744402968))) (node (node (node (lf 873787397950718084) (lf 136347495432236) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416589961) (lf 7305649320498383061004) (lf 12416589961) (lf 12416589961)) (lf 6107619411) (lf 3490077)) (node (node (lf 9731940489) (lf 100062672191542) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 828746999737548826) (lf 12282388627) (lf 12282388627)) (lf 1558297154224275530) (lf 3490135)) (node (node (lf 48930482233367) (lf 126450683117632) (lf 48930482233367) (lf 48930482233367)) (node (lf 32439015923739) (lf 891813887195267128) (lf 32439015923739) (lf 32439015923739)) (lf 108203214755541699262988326) (lf 98963160465419)) (node (node (lf 6375858207) (lf 6493992579054663139336) (lf 6375858207) (lf 6375858207)) (lf 1035945575865442438) (lf 7986798647) (lf 83567984508952))) (node (node (node (lf 13221798021) (lf 7822239241346715402292) (lf 13221798021) (lf 13221798021)) (node (lf 12483674283) (lf 882782498684698636) (lf 12483674283) (lf 12483674283)) (lf 1531270608053633044) (lf 3440941)) (node (node (lf 12013723795) (lf 9150593966940080570422) (lf 12013723795) (lf 12013723795)) (node (lf 828761849185206420) (lf 891800693055733792) (lf 828761849185206420) (lf 828761849185206420)) (lf 53332690034719) (lf 3457381)) (node (node (lf 101715631349911) (lf 8265105231896812109908) (lf 101715631349911) (lf 101715631349911)) (node (lf 11732417495893935505438) (lf 8781560015069509140550) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 9076870067985174806694) (lf 136348502523968)) (node (node (lf 123156108116120) (lf 7305793433487435923464) (lf 123156108116120) (lf 123156108116120)) (lf 5973254153) (lf 8120901689) (lf 9150566928849641881624))) (node (node (node (lf 106507) (lf 98963160563764) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 882786896731209748) (lf 4228243499) (lf 4228243499)) (lf 122609976631447) (lf 3424567)) (node (node (lf 99516339658901) (lf 9150620990736868098106) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642742935) (lf 7453340379872779288612) (lf 105015642742935) (lf 105015642742935)) (lf 6510338129) (lf 3391859)) (node (node (lf 102814874558611) (lf 9150621008329054142554) (lf 102814874558611) (lf 102814874558611)) (lf 5033746499) (lf 1648378493358686254) (lf 119855827992666)) (node (node (lf 1351717) (lf 6493920523659648335884) (lf 1351717) (lf 1351717)) (lf 14631395522) (lf 991329) (lf 85767007764508)))) (node (node (node (node (lf 548899) (lf 954863182198259756) (lf 548899) (lf 548899)) (node (lf 11208532105) (lf 7305604284502109274124) (lf 11208532105) (lf 11208532105)) (lf 14966972619) (lf 3293455)) (node (node (lf 1695879) (lf 1116991671688314932) (lf 1695879) (lf 1695879)) (node (lf 1450129) (lf 891795195497594902) (lf 1450129) (lf 1450129)) (lf 66526963769429) (lf 3490125)) (node (node (lf 819738705199775878) (lf 1035945568885194816) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639157) (lf 7453367404769078444074) (lf 12416639157) (lf 12416639157)) (lf 57731139018789) (lf 9060220972)) (node (node (lf 87971467575444) (lf 6493929528659879837704) (lf 87971467575444) (lf 87971467575444)) (lf 116561454579844) (lf 2023651) (lf 6715425574329711493144))) (node (node (node (lf 2483200005) (lf 116555346772012) (lf 2483200005) (lf 2483200005)) (node (lf 828759099600830600) (lf 6789167508031340363788) (lf 828759099600830600) (lf 828759099600830600)) (lf 14295916739) (lf 3277089)) (node (node (lf 11879456905) (lf 1116992771199696950) (lf 11879456905) (lf 11879456905)) (node (lf 1482805) (lf 7453223284083444187168) (lf 1482805) (lf 1482805)) (lf 12765570287405265141786) (lf 3473755)) (node (node (lf 18143619751945) (lf 1117019159478976576) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276715) (lf 101160975990840) (lf 105015911276715) (lf 105015911276715)) (lf 131407143526599) (lf 102261292744715)) (node (node (lf 53330676293661) (lf 7305658325498614562824) (lf 53330676293661) (lf 53330676293661)) (lf 7047012421) (lf 16712130775) (lf 1008889885857677336))) (node (node (node (lf 319495) (lf 819754094939258932) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 909804096448970764) (lf 26941055131661) (lf 26941055131661)) (lf 14295908500) (lf 3178801)) (node (node (lf 7748434236364146507923) (lf 954865381221597242) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 7231889378995314442276) (lf 34638441930791) (lf 34638441930791)) (lf 123710025195735) (lf 3408231)) (node (node (lf 6789122479188201341064) (lf 9150566961834990714964) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819292335) (lf 1044943972181147718) (lf 12819292335) (lf 12819292335)) (lf 8121032807) (lf 136347495530503)) (node (node (lf 2885984291) (lf 891787498379329544) (lf 2885984291) (lf 2885984291)) (lf 7047094281) (lf 16712122552) (lf 1116976278525526040))) (node (node (node (lf 1155085) (lf 98963160662068) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 8560009908611962896406) (lf 11879702699) (lf 11879702699)) (lf 999917328870719638) (lf 3391803)) (node (node (lf 117110136316053) (lf 119852807848000) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 8560118003799113007142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 53332287299617) (lf 3539315)) (node (node (lf 102265051635858) (lf 1117015860944126048) (lf 102265051635858) (lf 102265051635858)) (lf 15235326147) (lf 1958095) (lf 123152013983755)) (node (node (lf 12148056227) (lf 7305577262904345001996) (lf 12148056227) (lf 12148056227)) (lf 42336231399437) (lf 3195139) (lf 1008892084880932892)))) (node (node (node (node (lf 1335429) (lf 5100797996) (lf 1335429) (lf 1335429)) (node (lf 12416508041) (lf 6051252709085342334988) (lf 12416508041) (lf 12416508041)) (lf 16040845519) (lf 3277079)) (node (node (lf 1140957193) (lf 9150422830154240180278) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 6272631660065350516762) (lf 3959873587) (lf 3959873587)) (lf 66526426865689) (lf 3391829)) (node (node (lf 963870385950048390) (lf 119853479051328) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136901614297241) (lf 8191264189316566958122) (lf 136901614297241) (lf 136901614297241)) (lf 1603336999258325028) (lf 119855827861548)) (node (node (lf 2214846491) (lf 675614716265152520) (lf 2214846491) (lf 2214846491)) (lf 6912925767) (lf 1859763) (lf 7822230218754297856024))) (node (node (node (lf 10000343173) (lf 119853881704492) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 765688907835981836) (lf 1400875) (lf 1400875)) (lf 14430134419) (lf 3211559)) (node (node (lf 1543675923) (lf 9150539923744552026166) (lf 1543675923) (lf 1543675923)) (node (lf 1387137825643986964) (lf 7453313356075991760928) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 120410684874907) (lf 3277151)) (node (node (lf 48930482233353) (lf 1117009263874179148) (lf 48930482233353) (lf 48930482233353)) (node (lf 104466155454634) (lf 7453376426261984362564) (lf 104466155454634) (lf 104466155454634)) (lf 135805726941351) (lf 119855827861568)) (node (node (lf 87046201075363972919820312) (lf 7231916385199915925512) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 5436399625) (lf 2023607) (lf 1116976278525181976))) (node (node (node (lf 1368199) (lf 9150422829054728552500) (lf 1368199) (lf 1368199)) (node (lf 1351104630041640972) (lf 6789077440436839301140) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1761367) (lf 3375413)) (node (node (lf 46731190542357) (lf 102261695447098) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307581975) (lf 765702102512386084) (lf 34638307581975) (lf 34638307581975)) (lf 15101321423) (lf 3441003)) (node (node (lf 828750302635278472) (lf 1117009263874359380) (lf 828750302635278472) (lf 828750302635278472)) (lf 35738356162593) (lf 2040041) (lf 116557293109332)) (node (node (lf 12013838499) (lf 1044909887320621064) (lf 12013838499) (lf 12013838499)) (lf 12101532535098593280008) (lf 16577847487) (lf 810733699129049116))) (node (node (node (lf 86321394720901) (lf 954862084163272756) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745452199) (lf 6789140491931134230550) (lf 11745452199) (lf 11745452199)) (lf 9076798001593970114710) (lf 3522875)) (node (node (lf 117110136283269) (lf 7114162240) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 882796792335859750) (lf 1515577) (lf 1515577)) (lf 15101313184) (lf 3449251)) (node (node (lf 119859250946194) (lf 5460866824533992112136) (lf 119859250946194) (lf 119859250946194)) (lf 14161633475) (lf 1958121) (lf 126450683117579)) (node (node (lf 56628540137507) (lf 8191020978444014092300) (lf 56628540137507) (lf 56628540137507)) (lf 1495239061920055308) (lf 3326211) (lf 1116978477548535836)))) (node (node (node (node (lf 1597575) (lf 123151745286188) (lf 1597575) (lf 1597575)) (node (lf 11879620745) (lf 7453205258689818394636) (lf 11879620745) (lf 11879620745)) (lf 12396644407632502292496) (lf 3277083)) (node (node (lf 5435957257) (lf 981884780365217846) (lf 5435957257) (lf 5435957257)) (node (lf 12148170915) (lf 7305676349792728727578) (lf 12148170915) (lf 12148170915)) (lf 8120901657) (lf 3539285)) (node (node (lf 31337759301653) (lf 123152013983808) (lf 31337759301653) (lf 31337759301653)) (node (lf 16711622809) (lf 7453376415266868084784) (lf 16711622809) (lf 16711622809)) (lf 61029942616103) (lf 954862086109429812)) (node (node (lf 2080595991) (lf 7305631303900850290696) (lf 2080595991) (lf 2080595991)) (lf 127008023109831) (lf 8121147495) (lf 819738699360550936))) (node (node (node (lf 11074117765) (lf 1117019159478976556) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 792710506137124876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1744981) (lf 3326247)) (node (node (lf 10403094675) (lf 9150548930943806783542) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 7453367399271520305184) (lf 99517816152213) (lf 99517816152213)) (lf 120410617757850) (lf 3514795)) (node (node (lf 88520954929301) (lf 126450683117644) (lf 88520954929301) (lf 88520954929301)) (node (lf 855786745484361882) (lf 107758045757508) (lf 855786745484361882) (lf 855786745484361882)) (lf 9076870068535266394278) (lf 6711410699)) (node (node (lf 123705863938201) (lf 7305739390291907379208) (lf 123705863938201) (lf 123705863938201)) (lf 5973352517) (lf 2039929) (lf 954846691000483864))) (node (node (node (lf 9731907717) (lf 981883680853590068) (lf 9731907717) (lf 9731907717)) (node (lf 3288719399) (lf 720657310145576980) (lf 3288719399) (lf 3288719399)) (lf 103367511432038939215151126) (lf 3506485)) (node (node (lf 117108257235091) (lf 9150548933142830039098) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 7010591500505180471332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1008928926708973774) (lf 3285391)) (node (node (lf 50031738724379) (lf 9150621006130030886998) (lf 50031738724379) (lf 50031738724379)) (lf 4362543153) (lf 1630361895557480490) (lf 117654858416139)) (node (node (lf 15235080355) (lf 5903624713299868942348) (lf 15235080355) (lf 15235080355)) (lf 99739700883462732043010058) (lf 16510730430) (lf 819740898383806492))) (node (node (node (lf 10470137988) (lf 9150548929844295155764) (lf 10470137988) (lf 10470137988)) (node (lf 16040452263) (lf 6789194535126662774806) (lf 16040452263) (lf 16040452263)) (lf 48934106603545) (lf 3211591)) (node (node (lf 47830433718291) (lf 1008922871206674496) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737953558553) (lf 8781559997477323096102) (lf 35737953558553) (lf 35737953558553)) (lf 6913040483) (lf 3187075)) (node (node (lf 15944730714125) (lf 6493884492663606050824) (lf 15944730714125) (lf 15944730714125)) (lf 6778560579) (lf 15973810352) (lf 6641530511643681980440)) (node (node (lf 88859811120685952352403462) (lf 6051207673089068548108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6376005711) (lf 3227913) (lf 9150593952646429409308))))) (node (node (node (node (node (lf 286725) (lf 98963160465452) (lf 286725) (lf 286725)) (node (lf 15503646887) (lf 5903651734897633214476) (lf 15503646887) (lf 15503646887)) (lf 7449731143) (lf 3211535)) (node (node (lf 1187975) (lf 1116991671688265780) (lf 1187975) (lf 1187975)) (node (lf 1369129474381430800) (lf 882787995705966614) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 5973401625) (lf 3375437)) (node (node (lf 100615582834835) (lf 981902372551442496) (lf 100615582834835) (lf 100615582834835)) (node (lf 66524279119897) (lf 7453313361573549899818) (lf 66524279119897) (lf 66524279119897)) (lf 15504007331) (lf 1008889885857349643)) (node (node (lf 88521223397525) (lf 6789068426640514777096) (lf 88521223397525) (lf 88521223397525)) (lf 14228693186) (lf 811059) (lf 83567179038744))) (node (node (node (lf 872488965) (lf 136347495530540) (lf 872488965) (lf 872488965)) (node (lf 15637881009) (lf 7453223273088327909388) (lf 15637881009) (lf 15637881009)) (lf 5839151123) (lf 3522845)) (node (node (lf 10805715085) (lf 1116992771199598646) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 7453376403172240179226) (lf 12550824099) (lf 12550824099)) (lf 1558297154224275482) (lf 3359067)) (node (node (lf 31337759301641) (lf 7114358848) (lf 31337759301641) (lf 31337759301641)) (node (lf 1414164371814629418) (lf 8560181064089500958776) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 128108608643271) (lf 100059853537287)) (node (node (lf 1318945) (lf 7453223270889304653832) (lf 1318945) (lf 1318945)) (lf 8486466157489704943750) (lf 7986667575) (lf 954846689523925016))) (node (node (node (lf 7231862348606289805445) (lf 7896026217641687826484) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12483649698) (lf 8560172032700990390284) (lf 12483649698) (lf 12483649698)) (lf 1531272257522401300) (lf 3457325)) (node (node (lf 14161207443) (lf 1116992771199893558) (lf 14161207443) (lf 14161207443)) (node (lf 99517749035156) (lf 909815091565248544) (lf 99517749035156) (lf 99517749035156)) (lf 12913153249393756454942) (lf 3506533)) (node (node (lf 101715094462601) (lf 963886875604074580) (lf 101715094462601) (lf 101715094462601)) (node (lf 11732412989545260630046) (lf 108857557385286) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1908841) (lf 116557292929100)) (node (node (lf 123156108083344) (lf 882780299124572168) (lf 123156108083344) (lf 123156108083344)) (lf 7046995977) (lf 13872496543862660726840) (lf 9150593950447406153752))) (node (node (node (lf 221195) (lf 1116991671687970868) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 6789122477532624715798) (lf 4228243495) (lf 4228243495)) (lf 135804653068487) (lf 3522871)) (node (node (lf 117108525703317) (lf 1116994970223198266) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968320663) (lf 882795692824231972) (lf 135801968320663) (lf 135801968320663)) (lf 53332689952801) (lf 3424627)) (node (node (lf 120407060603027) (lf 1117012562409242714) (lf 120407060603027) (lf 120407060603027)) (lf 13356277955) (lf 1958119) (lf 119853881704459)) (node (node (lf 55528357404707) (lf 6789068428839538032652) (lf 55528357404707) (lf 55528357404707)) (lf 119860593516738) (lf 991297) (lf 954848888547180572)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116992771199516716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637733541) (lf 7453178237092054122508) (lf 15637733541) (lf 15637733541)) (lf 16040714443) (lf 3326223)) (node (node (lf 1695919) (lf 837769590544482358) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 8781559988681230073878) (lf 1466419) (lf 1466419)) (lf 53332287332377) (lf 3539277)) (node (node (lf 963853893275631750) (lf 117654858416192) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107974297) (lf 882798991359115306) (lf 101717107974297) (lf 101717107974297)) (lf 1603338648727339076) (lf 4295327755)) (node (node (lf 87971467575436) (lf 6789077433839769534472) (lf 87971467575436) (lf 87971467575436)) (lf 116561454579844) (lf 2023635) (lf 6862999526919656341528))) (node (node (node (lf 4630683653) (lf 1117009263874179116) (lf 4630683653) (lf 4630683653)) (node (lf 1044931881714614408) (lf 7231889365801174908940) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 14295916691) (lf 3293473)) (node (node (lf 11879587985) (lf 7896161326730020814902) (lf 11879587985) (lf 11879587985)) (node (lf 31339638464533) (lf 738678305724858400) (lf 31339638464533) (lf 31339638464533)) (lf 122610245066955) (lf 3490139)) (node (node (lf 31338296188949) (lf 136347495776320) (lf 31338296188949) (lf 31338296188949)) (node (lf 105015911276699) (lf 1044936275599753272) (lf 105015911276699) (lf 105015911276699)) (lf 131407143526567) (lf 9060319296)) (node (node (lf 53330676293657) (lf 747672310303211528) (lf 53330676293657) (lf 53330676293657)) (lf 4765294601) (lf 16712130743) (lf 83569595121688))) (node (node (node (lf 581639) (lf 8486322028001467220020) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 8560199054298754662412) (lf 24741897609229) (lf 24741897609229)) (lf 117112082825364) (lf 3211569)) (node (node (lf 1220629) (lf 963872580610555962) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 7305676355290286866468) (lf 34638441930775) (lf 34638441930775)) (lf 15101321435) (lf 3457383)) (node (node (lf 720660063086346376) (lf 9150593983432754987092) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015844192430) (lf 8781695125257353756746) (lf 105015844192430) (lf 105015844192430)) (lf 8121032805) (lf 136348502523980)) (node (node (lf 2886000675) (lf 891787498916200456) (lf 2886000675) (lf 2886000675)) (lf 7047159817) (lf 136905708339384) (lf 85766202294300))) (node (node (node (lf 42334217805837) (lf 1116991671688069172) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 6125057705276382412822) (lf 11879702695) (lf 11879702695)) (lf 1108007568553951382) (lf 3440955)) (node (node (lf 99516339626117) (lf 123151745384512) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 8781478932684030279718) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12986944728738332016672) (lf 3252619)) (node (node (lf 119857237680274) (lf 1117019159478976612) (lf 119857237680274) (lf 119857237680274)) (lf 13624729795) (lf 1958063) (lf 1035951066443415563)) (node (node (lf 12148056197) (lf 7453151215494289850380) (lf 12148056197) (lf 12148056197)) (lf 1495239061920104516) (lf 3260675) (lf 85768618377244)))) (node (node (node (node (lf 1597573) (lf 116553870213164) (lf 1597573) (lf 1597573)) (node (lf 15637880999) (lf 6272613637970259607564) (lf 15637880999) (lf 15637880999)) (lf 1071978770998051014) (lf 3408153)) (node (node (lf 3288473613) (lf 100060658925622) (lf 3288473613) (lf 3288473613)) (node (lf 3959840787) (lf 7453223280784909303834) (lf 3959840787) (lf 3959840787)) (lf 8120967257) (lf 3424597)) (node (node (lf 1253401) (lf 1035947767908483136) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 7305793455477668479024) (lf 12416622745) (lf 12416622745)) (lf 1603338648727093284) (lf 123151745122315)) (node (node (lf 2214846487) (lf 675614716802023432) (lf 2214846487) (lf 2214846487)) (lf 56630687948871) (lf 1728691) (lf 8264952076524132401176))) (node (node (node (lf 11074084997) (lf 1117012562409111596) (lf 11074084997) (lf 11074084997)) (node (lf 58827831877675) (lf 765688908372852748) (lf 58827831877675) (lf 58827831877675)) (lf 14698569923) (lf 3227943)) (node (node (lf 1812127763) (lf 8043744286519220420662) (lf 1812127763) (lf 1812127763)) (node (lf 1387139475112755220) (lf 828750298272432160) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 122060489244874) (lf 3318163)) (node (node (lf 48932092911641) (lf 1117010363385823308) (lf 48932092911641) (lf 48932092911641)) (node (lf 104466155454618) (lf 891820483728162884) (lf 104466155454618) (lf 104466155454618)) (lf 131407143297191) (lf 123151745286151)) (node (node (lf 87046201075363972919787536) (lf 7305703361494888349704) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 7047159879) (lf 16577781975) (lf 1116976278525280280))) (node (node (node (lf 1630343) (lf 98961147297844) (lf 1630343) (lf 1630343)) (node (lf 1351106279510409228) (lf 675621313871790100) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 52232775720983) (lf 3391797)) (node (node (lf 46732801155093) (lf 1116994970222854202) (lf 46732801155093) (lf 46732801155093)) (node (lf 65425170161703) (lf 8191120070829955956772) (lf 65425170161703) (lf 65425170161703)) (lf 14967070935) (lf 3457387)) (node (node (lf 828750302635262088) (lf 9150566962934502342742) (lf 828750302635262088) (lf 828750302635262088)) (lf 4362592305) (lf 61030076604459) (lf 116555346771979)) (node (node (lf 15235063971) (lf 1044909887320686600) (lf 15235063971) (lf 15235063971)) (lf 1663051) (lf 16577716415) (lf 7822230220953321111580))) (node (node (node (lf 85771571798148) (lf 9150539922645040398388) (lf 85771571798148) (lf 85771571798148)) (node (lf 12819226795) (lf 7010501420816051503126) (lf 12819226795) (lf 12819226795)) (lf 53332287348821) (lf 3277119)) (node (node (lf 6641530511650192507012) (lf 136347495530560) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558581) (lf 7453376409769309945894) (lf 35737953558581) (lf 35737953558581)) (lf 15101313184) (lf 3473785)) (node (node (lf 1286173) (lf 5903588682303826657288) (lf 1286173) (lf 1286173)) (lf 15235375299) (lf 1958065) (lf 7114358795)) (node (node (lf 10846928735012479320070) (lf 8559955859918876213260) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1695823) (lf 3547567) (lf 9150539909450900865052)))) (node (node (node (node (lf 1335443) (lf 6711410732) (lf 1335443) (lf 1335443)) (node (lf 12416491657) (lf 720652912099065868) (lf 12416491657) (lf 12416491657)) (lf 1728595) (lf 3293467)) (node (node (lf 3288604689) (lf 1008906378532094006) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 7453250302382673575962) (lf 12148170899) (lf 12148170899)) (lf 1794139) (lf 3359063)) (node (node (lf 48929945346069) (lf 1035951066443415616) (lf 48929945346069) (lf 48929945346069)) (node (lf 1116994424628740248) (lf 891809488611885104) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 57731273252903) (lf 954862082686615563)) (node (node (lf 4228112411) (lf 720650712538939400) (lf 4228112411) (lf 4228112411)) (lf 963883583311200390) (lf 8121147479) (lf 9150404799263056248856))) (node (node (node (lf 13221601413) (lf 136347495776300) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649251) (lf 7453313345080875483148) (lf 102816082649251) (lf 102816082649251)) (lf 1531272257522516036) (lf 3195179)) (node (node (lf 12013707411) (lf 981884781439172662) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 882793493264105504) (lf 101716973625493) (lf 101716973625493)) (lf 999919527894007962) (lf 3375461)) (node (node (lf 84122774184073) (lf 136347495727180) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 1044942872669454404) (lf 1564735) (lf 1564735)) (lf 8781695141208057757862) (lf 126450682822667)) (node (node (lf 123705863938193) (lf 7453313342881852227592) (lf 123705863938193) (lf 123705863938193)) (lf 7047094341) (lf 8121147449) (lf 9150539907251877609496))) (node (node (node (lf 10268778629) (lf 1008905279020466228) (lf 10268778629) (lf 10268778629)) (node (lf 4228259887) (lf 7453223277486374420500) (lf 4228259887) (lf 4228259887)) (lf 103367511405016791359471638) (lf 3522869)) (node (node (lf 99516339626131) (lf 9150566947541339553850) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407757334) (lf 7453313358275015016484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1843297) (lf 3342703)) (node (node (lf 50031738740763) (lf 1117010363385987158) (lf 50031738740763) (lf 50031738740763)) (lf 4362477601) (lf 1957999) (lf 1008926169741606923)) (node (node (lf 12013887651) (lf 6051198665889813790732) (lf 12013887651) (lf 12013887651)) (lf 120410416439491) (lf 16510599358) (lf 9150404801462079504412))) (node (node (node (lf 139275) (lf 981883681927544884) (lf 139275) (lf 139275)) (node (lf 16040583343) (lf 792716003695263766) (lf 16040583343) (lf 16040583343)) (lf 6510288983) (lf 3227975)) (node (node (lf 47832447000599) (lf 116554944118848) (lf 47832447000599) (lf 47832447000599)) (node (lf 66524816023607) (lf 1044926379995037734) (lf 66524816023607) (lf 66524816023607)) (lf 7181475939) (lf 3219847)) (node (node (lf 1279039888305635348) (lf 7453115184498247565320) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 5704884293) (lf 974947) (lf 6715317487938654404632)) (node (node (lf 12282290339) (lf 6272568601973985820684) (lf 12282290339) (lf 12282290339)) (lf 7449747535) (lf 3260681) (lf 1116978477548732444))))) (node (node (node (node (node (lf 155659) (lf 1116991671687872556) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 6125012663782550487052) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7449862223) (lf 3244303)) (node (node (lf 1433745) (lf 1035926877456089140) (lf 1433745) (lf 1433745)) (node (lf 1369129474381414416) (lf 882787996242837526) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 66526426882073) (lf 3440973)) (node (node (lf 118209782161559) (lf 1008923970718318656) (lf 118209782161559) (lf 118209782161559)) (node (lf 66524816023577) (lf 828755795830571050) (lf 66524816023577) (lf 66524816023577)) (lf 126459072495778) (lf 98959536521227)) (node (node (lf 88521223397517) (lf 666607517547266056) (lf 88521223397517) (lf 88521223397517)) (lf 116561454579844) (lf 679987) (lf 1008889885857513496))) (node (node (node (lf 1409359877) (lf 963886874261880876) (lf 1409359877) (lf 1409359877)) (node (lf 15637815433) (lf 738667310608580620) (lf 15637815433) (lf 15637815433)) (lf 14430150867) (lf 3178785)) (node (node (lf 11879456909) (lf 954863182198439990) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 8781559990880253329434) (lf 12550824083) (lf 12550824083)) (lf 1558297154224209946) (lf 3391835)) (node (node (lf 48929945346057) (lf 136347495727168) (lf 48929945346057) (lf 48929945346057)) (node (lf 1414164371814629402) (lf 8781541992974418231352) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 135805324288199) (lf 100064618348598)) (node (node (lf 35736342732825) (lf 738665111585325064) (lf 35736342732825) (lf 35736342732825)) (lf 5436399685) (lf 2040055) (lf 963853888912883736))) (node (node (node (lf 73735) (lf 8043600170231632674868) (lf 73735) (lf 73735)) (node (lf 102266259726498) (lf 7453376395475658784780) (lf 102266259726498) (lf 102266259726498)) (lf 117112149942421) (lf 3506477)) (node (node (lf 12013756563) (lf 9150620988537844842550) (lf 12013756563) (lf 12013756563)) (node (lf 101167217803412) (lf 6789149506826970382372) (lf 101167217803412) (lf 101167217803412)) (lf 12913153249393488019486) (lf 3539301)) (node (node (lf 88520954912905) (lf 9150548947436481200212) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819325111) (lf 1044943972181082182) (lf 12819325111) (lf 12819325111)) (lf 66527500755045) (lf 6711509003)) (node (node (lf 1335331) (lf 882780299661443080) (lf 1335331) (lf 1335331)) (lf 7047159889) (lf 16712122600) (lf 1116976278525476888))) (node (node (node (lf 352267) (lf 954862082686812212) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 7231844335302459260950) (lf 7449468967) (lf 7449468967)) (lf 122609976533143) (lf 3227961)) (node (node (lf 99516071190661) (lf 116553870311488) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 909817290051633188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510338081) (lf 3473779)) (node (node (lf 120409073885339) (lf 1117015860944076896) (lf 120409073885339) (lf 120409073885339)) (lf 13624713411) (lf 16040911055) (lf 1117012563415990362)) (node (node (lf 55528894341157) (lf 7010429357724455305228) (lf 55528894341157) (lf 55528894341157)) (lf 44535388921925) (lf 794689) (lf 963856087936139292)))) (node (node (node (node (lf 1106053) (lf 102258876825644) (lf 1106053) (lf 1106053)) (node (lf 11879637129) (lf 8559982881516640485388) (lf 11879637129) (lf 11879637129)) (lf 14966972615) (lf 3391763)) (node (node (lf 113261375783046) (lf 837769591349788726) (lf 113261375783046) (lf 113261375783046)) (node (lf 3691421747) (lf 1044917583902081046) (lf 3691421747) (lf 3691421747)) (lf 8120901717) (lf 3342673)) (node (node (lf 7896026202252887867526) (lf 1117010363385823296) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 909820588586516522) (lf 12416639129) (lf 12416639129)) (lf 1603338648727339044) (lf 5100634123)) (node (node (lf 86321998758028) (lf 7231799291609604079624) (lf 86321998758028) (lf 86321998758028)) (lf 14228693124) (lf 2023603) (lf 810731500105793560))) (node (node (node (lf 4630814725) (lf 981902372551442476) (lf 4630814725) (lf 4630814725)) (node (lf 1044936280432230536) (lf 7305676342096147333132) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 14698602707) (lf 3227941)) (node (node (lf 792721505079361672) (lf 8043735279319965663286) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1387139475112869924) (lf 7453250305681208459296) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 122610245066907) (lf 3539291)) (node (node (lf 31337759285257) (lf 963886874261880908) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015911211163) (lf 1071957873766629432) (lf 105015911211163) (lf 105015911211163)) (lf 127008828350631) (lf 116557292929088)) (node (node (lf 87045020344130017658339344) (lf 6494019600652427411464) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 5973352519) (lf 2023655) (lf 1035911484024553496))) (node (node (node (lf 1122439) (lf 9150404814656219037748) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 8781559983183671934988) (lf 26941055082509) (lf 26941055082509)) (lf 117112082825364) (lf 3244337)) (node (node (lf 15944596496403) (lf 1008908577555349562) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772698647) (lf 7453250307880231714852) (lf 31339772698647) (lf 31339772698647)) (lf 123710025162959) (lf 3359083)) (node (node (lf 828750302635278484) (lf 1117009263874310228) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738356228145) (lf 127550328864848) (lf 35738356228145) (lf 35738356228145)) (lf 16712016103) (lf 1008922871206674443)) (node (node (lf 11208532131) (lf 8560181037701221892104) (lf 11208532131) (lf 11208532131)) (lf 12101532535098593296452) (lf 16712007864) (lf 1116978477548273692))) (node (node (node (lf 80999653353768227677749252) (lf 7896161325630509187124) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 6272631657866327261206) (lf 12819243183) (lf 12819243183)) (lf 1108003719927611542) (lf 3473723)) (node (node (lf 117108525670533) (lf 6711509056) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 7305793449980110340134) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1843422) (lf 3375481)) (node (node (lf 119859250954395) (lf 136347495776356) (lf 119859250954395) (lf 119859250954395)) (lf 14161600707) (lf 16040911055) (lf 123152416636939)) (node (node (lf 98967120789636) (lf 666609716033650700) (lf 98967120789636) (lf 98967120789636)) (lf 1495239061920104460) (lf 3293443) (lf 85769021030428)))) (node (node (node (node (lf 1204359) (lf 117653516058668) (lf 1204359) (lf 1204359)) (node (lf 15637733513) (lf 6789122472035066576908) (lf 15637733513) (lf 15637733513)) (lf 6510223437) (lf 3522841)) (node (node (lf 2214731785) (lf 954863182198341686) (lf 2214731785) (lf 2214731785)) (node (lf 12282405043) (lf 7453232287984164061210) (lf 12282405043) (lf 12282405043)) (lf 6510288921) (lf 3473749)) (node (node (lf 18143619768341) (lf 119853881704512) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622837) (lf 882802289357127728) (lf 16711622837) (lf 16711622837)) (lf 1892455) (lf 7113900043)) (node (node (lf 4228128799) (lf 6789122469836043321352) (lf 4228128799) (lf 4228128799)) (lf 98531217821735768159698950) (lf 135255098540210) (lf 810731502521712664))) (node (node (node (lf 13221568645) (lf 1117015860944044076) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 8191120057635816423436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14698569875) (lf 3260711)) (node (node (lf 82814444134824463330082835) (lf 8265105215404137693238) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973740197) (lf 8560118000500578123808) (lf 101716973740197) (lf 101716973740197)) (lf 122060489244826) (lf 3342687)) (node (node (lf 48932092846089) (lf 1117012562409111628) (lf 48932092846089) (lf 48932092846089)) (node (lf 104466155389082) (lf 891820484265033796) (lf 104466155389082) (lf 104466155389082)) (lf 135805189808295) (lf 123154362794048)) (node (node (lf 87046201075363972785569808) (lf 792708306576998408) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 5973270537) (lf 16577781943) (lf 7896161310237346398232))) (node (node (node (lf 1122313) (lf 954862082686713908) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 6789122476433113088020) (lf 1433647) (lf 1433647)) (lf 52232641372183) (lf 3424565)) (node (node (lf 46732801187861) (lf 1116994970222952506) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 7453277329477995986980) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14967070927) (lf 3506539)) (node (node (lf 1269787) (lf 9150593984532266614870) (lf 1269787) (lf 1269787)) (lf 4362592289) (lf 1630363545429098570) (lf 1117009264881107028)) (node (node (lf 11476983971) (lf 5534689831825006821388) (lf 11476983971) (lf 11476983971)) (lf 58829979623499) (lf 16040845503) (lf 810733701947621404))) (node (node (node (lf 9664831620) (lf 8043744285419708792884) (lf 9664831620) (lf 9664831620)) (node (lf 16040452267) (lf 738672808166719510) (lf 16040452267) (lf 16040452267)) (lf 5973401685) (lf 3350935)) (node (node (lf 7822122132367603810436) (lf 963886874261880896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772813337) (lf 891803991053746214) (lf 31339772813337) (lf 31339772813337)) (lf 1843360) (lf 3506553)) (node (node (lf 18143888236565) (lf 6051162634893771505672) (lf 18143888236565) (lf 18143888236565)) (lf 8338874188302428700867) (lf 16040927409) (lf 126450951569419)) (node (node (lf 10847144907794593103878) (lf 8781316788803793485836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5436465227) (lf 3383707) (lf 9150548916650155622428)))) (node (node (node (node (lf 1597587) (lf 126450682822700) (lf 1597587) (lf 1597587)) (node (lf 15637880997) (lf 8560009903114404757516) (lf 15637880997) (lf 15637880997)) (lf 5839167571) (lf 3375389)) (node (node (lf 5436088337) (lf 100062269538358) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 765696604417376282) (lf 12550856883) (lf 12550856883)) (lf 52232909840411) (lf 3408215)) (node (node (lf 18143619768329) (lf 123152416636992) (lf 18143619768329) (lf 18143619768329)) (node (lf 1531963) (lf 882806687940509752) (lf 1531963) (lf 1531963)) (lf 61029808136231) (lf 981883680853491723)) (node (node (lf 6375596059) (lf 720650713075810312) (lf 6375596059) (lf 6375596059)) (lf 1035941177349128326) (lf 8121147447) (lf 837753097870065688))) (node (node (node (lf 11074183301) (lf 819754092523339828) (lf 11074183301) (lf 11074183301)) (node (lf 102266259726498) (lf 7453340366678639755276) (lf 102266259726498) (lf 102266259726498)) (lf 1531272257522515988) (lf 3309867)) (node (node (lf 14161191059) (lf 9150566945342316298294) (lf 14161191059) (lf 14161191059)) (node (lf 101167217918116) (lf 882793493800976416) (lf 101167217918116) (lf 101167217918116)) (lf 1826911) (lf 3391845)) (node (node (lf 101715094462613) (lf 1117019159478976588) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356244535) (lf 1044942872669519940) (lf 35738356244535) (lf 35738356244535)) (lf 9076843046387410583718) (lf 9060565056)) (node (node (lf 123705863905425) (lf 828737103596027912) (lf 123705863905425) (lf 123705863905425)) (lf 5436383241) (lf 8121032793) (lf 8265105198911463276568))) (node (node (node (lf 10268844169) (lf 98962757910580) (lf 10268844169) (lf 10268844169)) (node (lf 7449485359) (lf 7453250299084138692628) (lf 7449485359) (lf 7449485359)) (lf 103367511432038939215052822) (lf 3359031)) (node (node (lf 117108525670547) (lf 9150593969139103825978) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 828752497295687716) (lf 105015777091735) (lf 105015777091735)) (lf 53332690018385) (lf 3482023)) (node (node (lf 85231410240267290920763402) (lf 9150593986731289870426) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1597507) (lf 61030076833871) (lf 119853479051275)) (node (node (lf 15235113123) (lf 6124985642184786214924) (lf 15235113123) (lf 15235113123)) (lf 13826089154) (lf 15973728446) (lf 837755296893321244))) (node (node (node (lf 253969) (lf 9150566944242804670516) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 7453313350578433622038) (lf 1450033) (lf 1450033)) (lf 66526963769431) (lf 3408201)) (node (node (lf 84023517438318590189256710) (lf 1035944469373550656) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 66524279136281) (lf 1071947978161913894) (lf 66524279136281) (lf 66524279136281)) (lf 6778806339) (lf 3416479)) (node (node (lf 1279039888305635340) (lf 630578720528236552) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 6778626117) (lf 974931) (lf 702645109048705048)) (node (node (lf 15503515811) (lf 6493929530858903093260) (lf 15503515811) (lf 15503515811)) (lf 5302214727) (lf 3178765) (lf 9150620974244193681436))))) (node (node (node (node (node (lf 286731) (lf 100059853537324) (lf 286731) (lf 286731)) (node (lf 12416508069) (lf 6272586616372495335436) (lf 12416508069) (lf 12416508069)) (lf 13893198023) (lf 3260687)) (node (node (lf 1695889) (lf 9150620987438333214772) (lf 1695889) (lf 1695889)) (node (lf 1450159) (lf 891795194960723990) (lf 1450159) (lf 1450159)) (lf 6510288981) (lf 3457357)) (node (node (lf 118209782145171) (lf 117654455763008) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511056563710617616408) (lf 7305793452179133595690) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 57731139264581) (lf 102258474057739)) (node (node (lf 86322065875085) (lf 5903633718300100444168) (lf 86322065875085) (lf 86322065875085)) (lf 13222035588) (lf 1666396739890462770) (lf 1116976278525018136))) (node (node (node (lf 2483101701) (lf 981901273039798316) (lf 2483101701) (lf 2483101701)) (node (lf 15637880969) (lf 7453232280287582666764) (lf 15637880969) (lf 15637880969)) (lf 14698586323) (lf 3244321)) (node (node (lf 10805715081) (lf 100062269636662) (lf 10805715081) (lf 10805715081)) (node (lf 6863008549520194945170) (lf 6272631663363885400096) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1558295504352788506) (lf 3440987)) (node (node (lf 48932092846103) (lf 126450951569472) (lf 48932092846103) (lf 48932092846103)) (node (lf 1414162721943142426) (lf 909828285704781880) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 128108608413863) (lf 100059853537291)) (node (node (lf 53328528777241) (lf 7231871349203642138632) (lf 53328528777241) (lf 53328528777241)) (lf 5973270597) (lf 16712130791) (lf 981868287690801176))) (node (node (node (lf 188423) (lf 8264961099116549947444) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 909804095912099852) (lf 26941055131685) (lf 26941055131685)) (lf 14295908548) (lf 3522861)) (node (node (lf 14161240211) (lf 1116992771199942710) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 7010510435711887654948) (lf 1499191) (lf 1499191)) (lf 12913148743045081579550) (lf 3359079)) (node (node (lf 101715631349909) (lf 981901274113589332) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819325103) (lf 1071965570347958342) (lf 12819325103) (lf 12819325103)) (lf 7047274597) (lf 7114162187)) (node (node (lf 2617548835) (lf 8560172030501967134728) (lf 2617548835) (lf 2617548835)) (lf 5973352457) (lf 136905708339384) (lf 9150620972045170425880))) (node (node (node (lf 614411) (lf 981883680853688372) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 720658409657204758) (lf 7449600047) (lf 7449600047)) (lf 1108007568553951430) (lf 3359035)) (node (node (lf 117108257235077) (lf 117653516156992) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 7305739406784581795878) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510288977) (lf 3506547)) (node (node (lf 120409073868947) (lf 9150621011627589025888) (lf 120409073868947) (lf 120409073868947)) (lf 14161584323) (lf 16040911023) (lf 1117012562409111563)) (node (node (lf 10773132750418740527108) (lf 7231790286609372577804) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 44535388921869) (lf 3187075) (lf 981870486714056732)))) (node (node (node (node (lf 1204357) (lf 1116994970222805036) (lf 1204357) (lf 1204357)) (node (lf 15637815463) (lf 8781343810401557757964) (lf 15637815463) (lf 15637815463)) (lf 16040714439) (lf 3227927)) (node (node (lf 1187857) (lf 8486340043499488362550) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 7453205266386399789082) (lf 3959857203) (lf 3959857203)) (lf 5973385241) (lf 3375445)) (node (node (lf 963870386017198214) (lf 1008926169741606976) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16711622839) (lf 909820589123387434) (lf 16711622839) (lf 16711622839)) (lf 13134550210374361710628) (lf 116553870049291)) (node (node (lf 87971467526284) (lf 7305586267904576503816) (lf 87971467526284) (lf 87971467526284)) (lf 1630279) (lf 1859795) (lf 810731500911099928))) (node (node (node (lf 9463472261) (lf 1117010363385823276) (lf 9463472261) (lf 9463472261)) (node (lf 1044936280432214152) (lf 7453250294686092181516) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 14430134467) (lf 3162407)) (node (node (lf 1204243) (lf 954863183674900534) (lf 1204243) (lf 1204243)) (node (lf 1387139475112869908) (lf 792721501253402656) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 122610245001371) (lf 3162463)) (node (node (lf 31338296188937) (lf 981901273039798348) (lf 31338296188937) (lf 31338296188937)) (node (lf 102816351084699) (lf 8781695115361749106744) (lf 102816351084699) (lf 102816351084699)) (lf 135805726941383) (lf 117656804573248)) (node (node (lf 87046200935750735069642768) (lf 7453250292487068925960) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 7047094343) (lf 2023639) (lf 83569997774872))) (node (node (node (lf 1237127) (lf 837768491032854580) (lf 1237127) (lf 1237127)) (node (lf 1351106279510458404) (lf 5903633724897170210836) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 14295793812) (lf 3309873)) (node (node (lf 29139004497941) (lf 102261292793914) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307680295) (lf 765702101975515172) (lf 34638307680295) (lf 34638307680295)) (lf 15101321431) (lf 3391851)) (node (node (lf 828746454143238280) (lf 9150621005030519259220) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592313) (lf 1071984262045827152) (lf 4362592313) (lf 4362592313)) (lf 1908967) (lf 116554944118795)) (node (node (lf 11476967587) (lf 74772696924168) (lf 11476967587) (lf 11476967587)) (lf 12101532535097922191368) (lf 16577847519) (lf 6715425576528734748700))) (node (node (node (lf 81000833945388945089052676) (lf 8043735278220454035508) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 6493992586751244533782) (lf 16040468655) (lf 16040468655)) (lf 1108007568553853078) (lf 3506491)) (node (node (lf 117110136348821) (lf 126450682921024) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 882796791798988838) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101313184) (lf 3408249)) (node (node (lf 981886983818403986) (lf 1117019159479009382) (lf 981886983818403986) (lf 981886983818403986)) (lf 15235342531) (lf 16040911023) (lf 1117015861950873696)) (node (node (lf 1368103) (lf 666609716570521612) (lf 1368103) (lf 1368103)) (lf 1495237412451287052) (lf 3318163) (lf 1116978477548437532)))) (node (node (node (node (lf 1335431) (lf 119852807749676) (lf 1335431) (lf 1335431)) (node (lf 12416589989) (lf 7231844329804901122060) (lf 12416589989) (lf 12416589989)) (lf 5436448785) (lf 3195163)) (node (node (lf 3288473609) (lf 963870381587300406) (lf 3288473609) (lf 3288473609)) (node (lf 12550840499) (lf 7231889373497756303386) (lf 12550840499) (lf 12550840499)) (lf 66526963769369) (lf 3490133)) (node (node (lf 13745439023113) (lf 1117012562409111616) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614280857) (lf 882802289893998640) (lf 136901614280857) (lf 136901614280857)) (lf 61029942616135) (lf 98961147199499)) (node (node (lf 6375612447) (lf 7231844327605877866504) (lf 6375612447) (lf 6375612447)) (lf 127008023044291) (lf 2023543) (lf 9150395792063801491480))) (node (node (node (lf 10000375941) (lf 136347495727148) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 7453277316283856453644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8043744303020015894674) (lf 3309863)) (node (node (lf 10134659219) (lf 8486466144289054965814) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 7305793446681575456800) (lf 101716973740181) (lf 101716973740181)) (lf 122060489179290) (lf 3490145)) (node (node (lf 84628054252200188107210772) (lf 1117015860944044108) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 102816283967642) (lf 8560181070686570725444) (lf 102816283967642) (lf 102816283967642)) (lf 9076870068535266394310) (lf 123151745286155)) (node (node (lf 88521223381137) (lf 792708307113869320) (lf 88521223381137) (lf 88521223381137)) (lf 7047012361) (lf 16577650871) (lf 8265096191712208519192))) (node (node (node (lf 9739988966106397196292) (lf 963869282075672628) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 7453205263087864905748) (lf 3288719403) (lf 3288719403)) (lf 103367511432038939215151174) (lf 3473717)) (node (node (lf 99516071190675) (lf 9150539925943575281722) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 792723700276658212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14967038159) (lf 3539307)) (node (node (lf 32437539397651) (lf 1117010363385938006) (lf 32437539397651) (lf 32437539397651)) (lf 35737953509409) (lf 1630363545429098538) (lf 1035945568885194763)) (node (node (lf 12013854883) (lf 5682263784414951669772) (lf 12013854883) (lf 12013854883)) (lf 58829979639883) (lf 16510730462) (lf 9150395794262824747036))) (node (node (node (lf 10470162573) (lf 8486466143189543338036) (lf 10470162573) (lf 10470162573)) (node (lf 12819226791) (lf 6494019608349008805910) (lf 12819226791) (lf 12819226791)) (lf 66526426882133) (lf 3547567)) (node (node (lf 7822230220957683957892) (lf 981901273039798336) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524279136309) (lf 8560199068592405823526) (lf 66524279136309) (lf 66524279136309)) (lf 1859683) (lf 3539321)) (node (node (lf 18143888236557) (lf 6272523563778688778248) (lf 18143888236557) (lf 18143888236557)) (lf 1613893) (lf 1908913) (lf 136348502524010)) (node (node (lf 10847144912193109417990) (lf 5903633720499123699724) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 5436465223) (lf 3178761) (lf 9150566931048665137180)))) (node (node (node (node (lf 1597603) (lf 7114063916) (lf 1597603) (lf 1597603)) (node (lf 15637717129) (lf 6272631652368769122316) (lf 15637717129) (lf 15637717129)) (lf 6107603027) (lf 3440925)) (node (node (lf 5436219409) (lf 1035927976698970166) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 7231952423892539605018) (lf 12282388643) (lf 12282388643)) (lf 50033349713947) (lf 3424599)) (node (node (lf 31338296188951) (lf 1117015860944044096) (lf 31338296188951) (lf 31338296188951)) (node (lf 34638576050203) (lf 891813886658396216) (lf 34638576050203) (lf 34638576050203)) (lf 108203214782563847118798918) (lf 98962757812235)) (node (node (lf 6375596055) (lf 6272631650169745866760) (lf 6375596055) (lf 6375596055)) (lf 1035945575395639430) (lf 7986798679) (lf 9150422813661565763608))) (node (node (node (lf 13221666949) (lf 819754093328646196) (lf 13221666949) (lf 13221666949)) (node (lf 11678343330) (lf 7453367388276404027404) (lf 11678343330) (lf 11678343330)) (lf 12544182333624451366932) (lf 3375405)) (node (node (lf 10403111059) (lf 8486511180285328752694) (lf 10403111059) (lf 10403111059)) (node (lf 101167217918100) (lf 891800692518862880) (lf 101167217918100) (lf 101167217918100)) (lf 53332690034775) (lf 3424613)) (node (node (lf 88520954929289) (lf 136347495776332) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576148527) (lf 8560199086184591867974) (lf 34638576148527) (lf 34638576148527)) (lf 9076870068535266164902) (lf 136347495432199)) (node (node (lf 88521156264080) (lf 828737104132898824) (lf 88521156264080) (lf 88521156264080)) (lf 7047159877) (lf 8121032761) (lf 9150548914451132366872))) (node (node (node (lf 684626317392527492) (lf 1035926877187342388) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3154468903) (lf 7453313349478921994260) (lf 3154468903) (lf 3154468903)) (lf 122609976631495) (lf 3408183)) (node (node (lf 117110136283283) (lf 1116994970223149114) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642841255) (lf 8191183121224739258404) (lf 105015642841255) (lf 105015642841255)) (lf 6510338137) (lf 3359091)) (node (node (lf 85232590957989897410068490) (lf 1117012562409193562) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 5033730115) (lf 61030076833839) (lf 1035947767908483083)) (node (node (lf 8338730055520019054755) (lf 6272559594774731063308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14631420107) (lf 135255903944894) (lf 9150422815860589019164))) (node (node (node (lf 253963) (lf 9150593965840568942644) (lf 253963) (lf 253963)) (node (lf 11215908654132681342992) (lf 828744800714293270) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 53332287348761) (lf 3490121)) (node (node (lf 84023517546408279848181766) (lf 116555346772032) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35737953542169) (lf 7453277332776530870314) (lf 35737953542169) (lf 35737953542169)) (lf 7181492323) (lf 3383707)) (node (node (lf 1279038238836817932) (lf 5534689829625983565832) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 6778691653) (lf 974899) (lf 7822122132363240767512)) (node (node (lf 12282355879) (lf 7453160222693544607756) (lf 12282355879) (lf 12282355879)) (lf 6375989323) (lf 3244301) (lf 1116978477548781596))))))
set_option maxRecDepth 524288 in
private def p21376 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1562607c0ef0891303620f84a6981716bc2ef4c0980ce100433b4c07814602321a1c31f06853016526851d1489300e21684b2980302fc0b444ad895a2d6a5ffc5af0bb12ff6062829702d106561a8819501292fee21684c909652fe605c818302d12fde0b4816d018e12ca5fac5290a5e16525f9c36f06da1652301c06504c2180a5f8c4cf09d92fbe35f86a709412fb62688beb8ad2175a5f4c13d0c8518be0e380270c5e07ca552c29505792a8e552851d15452f9e2d784cf0bb52f960a081be8c7b097c0e58065009218f25f1c04f01192f8627c851097b7126c0af4bcd816e04425e5c367071117e62fc81ae978310341cd4bbd851e0c8a5c8c41d0df92dc62b5808c870b0d8c1c24b6f803e0e1a375c6710b0d18f63048bc30c7a1baa5b6c2c706951bee37d834a8dd707cc11c82c70dd507460e881ec8dff0d8c1ce46fd8bda194237dc27b0bad1be62d785d68de309ec207808c8d431a8430646eb863a0d2a374c363070d1b9e2f985868dcb0d6c04a436786d20d9c2ca46e3869609ec176c5af099e175a172c2e50b1a0bb236fc049178117f602485fc8dbb014c5b646b384b61aca1b0c3ff06c11b6e2a18b708db30f1c5b74057808a015a0aec06302b907ce02481f2846f019411b415f80c6057a036c06100d90e56025839483f301240fc41f7809207da080c047020103fe02380fe87b3019c1ec423980ca08e235fc6f10dc51a7e378869e8cc31bc433046b98de21afa05ac6fd0169199637586648c5b1bac31646778df22f6a338c6770ce1196e33b865a8c8f19dc32346238cee188a30ac6770c291ade35c86b68d571ae435546a18d721a8234bc6b90d2d1a2635c86888cff1ae433f46218d721882369c6dd0da51b2e36e86ca8d0f1b7434346c18dba1b022f6c6ff0bd91b3637f86cc8d8f1bfc36346758cea1b6a35ac6750d691a3633a868c8d631b6435846298db218a20d6c6fb0359161e37485868c1b1b9c2c345f18dca161a2f6c6df0b0d02d630680b4801717c400545eb8bda002a2f4c5eb001506b62f4800a812b025402281ac96d301245de420580a208121cec0530739043e027810e8223013c088405f809a017a086c04f0219042e027810a873f014c1cf43a180a60e821cdc05307352d562d38b9094af0dac5b4464b80a22d52303c25700ca181a0d6c1ad00ad190e05b8109809e042231dc64d050518de36e86428b53013c09f810882ef16a42e241758c6e05dc0ba89ea8c6f28640bc8a568c37192c31d43a380a60e8a303cbcb046d180630d86368bcf026c0338bcd09d2179c30041f5809207d2040c60701012f361fa8bcc97bf0a1c04646798c2e19e22fec5fd01012ef612f8bbc8d031bec340460f84d2023207ec0810c1e03f25eec0ab09e9182e305808097b718040404bc1978207d2370c6fd0dc2161a013c045004e015a359c351050517f62fe81f68ce71b643394635810218d40d9463d8d6618f230dc6b30c35180e18f80810c0605720d6c5f9035908d603282348cd31bf43344bd98fda178c3ff46a58dfa1a92304c60901011a4637e869097af0a3c1574bd5851e0c925e9c28f05592ebe0508bae97a3013c16e81088c671bac31945f98c4e1bac2fc4bcf808e020430781008c9319241414bcd813e0202333c6ff0ccd2f2e31d864b05010516018814497772eec1404bc78a1a2f162c38bc50d75193e37d863a8bfb193c319445580921152037c08100de180437c85fc975f00bc03946058c0a020233dc6eb0cf511560e581f486c30d8422a83948c971bec325460f8c1e193e37586048bdf17bc32745f780ae02045d785f68c331b6430c462f978e18ba30bc6fb0c2d2f2604086038c2e1bec30145e78bce18940d74635975e1892308c6110db218d25e3c6f90bed2f1637f86de978717bc31b46cf8dfa1b3a5e0c637010217bc3044bbf84e609025dec1cb03e52eee0408649175f1be430046638ac617622f9c5f30cc507665d7866683af075c0ec859497730414175417b82b205ea329c6fd0ca52ede2cf839108ad2ed614a82be862f038418b465d8dfe197218bc297062e0afa5d9c1b701c606225d8c42501c611225d7c6ff0ca12eb614b80e9057d2eae20f843c975303ec16c4ba78b4a2e62371c6e30b0d2e9630f86938de21a4a351c6a30dfe18725d1c5a50bb12e8606380c50b29171e2a885c68beb17d435184a0973f128c192866f8d561ae43374b9d8d1e2e6e37f86a2973315442e24b978b0e1a9c37886e2972b115c5c9c68f0d371bfc34d4b918a9a17125c7c333066a0a8c11f4b8d971216525c5c61f0cab1bc432a4b89803600742824b8783ba09d411f4b8584e608f25c1c271047d2e0623a8b7f883a10ea5bec00f003a0e125bdca41049a2c5a5bcc333066e073c5bbc273047d2dd6232845f01912dce203836b07c52dc65b889cf075e272a5b8cb6f13a20ecc4e44b6f878a0eb44e64145809a029c0a2805e96db0e74291c5230a4a16525b5c2970579074e044802083a307440e9859496d3014c203839a96cf10241f14b65817a10da5b1c5890b1e11aa357c5af12a910661fa84188b931be4357446f8b4a1722234c46f0b1611a25b0c27504812d7e0ea823c8d7b1bf435e4b5d87aa129a5adc0c702d52d66214842b00412d5e148833d06452d560ea827104092d4e25f842109412d4624084931209) (ReplayFast.packedGroup 6 0x1634198470780c2019439487070e8b0794128472180c6019c20d8427094e1d6a38fc1650a051c3638687448e3b1dd40f28c1d0dad1c3603080650e1a07943a3825118621dd238dc29d05cd1c5e0698c968e0b1c8438f87750daa1a2403380610e2e0fbc38280650dae191c38d850904a11c6e38f87210eea1b4435c84fb0e2e142c36a86ab00c6019c1bb83810e36111c20d8427094e1c720cac33b19d1009609480250329342614b83329a0f16bc21684d308cd31262698c488f170c14180878a9a0b0e046354cfd88ee107422d477f8efe12343c04abb87622eda36dcabb0db51b6655d89d10db2274a55dcabb19f918462db846505d503fe30880fe9707071c13181f28a07109c25a43e58a0600821ecc35f07ca0f62266c1b9184a133408541d583aa2e0a677c263059217f2513c5af08cd266e4cd88f908ee247a4cdc47308fa24020e6c1cd0409266623c847f090a252a3b7c03500bd18b628e8cee8bff133c66b42a9883e10ea0f3c06100ce289a036c24d038e096403685ff0c5a18cc0f381f305520b1c18d406d849a01b239ac76f0e69265e4cb899b074a26624c8c3a5132133ee1d78cfa9a07071c0f94b5784662d5a594c3b116512c7e1e38b1e976f2edc59a83cb166d2ede1e083c316912aee1da83b1076e2d32006cabb176e0032680c1cb0dbd33d60f282b319e7328c2894bb7876a0eac1d88bb71671003655d80530032003467983c1078e0e1c5994cf380a62d0c1de8cf488ab097c22a46ff8b6e1bfa55dc053009a2aec4e589c907722edc4e04abb809a2aec4e783a519e52aee02683ad074e2edc4e14ab78b4a1712027c5b1009d17e655b83b11575009e2fc802699ff0ec459c476f8bc61dba67eccfd078e0f245a44cfd96860f2c5a24cfb8752270a67cc58f0b1211b267bc653056514fe29f85890a7533d65db8b3488af16142bf845694a704745294cf1838e33c2679cbb713890226044801907b931ee0cc8c7a8e8317842f28740996b07942894bb7803200341c3430f861e2eda21fc5a3083a32d421f4aab89f2142a53ac5ab0622171a52ac6fd0559294661f8c4e934b29d44d2811d15550c6618c846e824f261c093899492ff047c4bf4a4f822a262a0fcc1f9025e04740948a5083f307e452a8123149d07e608b812d14c504060fc861102012ede2d585ca80a3194c157404f80a2013c1a2829d05dd1a862cf86a1176d33c612c86de99df09940fa4ced83a60e72675c40f07391de63c0877d06021de2674c5b10bb1339e1a6828299cb12740af4ce3808e067c3044073814606140394ce1885e337e1b9859499bb102c1b983dc99b71b4c2aa4cd98da61aa249cc6cd0ca1141e328865b0bda1bdc28385c28d4713ec27f893882fb1a8c0be4cbd80d632f266bc5630b5a175a66ac42519a716dc2ca4cd18b560c3c2e34ccf86fe324627d850a8afb15f42bf8c90999b0c2c5da4ccb885a12cc621847099930df42a5850a998f0dfc61d4cc58a8e13e428583eb19871a243614cc18b6e119a620c4fb1882155265fc4fb0d761b342aa4cbd83022e942204cbb807601e265cc4fb0a1a30fe61f86c4996f0ddc2254ac785962b1a65ac68f0d361162331c5ad0cc532ce19d85d89963032c21e4caf8ab61772656c38119571834654c6970875329e34b860c994b1434651c6c10cad328614680cf055d302614682ae8c9330243244c9f89f6143264ec55b193713ec119855699330f542504ba98b462ea264bc41d08f210f25c9c5a301f611e40688459172610f264ac4fb0466324e1ea8558992310f4647c2af191b196c34c4c8b88422d72644c4bd0bb5321e25e84a2990b1b04285465f8cd2197a641c4cf09e5320621684d3097531fe01d80748dff0414212844708d611b420686fe83b7076c0ee859498fb16540ee833698f702cc07e467780ce0ffc33b41e7838e079a63cc0e50589137626e84c498ef02ac046423d84d2073c11e4c758066017a638c1c318e20bb2639c42f08c60dbc2ca4c71838631be2ea84ec98db10b46134c0f884a303a635c4fb0a210f9e1f383e513cd31a634986d098cf27bc09289d498cb103c2eb42db814627b216ac2d50afe0b6a631c3d514153186299820482bb0664059815c98bf11ac2368053081a023262ec273011903f602380fc98b70104010461b8a0216d42ca423584ae09fc30d8234846f095c0e48247046d316605f811098af10341d04c43880e310a62ac32d04e60d2a5c2c32d1709314e052807498a300bc03a4c4f89f21432626c6c70d752f1e27c8bc69897038415f4c49885a12d2623c0b902d13116213844698870dac1ce4c418a1630ae35c86d0871b30ac1f743838706004c1c64c3f8cb60ab261ec427089130ee34886bd0a16160421d4c39884e113261bc425089530d6212844898670a541604c318d9a18fa617c1d917ad30b62db810505d130ae3668682985316dc082846a984f059425a4771884e12ca254c4a90d521b4c3b8476b8ad615a439dcc2509e112a639d876b095213b2612c1bb0119308e05581be9843188c0be875f834613c23abc0ef058512a60318067097a132c267875f0eae10842544c1f81aa05fa60ec64704a1306e25e84ec8c3b199c30e4c198cce0c9a60bc6870d511cee2f2873a982b0a3c1934c13839e08fa3bac06700ca30423b8c06700ca1dc43ba8c1189f6)) (q (ReplayFast.packedGroup 6 0x1562382c6bf0da21562372c37f1701171e17885c68daf17942f189688d670bcc604464585ee302231fc94b0bc623e2314c5e31239183e1bf8c6a8c070bdc45045fb8bca17844804541810a091400d81688a7716942ed44e588fa1ed2271c19b0c05138620583dc89bb096c67344b1885a30a2254c37d19890f6604f828286870fe426e426184c20d0a1b0c59106650aae2cd8cfc84330edc67d41e7833a33920c3c26d18ed061620e8b928107026c359407b80960d82038c3f507b1018613c8c6080af0384666402784e22d7a012c025004e021c03b80750e1e004c1f04027804a0f7c1ee870f002601e2012c073030a01d2000c00100c60184033807114160194517802703aa079c012808b04820cb42ee806700c215c42b2840f149612a428d8a44804b009c0008071004a1c1432282ab043201840328067145e07540318a0b0106021411f82410022073c19681871446015c144870b184a01ea012c06300c2019c5058065145e007c11f8b8500490aae0008071004e0aac030800100ca019c0388a2f00c6282c0138085047e090400d832d02d612cc1b6c58b0bb50aae0338061148e018c50582ab148a086400e836d096605aa10cc06100ce291c15582191489118e11f827504d215e210cc05300c201940338a2f04320f6c307857887b7153c1ce42ab80c201940338a2f03aa0e3c0f3806700c20ec44bd804d04323014254854f0a7d0866030806700ca1d6451741af87be0f742138365089901c63828027000201840328071035e0f6c2058407146228b41558a1f04320ec44bb42ab80c201945188063140e28d41d8897707da28a415589df0306284c27884e30e2607943b443db80020194030802700e206bc1ee836506d628ac516806100ca0e9451841af80c601840ea80f70116102c203823f0482007c0ee83e102ca12d45028a0f1412162c2a040f787be0f7400f8371184e090a038c0710e0a00040308065146203dc00983dd0816101c51683b112ee00cc0188a1f13be0aac1f68a2881ef0004030806514621c140318a07035e102c2038a2d076225dc10c8a1f07da28a415589df017205ac07b84b107b60e1c2234219843e08642bc43ed8442089c2bc41af80c2019451883dd06ca0dac51583a5145906160088013047e022c1ee4071804e01c411f8241003e0f841ee8095881601fe2eb85dd0b160cb425a407184e6009613a85dc80031c1401380950002028c27880a1014a0214322806700c20194012807100fe2c445868aad09c61c4c38e876880ff021432281d5047e090400f81cf030e015c03dc06700c21c3434183ed0c7e019429d84e10e261d143b4405780c6019c0328b9b0d9a1dd42ac875d0b02129a012c06700ca32ec03c8011047e2c244d783bd16190006322870d00ea00dc017807702e601ec000807f00c6019c032802516222a6c4d78a5d030a2ab409480570bf618a427281ae804b01d400881d5047e090c139827504d201dc03a802f007200dc0128c7f00ce0184032857908c611342a7859309520ccc27f81850dae156427886d50d121aac1f684e10e4100960b9806300ce2a4c56a89a314b62b840c280251551118e033806100ca153c25484ff0dca0e342ac418782ca12da04ac705004e025404383df07ba007c009836506e212d40398079030e1134382807903da118a04acc7f00ee01d40088013007202541f083dd011608fc231470f82ca1c1e25a8593066d118e386806300ca118c3728a9115a62b3c0c284f1154e138c3b483810e991b96372837b0e9d1b960f2870e88c7018c033806100ca0fbc54b86830d160594333864708c61c1a322c70d00ce018403287150ee60794128863f0c8a2e6c34483ef06ee0e043a984ed0eda111c21284270e8d118e031806518290256009803718720f82039c085010e08fc00f83dc804f1c14386806300ce018403284bd004e1c543b981e504a218fc3228b9b0d1212941f7876306ee0e046228752804f000403f806300ce0184032875b08c62a6c5178027007201d4629807900e6028457f8173030e2ab452e89af02521b92013c06700ca0184517802701422c344d783c7161d009e0328067159a01845178063153601ec000807f00ee01d40b98185030e00bc5568a5d135e04a401385e50129118e3ad8705097a07542318085047e0904008801f039e0a2429dc08700c6019c030853b03ce282c511832d0e16029c115854f0ae212a41ce8c048a77021c0318067014201e436b8a950456153c2b884a9073a2a8a231c70503aa1d6c03380610e72079c29d8767039e118c0f68a4b006601044bd83c3147d14ee030806703aa079c2bb857304d2292c526823f0a32005c0ee84a90c1e103429d476783ce118c115804d0af210443acc27501191c2e0338061147a28dc50c83510eb21c2a231c06100ce153c2b884a9180a014c62b840d08c631742ec473983aa12f403b8075002200bc01c8243047e09cc13a82690dae0ccc2c685d88daf0594031806700ca08ac2a78551095213fc2ac86d70daa191c3558739094a178c3b3475b80c6019420483dd07be007c009836506e60dac257875b152e2a641d28a9c8eb7018c03081d5048608fc042827304ea01d41998a0f141228142c685418a3a1504254470f87021c3a39cc06100ca1c2c3a287388eb3079439c474780ce1d645a987628e53) (q (ReplayFast.packedGroup 6 0x7945384a9d853a335254cc09507c200740b983df02d6007c045823f17d6163419b4a93878a0efc1d98b3290d3195435c82b110d21442517c427088e30f41b2803f070d289e2f287f8812b009438f809509da28bc0128427144e13ec04a8b8507a62a644798a9310412a66012842709da289c27d8095170a0f4c2f28835126e2a4e0f2806b1546296e1bb844694970bcc4054a27812a13b436a49a38b66165204ac4ed170a178c35185e119ae287c40c891b012a226a434c37701961132359c0cb18791aae213860d80820b6601e844c804b1acc16c802507be183438589508c1b0b6435985f38bc623fa16cc02507be1c2c16c45dd8842209216cc6b310d2268c48086b3143e22541468cd711fa13fc17b802511f615142ce88f707a60f7c2058beb0bba16bc19d88f5084218342c385ed0d5617cc37684a105b2114c2e149a390d21acc0128a1f07be2fac2cb85af0bc625244a688b1128a13ec14682f30842161c32d82ad03ca20aa453c5e51295220614e833890d30224359c0250d661c2c1ef46b389da1aca401c28d14a91ace359897a8fab107c3e547d3883a1f2e1bf8747999e32a436146b389da1aca394c41f0e1f10744a9470785e2150c2e646d592ca179449246b3943e335c01283d307be0f840458beb0e16007c2c685970b5e1db411f833702aa1acc27d86d50e0e1d1c2f2895d1182107c4d18c0c8e0f17842f1847712091b5636a8747145a17941c0871512b91b562f085e3121e1a2c47546b38d4625942f287468d4717842f189188d170e0438a43ef8d0e1b4c6828ad307dd1a16069843c8c8b055411883368c470e0461d438d8406292a13ec0cb056501ce0358180804b0f4c0128cd7143e14ec03f827d00e61f4c07b87f284fb21c407b895080e7335c04480f7129e22c4498882b129a240427f81e500d62b3432b86c100e6150c62740f78bc6204c47d88fd112a02560f28545051a0bdc528408990e6178c42a40738c6e1b4c129855504fa156c2bc402587a6335c29d807f004a01cc5ec8a9d127e25b4311883a80e71a143ea402580fe14ec50f8073071a009404487fb0fe21f6c3f781e51a0a328c56640898bc62a4c3f5407f8e1e025407b4025943e009404483d30c8a208c3e6870f02ca063403f823101961b52322c5e30bc21f2c03f8818871b14ec044876d00fe0b5e3eb85e30fa101fe387876b00fd01ce039833b0a76287c66b8a0f07a60e3406a82d70c8a1a2c27d81e50c46229c52d468b81aa1a8c03588028c8b03542f1886909f6188c44042d781aa191441b8823101620e441084fb07020a3435985a105e6195c32886c10da6197464882d70aa919162f18645085a289a1c6ccd7183a2a643b6886b11060e34035838104620fbc383868b02aa3082039c0890bba1ca4205856b00e6023260eca99100914ee2d2853b0e16175c1ee8cdd06e212d41958594972308c46084a3581aa28d46354a3194621b0a322c0d51042207440388150c8a167427f828d1721305627f8bdf851a1bf43594b9d89fe2e4e14685a10bd92e16276876c96cb0a341564b5f8b6a0baa588c42d19812c364608aa910692bfe144808c8e2f075438d45cb991e1c5a2dfc5bf0a1915362a685ca95c30a245ef4ad58a96333a569c24b18212b3e2d285d6959b0a3417982ac95530a3417981e505592a9e61f851095271f8454987d895470fbc6618510953b2a742f188f1103e188e1c0806b0c452a762f1892294b713ec47988931022169414681e50bae0ac42ad8cdb0cad229e4548a2d127a0a3417985a1055a195c32886d30bda155420e855b05da24ca442c28913c1200e06a8a4d12d6230c27f85a1051a200c60446a38d4624ec44285a5153a195a442c8a70d6623b2440c8ef112620442a2864503ca3292434c0d5113a206c4768921051a1674322806b09fe200e32886590bda188452d468590d2200c4408885070201ac27c83ef0d0a1ae428585430a8a2adc4444a9d8da62a6e2eb855b0aa92a662f1885310ba200442f806b0702151454bc3ef1986324254ac03900f12a4e0f2828d15230bdc61f8d0494bb0dc466f462381aa0fbc342868b0d26188c2208a5b983e106c0aa84b4949b230c1798924871b2014441838d10d5292e2da871a871b01ac1c0838d1821291e5178a458bc2178c3f44a3f99460ac251ac6c30d8a196c34b8a350561180e1808602946b16142204a318d2e110a4bdc97b0c5317843144a2f8ff217943f746d58daa247c4608965051a0bcc6088939055d1b562f2892518220e0436886d50d261a2422184e707d528b64798a2b8bca24da16bc51905ad28a62ad833b0bb9288e20a84a8943f0d142d885da94330e045bf4a0f86d6101c1ee47298e52176a505c5af0b291d3e04280870e9d28261b28446940f1b4435c8c90940b02e4079466f8cde0c9a4d7c5fb0c7d1d1e48b8929123e2434451841f0e8d268e1468b9692f724ac2f289688edb1db43b9c5e10bc6216a3b6c87f0bca218a3b4c8890bc621823b3c6d318211d8e646843a8ebb0c0417b889c8eb710bc01047538d2e1b0a3a7c245003e0f8a3a6c2e9017e05aa3a3cb53051a13fc5cb47398dde194c34882af0b0a10f2390cc6908791c765b285948e1716945f546db89f61c2c66746d98db61b6238ac41f181a2e7421d471381aa034c3be470d982a07645e9470b9856) (ReplayFast.packedGroup 6 0x1b04682893687df137c5d3896909f6252c4cd8c6d12ba20d46a183d50702139c0aa8c0d0d4e1aa435c83ee89cf0a5c6928969066e2de411882c30ab2032c36886931a45137e2f08ba71b122e9c4cd8c6d0bf6139c5c285e510c624ac0f2841f1b1a137c47983d50bea34126c6c8f30ea70e0468287530551139e2f084e69b1715ec2864721852e2de419b82c30462032c3904d898bca2082273c29718da2e9c4bd85e5170a107c479871507aa0e0426f84e707d612826c3c2f105f2312c3e44a07940e35626c2c2fb05e20bf462587a29af70bc46258d7a9a9b0a3417b85ed1956141c37682ad0a12170a52ac28d05ee2952654cd650d4d266e5d38d4d133625ec31f876d09f6361461d8d870bc632a440c89051136079420e88029b0f255420e8d809b0b30ac0b28c769b0323046b68b0c933735345d385fb12f617842f2876d09f624344cd8d81122e31dc5a9c8a3051a2d4c1ea8a2c9b0310740b28c2b11e6228c1c0828d1aff168c65545fb974e17ea63bc3450b6231dc50f4d4d974e0a5c6a68d7f12f6350c31f8d810bc625744aa871508f21f0c6c1c3131895360648e8905133635a23dec49108ee1ef26afc6bd0d22327c6af843c9aff353414b8ba70bf617842f28917121a24ac479899b0e2935f62d187069af70bec17c87ba9a9b0a5c5d381651a122de419b8bd916d6075400b8d7b083635344bd807f1a8613542ea8c5d07da0a2411585431a3a351431f4d4d9af6106c5d38165052e2de45b58bd9002e0cdc0ea8d0900fe13542ea8c5d07da0a24115854312f635342fd4d7b82ca342414b8c7d0ba6309a6bcc3d31821296e32b86c114b631aa6bbcc8d0881352e6a58c6a970f2e1c328470781f61c1a6bac3d516a535ce34b82a89aa3328c6354a9983ca17c2383ca99094517c614684fb083a168c2c385f10cb61b041568707193d305e3a98c6a87d7305c1f54b538b4610845a946fd9126239c42985a308420a3437e8d508beb17d435d4d5787aa355a60ec29d183a1c6a689c01b1a2535c60f2828d0842168c37e8acc9adf1aec64f4d6d8b4635ae14686fc9ad3243c38a88ea9acf0dfc65542af81a60aba6b2c28d0b461afa5cbc15503112d4e5cb8b529ac713e43704d6183ca0df46354d5f8196078416147218e4235626aec3770a21356627d855684a307941288d59193d31f663e8bd89ab7079465a82511ab3191c3624cb983ca32e2309c6530c252a6654c84589aaf30346aaccd90aa92a9e220875319211a0e1ea8acf0d060faa45dc547189d20c645d883105e607945534d5387aa0faa6a8c7a11022224c17a86b583ca2d92005c6b500152ade2a18ab687a31b0c33f83d097230c54237471587aa0e0415487150d2a05543698b91066d353e077844f058601041b383869a9b121c3e541db97b20cdc00d81da9a972e6c35d443797e60e8a0edc01f086e076a567cb9b0d9a2b3a6a4c3810552351e3a985129a8b0e043a34d43945a35062f188ea9a7f167c20e8caa80ff059403f84b6974710241ef4b879736128a01dcd3500760632567c3d516ba12942c084bd0aaa156c56745cb81a6172a188c29d068a323c56f8a1f17460c445c38461141534f620483dc97030dec5c04a9b897a2a6a69dc55b0bad34e65c285e10bc6243a69bcb9716b91a1e20f83d5090e0dec20a843b07d61a1c34a45e98c3217a269ac189031a028c03a4d33883e2d72698cc8f15be16c41a2829d143e33a42b48b8709b211842ca4d2f806a08aa696c37b11d131b62698c6c9a570c0444a4d29891e3482423c85b05f6211a693c49311f134964ae841f1295348e220894a9a431f0c24387ba8f13337c3c4878d05f61e5a68fc87310aa0bec4204c3b9876333268ecd1f090e124c68e4d1f9a42123468f4d21928212044a54cdf99b633ec66f4d1f88ea255268ec47b1289346e0b08b789767038c5d98c7f0319346620884d89a2f10945054d159a1e0084689c16117b11c5e61581610e2d344624c84810f791c5e0858c8e82830d142d88c8f0662050438b4d0f85460a940104d0d836e063c050814a9a1716742cd889699fb2dcc3854cfb86020bcc17f879a99bf337c4514ce78312063405181c299cb038c0c68bd91766004403a4cdf85ea1ec266dc2f706060c043cc4ccd91820bcc48f4cc584ea1762654c59b0b3a22d2647c29d068a16c460e82ee98ef136420885d898d3022c26c4c6186622e1c2ca4c3f82aa2d7261dc2f70602226a618c53d0a72103c1cd43118b560a74198833303aa05841884c2b853a0d141994c1f84622b7e14e834506612b4e1b283e095331a7c3534a09830605aa29dc4ed0a751c2e08484708a7714ec01283df0e1625ea29dc4ed0a7600944bd40959946313a012c095004a0f841b88a08812b14ec04a46af81f627da188c2ef0e360c44085409589da1db404a83e1003a0f7c50f8beb0b5e04442c68a9906ca0dc4009801f004a307c22680e3063607b436a8b850d5e17943d888a3121a208417a84bf03ca2b7a357c91f106a23043e186af05e62b4a610c833122e2aa445e4b0d961a247a60fc3e1003a05ac00f8bd8970b25742f2891695332a645c24c1d83aa0cc25ecc33716ee0cca54cc095004a2a641ef83e1003e0074009837106ca13b450f8beb0b5e0444522844d01c60c6c0f685e30bc21a8c44d87a9120a206417b8ad381f6)))) (q (q (ReplayFast.packedGroup 6 0x1a6c30a851103c2360c16187c9019603ec09b81db08b10b562d685b10b4a165c38a8933115224f416a8d8302aa16c42d288a90e961ecc6be84bd02ca13c40c182bf058608743dc42d596f20ccc39082bd05860cec17880cb01c210f43d9868f01f6197434d82d4862f169431f85b11a2604442d68597128a2544480893110e622c44a784fb07aa35ec18b815516ba1a9c35486610d3e1b4c60885550462360c19887bb067603ec16ac2d508b50c5e2d685a5129e16c445889510b2e06bc5bc833317b20cdc161833b0ba2007c11880e107c230443dd86d101f6198434f845b15160b5628e82d4862316c42d281af02ca245c4b1894910661d944a98935117a13ec20e83811a8a1cbc21d854310fa1a6430a8d830f721f0406582f901f610fc09b81db897a1d7a0a0c16506220c5c31f81db0bba0504341c683107624ac49f88c707021d8c554468389f61c54479882312661cbc45445dd82ca25144158951120213ec39781411161076e18883170c7e06bc0b285dd03b6055443886830e2a0e043bb843b0e6a1c6434746838e9621d22f8c86b0e2a1da22eec3170c7e06bc0b289450eaa21cc27381db1162055439a84bd1afa360c3dd4317835e05944b1894910661d944a9893509f610741c0843b0d2a1b0428881e103ca21f427382c31b0622f406587c101f61cd425e843e862306bc0b2831103b6055443885f1062e1c243418585083e10842ee892d128622ac0f2837d05e617ea341c31702ca06bc0ed815506221a0c38888290e0e1d4432887350e332e6c64347118e321a9c32a8711104a2aa4455471996ba128c3a187848e2313ec35c8d651012358445247098e221c6438488748e33239447f889511ea2d7427d8ca8862f0c5c20f8421172221b218bc165035e076c0aa83170d070dfc21d868f1736128c25e8457801a1cd218bc16506220c5c27d8b9110da219438c884116ba2b3c39a837d0b461a9c35d84bd0d06142c35f869f075e115a388c41f084223d22f8c16510e206bc18888670be2209c1bf87110b02161420e8831116620b417981e50bf51c4621d86950d8221d43b0871103ca31aa43ac73510df13443a04827928e209c456892f03ca0bcc146837d0bf517c648a88f7102e07942f84867835e2e44433887b10ea21bc20e8ab71a8922be27d872e90e30d1c2b585d88e5f168c6b58aa882831c5c0a084f48e4b22f46b68c208e131c2439e872515321cba2f8c8990be2240a3dcc165057e0b0c10b85790b9e1daa383c8af155223fa18bc9430ea221c44578735062e168c25e87070f711e1625e87348e83309427a47358ed6175a2eec41f0bb918fe20f84211289139e02b8716894b060c27a43ef868e331419841af82ca01fe265807e82cb05940d78ba70d46259216cccd916b906be2f084e702cb2e9c4bd81af094a0a2c2c983ef05b2059422484470196038c1bb8741134612643c245fb9aa20ab20b2c2d90bc61d040b283ef09f606bc252829d052e0a942c68593174e30ec40c890f03ca350c31f83d517621cd418d8b2682cb0b641f781af0e8205942fd42d9835e2e9c51f895d094a0a5c43f883503ca0fbc14e82a5054616342c98ccd161a2d4c32b8bb10d8224dc39a831b18d60f5456d837705b207b251fcba7035e129414b887f106a05941f741af835e2e9c4bd49a383ca28fc6354735974633f20d7c5e107de06bc5d884a5053a0a2c2c98ba70e82337c68287348e3f0df451641af87de13ec252829d05162e9c3a085e5121a20844518a2d02ca35d45c24165894a164c14581e5053a2e9c38f8165097213540d780e319be1cd23a0c4a5052e30fa39aca5b055912965d3897b07de2e3c39a8741174e13ec60685e31032243c0f28d4307aa18fc21285af134631f461d84a48c7f178c4878c77120a108431f4c318b1e10a46184c0d89f60fbc5c787350e822e9c41a81e512ba24dc1ea8b53084a16bc4d18c7d199a12960aa84a496a7257427d895518ee10846c043e58a020f924cdc59d1a991cd61f78ba70eda1d045d380ef05861cd44cd47418bc21d0254dc3030f5d268e0278cd5084a2ec42db8adf13460774076844706ce34523a0cc0d093634c41f78b53084a2ec46068ba70e821db466f897b0bca13ec2d7882118fa28b40f2815507aa129669186a70da22a6c2524d3b897a34ea691c6b90caa0acc15680cb0b0635742264b53981a126c63b8ba70e8230345a9897a9a0b07946c44b53987e2e9c27d85e516a6243261fcba70ed930761a285b11839307e48b82f3117930361f78ba7170a2e3e0b28333084e1c7c2e98c7c8e830fbc5d380ef05861d044cd49a3986a1c5a4cdc1eb03d22d64224480383d207ac010469396f2060c15f461b885e14044d145bd885e186a1f7c3ef0d460fbc273cba70da9137e5e28c4e87df0fbc26f85fb09be16f427383ef133631b45d3897b0bc61db427d890f03ca107c698863f913630ec2ce88028bf7178c40c45bd89ce0fbc4cd8c6d09be0a5c5d3897b0bc613ec4878d431ad2107c1c085bd154e142c06586bb05862e6c61f8b7889cf137c5d3863e87df266c63684df0b5e2e9c4a5895d1a4a0fbc5d3896909f6139c43f85d90bb6156c2b584bd171e055425186a70d5219543698b0d183e155a273cd0902aa17642ad8d571a850fbe26f8ba712d2252c41a834507de21fc0f28b0d0cae) (ReplayFast.packedGroup 6 0x2e0a26ec25b0c1217bc26e48ad80c631ea455c03f16fa03d2437c1a510dd15be2d6856f0bb1229606a8bd6911305ec5c58bd690f721ec4338b99118d21ee2d28867118d21d62b48b7090df107c068843d174a05ea436c4cb09e1219e2f188a090cb041c236877708d52116422886510b1040e08182ea8acf0a1c2b3857890cb0bdc44c484586020bec42240a1814201d2430c2331779211e61d88468e0f1c1c66f83348d3f1a7c68f45318a621652420c233049d141e2468506906307e44ca8a4f130520b649c85569053038c61e46f78cb61bdc2e14827904e2c0451c824b15ad209e4138247049a28ca413ca2504922b4237ec1630df9209611983229013073c12147b9852e0afa3dac0bf021111664a9845912b51e261b28020825304a452c8a53130904a63c489930252299a3c4c115022e26723a8c75110091e1608582ea8eef10341ce4765852a334a3b1c9b5162a0eac58d476199d615e2387c63f0e1e25223afc36319d91d562498d108ea70bac06185948ea3214411988888e97036c010474385320a6c01047419a52348424a894a8e7b03bc16247318b6e10c415085948e5b05c40c64469820a30a4234842f07391cae2db8bb885cb0414172472581c20b12390c7211202121c48f4721891a349a38cc0bb017a165238bc087038506de0db808c8dfb10d425a46938d260af2252c43307b91116252848f08891a7e69585b905ee347a2eec48d09321ed2283c48111e912964a284830f75111623a87be82bb33cc156414181f6202a00cca83131a0ec454040178282059400b85930b1a112422380ed070e00644388714829b0424236404f81f629f200bc445028205945c78d13002e16e42838bf1009e0574088814d063629fc2f185e9004a12942ee8b26804b2e8c01245e991421ebc07d890a8bbb13ec1ea86fc894b1a7c40b44458282005c2838165171e16e45f8804f02ba0c6c19a84ed09a20f7c59385e30ed221641ea885282bb05940dc815c86bf13ec664414d85e2336c5d880e3037205340c4cc5903110cd62dc8789060a0bf441e415d81c63394227818f18b2343463f414d81c605320a5cd4b16b902ce41c81e5110d005e283814102ca02cc00b85930b1a0a8c2248871047e129419a401782ca02cc19980170b16129422440178662059443885db047e134400b8740816705945f88345174e02cc2c982a506520cac22385dd09da04445d984d10baa0f7c1af40b382ca02cc22484a502ca31f42e984ec816702cc0b28bf1068a344c08881af174e10a422284ed07c217540ae832d06be06e40a58d0d18a2063a1afc31b0e0e29fc5968b27160a154c463895b01f61f220aecbd9002234d2059c16517e20d146898111035e111c227858b0852038c1f08b9906361c1c53f8b27163a019c1af84a5008e05cc18e8b7917b22a8456e81c502ba02cc01685e88e2b21bc276471186c60e7a383ccdf0e0d1c2627d85548e0f1e2443182f91099141e0a0829701de11242c58d4e88b30f5449941db8dde170a0a0c14102ca076c2c98297053a11642f188ff0bba141a22cc1db053a0a5c145814109f611642f187090e221c5420f8707100e224c0f287528e2b205c44c88e903ca2a42388c859107a214c20f859d19591c260b285930bb913be07d8a7e88b313ec0ed82970b2605040b285e30bba1162266c1b9097a13ba0edc141035e076c02784cd0e12178c283c861122a207c45081e50c060a3420f859d055a19642838d728e13076c2f1804f035e1c244008817100e107c3834709809e06bc0b2869f083e1c5442988930e0f13ec4cd469f90b2226438382f70d070a3465c44cd82821a0c2f9404f82ca344c64785b1009e287c43884cd09e91a0e0a081af03b613ec2f1845982ca215447b88130e5a079422c88f50b36108452a88950e2e139e0dc84f483b7178c0ed42a98a9e1a7a0edc16509ce06bc3418709122a1cf447888a10702167415486970dea1c442e18545124e335c3318bf11b0612f426883471216076c3d7471185e20bf462587ae8e13059427381af0e12107c38a88930b3a1c446af86ef0b860bc417e8c4b0f411c46395854511de335c3318bf11b0612f4268834711ce1e840edcc2503b51c2639888e907021c1c3a384590be11c1e39885430a8a1a7c489468391ee23fc39688e5112a16746c286830dde170c2a1854511fa1a7e66b85630cc613442bc834715fd1a0e1ea86a50d9e30441188bf1066e23d40aa8c8a8cc3200c15e45f1883e107448144e782ca0d145f384e682830504341829d052e1634145859302ca177434f87090be22fc433045f1907624fc4b188c712560e042f8466189f61c1c20f8711105e208c330880a8e23107c27d81e5087e0e0445488f30e5e24ca384c86b1112213443e838109f6107c65585a30b4221e42ff88868d3f05943aa88730d3e133c39a470792a61074392469f928a20ac4a888b11202252421088ae8d0716345cc4661870235fa2f8caa9191a0aa22eec4cb184d1166267876b05d9050616a8140887f305c154431796f62b8a188c1b918e10b565f8816483b710742d180fb1afa11640aa869d03121a446584141828216942d883110c7e076c34189451056254448088af1161076e2d283110c7e16b42d8859702ca0c5c2f882d512b624ac49f88c712de0e046c384f908761a5434786990d82)) (q (ReplayFast.packedGroup 6 0xa0a03dc25f00f627d412e89e1041e08344f9826312e101ee03d840f065901ee12a80150036023403d824513be095c442407b84aa0054046825f003a003c00d8d0f00f608f41028289068a096c4f0423d8a5614c203dc01d002a003c687831d04be0954057801b018610d406389d507c6275c4f584af0a2a14cc4f484c100f608f2260c1d5067112be1028345047e2202229c23f13bd097e4ee825f13be095420cc01b047d09664f783ad13d107de112820d0a7d04fe0328247177503fe319863a80a7014c1b18a6680a71ddc4f7805313ba149c09f405383ee27b4206807113b2014c12a8259176e2782029c7770a2a10341cd845108ca27540c980ff13ca02645c788ad13be014c4eb41f793da01c44ec840d073611944ea819308a21ddc28a83fb13ea2e9407fc2d101fe07da04ec071013a27621c4c3c713dd027609089ee8133026404e838887cf09141f1831d17b50f66633897087132764038897085070974141427f88a627ba131c3c913d908de20783a2815702ac5f141f38422278a09fc13f13e501c603889f313de04fe1e289ec80e30cb45c9821f13b601c44f28263044e08944f189e1115e0d34319864d03e627d409f89df048e300413f41f3843e276c03889e5044e278c45786330c9a08944f0834d013f0f644f6407180e2027a09fc40f014e01343ac409f865a01340538c5d13be087c4ed822513c2097c0e3822703de12bc0f986310c9e08dc37889f50aa627ac1b58b7314ce00d461e838880e32e4c203840d07e6013405386f113ea2e54132821f13b6071c0f7804913d6019c4f889ed013e04fc4f383e7044e12bc0f986310c7218cc340868d0c0a01c42608418827f276c0e381ef014e1dbc113813f095e27540f98bc319c512be16380a713ba278c16689d50b5204fc007805e8203027c4f64007863e057a002c005000e0402196cb7b13d10a0612b8280847b17544f840a987f627b2029c32d00a6103462e808f04e612bc4f080a9047a25c44ed811d004e27745b6862e895f0cb42068c5d0a8227ac257874e8a83103462e89ef008e0cb409085e702e61502600c9ed013e2e525dcc21b13c52ede02680a901192ece1b38c5a974b17544f24b9984b22e4a5cac22513c12e4e10a89dc84b7096c4f24281848e0a02194c32916f12e3e0328d008767087c4f983b313dd2e2e1fb89ec970712bc5b94b778a320714032806313be275c1968bbe838b096436f81c503962ddc4ef4b7d875a27ba5bdc9ef075a27b20a1c14316e325c454cc3b513dd07360e581cd14df18b44f441cd8396099410f89db048e07d428a8c4313d6154c0e689ec94cf27bc4f383b913d9298e6178bd4944b289467f89c4944b0e941d589ce8e831d04249c48d0932124c3db49fd857a2ed401e80f48f1f1e3c4fe830305fe23ca4fec853060a21aa4fcc5e11531267635186d4930f362441a46078bca20d20e6c09f0c0d04d60e6822e824f049c4ce8ab30246299a093c127024a04d4531424b89f22892124c2490496091c4fe424993f20924537498189f212823c7c7b30f1e0c043d04831818a05a20fcc159173d04ae40182c0823307e4418812b130204644c349ad87620e944e349a187762d0a4cfc203045914de2c7858b0a6d25e620e8477087925de20f80d1087912861ea8d55094125d62108b92876f150c1db8bb68cf325dc33c8975048e25e233cc2490496268203dc07b0cf2079a4bbc977133e09344d644bb885a12ea153c01f003a0a9a5b7c42107aa359436885548df3134c37c4b538bc2226a5a5c38119212d063e185e50f612cfe0538c74965b178c3c64b27860a2172591cc0108d52c6e17b8301112d2c564aa8b0d8bca2432289c3f11986144a582c58305592c065e2850a8d3f1a7c68f88b105e6240257fc87505d92be626b8bea95ef178c3904af38f2e07943e24add8bca259a56dc5e511452b5e0de84f495a3215c06a87e4959f0a3c255c233064d0dc61b884ab07c50e361a2838c956f156c6594aa580222dba550c03700f12a662f187a895231094050c5b7020a11b2017c02f014129fe2128c288beb107c27d83810a160f542fa4a7b986a29ae01f8446936f2dfc20e8b949327108464c477d86122a923bdc77d0f020bec3bd41f784c607da4c5c37d0a1516162c2845a826304c457b8b3f0a3a2d2a098c13115e6145c57c41318a3614645a0411f8262262c090811f137d262e098898b0266264a098c131025e047453f4989931204c408e8a7a9313262409089b68223030c088497f82d20c960078a6a83470a44192412b8256068a11ac54f0af1068e0d181f912fe20c20e4c1c9048e08d2545c93301f622a2541c141105d29ae00e8386822b045408f89e294b7095c1414a5594e20b245354a53817e042a527c0a7038528fe203836b074528e600486de94670d9469e4a258a8a148225ac4cb096904f609e89b5816e0432028c0d300a120fe4da8893060220fa4dac2fb05ee214a4cdc0d5181114de2b18536932b01040f6409181220d2a4c6c0cb089126160778bb49307163c25a84b906e634f24aec5af0bae134c5b3494789a6300a4a1c51d0a322c8a497c8c512520bcc443492d8c9614d42eb490385e211ba474c33b191122ce1d58b3a8bdb16442c482ea8acf0a3c2f643d984ba0f62130c19b04c102462a7856680db024403648af8592) (q (ReplayFast.packedGroup 6 0xc4ea804b0006275403889d9032600240038005058e011c03d89ed013201844ee853304220824106811513b62784029813f125a277a030c0070012000c4ea807113b2064c4f680990a2a001416689e30442086c11389e113b627cc6788b7700c627d44eb852f0a522e82025c9e505a20b2c0f989dc80130fcc002800313aa27b41fa83fb07f227ac4fa89f1001227741688ba4800f00741ce800313aa01ec05783f3081a101c4f889eb13da067c0338099009603f400389d48097000c4ea840d04fe27c2002c00313aa01ec057800507e6103420389f113d627b40cf8067013209fc5e7400593da000c4ea800513e227bc02583c712e1012e038805302422762002c099003a0e7428a839b0862114400189d500f602bc0cf83f9179e018c00289d713ba03140fb40098006006c1fd83f913ea27c403082a117060dc40644007813a0f62001c07b015e007405f89d700c6001c055800313ea09bc13d827504f227844f289df13ba040418f80490012012c4f4823713e213844f581e707fe2f22025c007000627d413c89dd04f6279413a89df00962da416489e30286001c00189f504f22774025827513be072c03d808504de27840fa851b13e609ec4f28b690592278c16380bf13ae0c7c080810f043a276c0e4835117ce070c4ec404b800e000c4fa827913ba012405f89d704f6279413a89df063e09bc4f081010156022c031807b015e007431886330c2e096c3024009800e000c4fa827913ba09d44ef81cb04de2784080827b13ca022c05f89d70186030403d851517ea27a412e860103e9000e003800313c209a413589df13ba0024318804b0a2a1152025c0090c62001c00189e104d6277413489df039629bc003800313c202fc13680c10ab6022c00e83a316ea302a004c0bf13ae001c00189e104da279413489df063e09ac4ee81cb0156022c03d80af003a193c30b823902be154c12a4003801227a400189dd000e022c00e82010739002600189dd001225c402280bf13ae001c13b89e504e2277c08080ab010a018c03d80af0806182427185ef02e6027c1a8834d13b22f944f14009817e275c003800313ba09dc4f2827113be0c7c4f2807113b20d4408081c90412276a001c1010156001c04580bf13ae018c03d801d009627c4202800312e200244f48245020233c45c789db13be09cc4f28cef17710026080851d19e20ecc4ed40038156012405f89d700c601ec302867b0c122f0c04189e90a3a18b42fe800900060b1c1ca85f708a2044c0874083800e022c06180c1003a020636e826313e5012e0548049020202ac00380bf13ae018c06180c100f6007430485ef178602044f2804b12e201c404189d88097001c045801d0096026a040c101011609cc5bb89df13e6072c0e6862d12e202044f440ab800e022c05f89d70186030400e819d032227c44ec807112e2020404dca9913d10206131846513e6148c1d14007817e275c00e809b16f627a4003819d13e2012e232839a800f005404d808d0102276416d820f13ea02ac4f083fb011e001c4f2804b13ba02fc4eb806304ae0712040c20f13ea02a405f89d70322095c11e89eb002a026c046808f00962774024806300f602bc00e801b010218645c783e713bd095e5bd89e901360074122c515073908f6196809b003a0e6c10789f50802005404d808d011e012c4ee8049017e275c03180c100f611445ba89f1033a127404086b1098d083e00a809b011a023c00389e50096277402480bf13ae018c03d80af003a006c2ea89f1033a0f744f583ff0102182430c8bc303ce0c7412289df16da2da204dc04b13ba026c10789df07e6001c4f280bf13ae2dec4f4840d080e103c4f889eb13ea06742a9863c841f02fc4eb823d033a083a11ec23d080e0cb211ec0bf13ae018c03d83f30096277402480810c3202bc00d89eb048a0c740f3820f93e210341964007817e275c057801b041e08f430c80070822102c12b89f0800f08f430c820f013602fc4eb804b13ba030c060801b000e14545fa89e908a609760cd807b015e007418f8b8f04b7057c1fe825589360f8c4f54007847a186405f89d7033602bc00e801b04b609544f5823f16ce277c24d800684ab0074107825b013602fc4eb807b0336012c4ee80490182030c12a823d0ce61864057801b047e277c2e7831f09c609842ca815f06820b4c16784f7093e1afc30f83550301096e05f89d7003a08f430c80af003627c41ee825793d6079c18f845284ab09544f883ff09c227aa12ac237171627a211bc465046d08f6107809b017e275c0cd804b13ba012403180c3018201ec040823d13e227b41fb83f513d227ac2328bf5147d08f61fc89ec841f026c4fa80bf13ae066c02589dd0092018c03d823d04aa020430286b10cf6083c228825713d2147451c839484af114405f89d7033611944f889ef068627b2107c04b13ba0074107851d073e27a212ac0c1017e1014201840113e227a44f58b75147d08f628a89f5041f02fc4eb819b0096277403d801b047e277c0548b8e80970cb402582e10182030c1718595020e00742968237074610342ef404b8186030400d8205009627a40fbc52d0a6a1652025c0c30182006c102823d017e275c03d804b16e1026e04c89ec809727d4201804b071e018c03881f7042227644f089e303220d5c04d86090bde) (ReplayFast.packedGroup 6 0x3457040c7801a031a05ec00d017914b6006873a87cb00341f24101801a0402030c00d00c114ae0068bb28a53003457f4527801a21d20dbc00d036d148e0068788855300341544515801a1d0a289c00d1005061e006818689ef003460344f3801a3092277c00d0ed50236006808c8043003401044e9801a2d62272c34517cd026e00685af04de133c438809b0119138e52982e8898f0a741a28c2c898b003438a44a5899612d425284b683b3076455444bf9886341a258c06b148112be00685b10e69128e0aa8c48893f0b74087449d97ee12da0edc62303b50ac60f280d517561a5434c86c10cb60ac415985830b7d126e27d83d5083e0e041fe8a1919561a541908766892f0f5462044918ab60bb2244c59f09f21baa06bc0d708e511f626585d688e70034330446b81d230f2232c4d308d50fae00680eb0e9506d61d58aee831306241f58a5514e506c622982c280fb06d403e81b088ab0eac55f425380d6094a229c5930891111633c8827024a04ca214c0ef089d103e077844d0b260afa203c42716b510161be806b082a144a0fcc42103f1100e035841506fa0fc2125c24b13a222cc5a2424b9576092c4e643a9875226821ffcb3d16920e945a643fd87aa1a2a040cb59089901ee040807a87f7108447b43f98b2a019e21a8433004101960328067161d0fde02e81bd0159009e0138bbf05cd059e0b380c9886a0322195c32b10610fd645f839111690fce29d877087d70b34563432986522d8a1f3c2e103390f8e216846a87b32cbc4a18ae884ef09dc593879487a3132c27643b386122ed21d1c593085210ac401875687370e0451880a8832f10840ac8196872b0e2427c8bc48713151c27c898a86e316c426585da86c7162c2eb4357869215ba0bdc15917ae194432c86670c422f541aa817a86a30c643d1434d82b2068a1a1c8590fa2056442743418b4232aa19ac6f717ad09ce2d7836304e60e72196c5e311990b8e3c582e305fe1e7a194c77719f10c7e3e783010fb50c463718be68617109422342e38f16214216dc5e30fed068e19e81a285a71de416987d7060a1f42169c77906060bfc3f742d1885a134c62485af16450b3e192844c859720fc43588f305e622a2141ccdd096509fe2218c8d033d09de18083030f5509ce26b8c6484e305a425c4063897e105403140d981b2039c010424b875e26b207ec5990495013602680fc84df16bc57c426b884a29ea134c2a10ea5098e0dd831084c30a5c349425f8eba29320d9c1b30889097666d833484b7211460f887c80e301c451283b5075a0e9c4e1407180e2096c1e083b91391096e59983c7138101c60388b3484b303b406e83e483eb13e42a2847703e9095e08f866284ab03a461a424989a6341c5078770848b0be419e8214847b13545f5423993160df41e841f583ea2dfa11bc155097108960688a60842b0a445d4411182222f3422442118b6230ac14e83450e99083e20f8bab0946032c5cb4201890a13ba0fbcba70ed107d6642869483e713e42a3851e83cf0e0420e80d1197907362a38391166d01c60388b428397067432583308393035422141c58a1a328c0cf41c38b621e120d9c4810bb904ce099824913f5030607d80c0833f0a3c158419d84ee08120ccc159034a0cf40bd861d0345065e1ea82d90aa9064e14886e08323134c258418d83ca1af43298b050a1906265628ad905a229c208ec11d024225f20afc0cf01a61f8a0aec4f90b3e161a0a4c28f02b9050e2d684d10ada175a09fc54514a104ce034824914da093453b412b97e60e6a093c011003603d208fc2770695045604281be820303ac06d83e481ff00fc5e540a3814601da07ec0a718b900f637d85da807300f401c818c81cb0e0455340bd817a1d6a063c31301d211242c98429085604aa061c0b902d5030606782f5026e184c60440bf97e60e7a057c847187621fa055c3130e4902a61c0850a813f0a5418580e50581027601e8033029d026e0de84f28133178c4894083803a004c0794081933202042488497128102064cc89551332122c4a2407b80f61f0c3dd84730f7d01ee03d87bd0f6d01ee24484e480e328941de89ca80c70f541f5899280c32fb456b808c80a7047c093404b851e079456782330e8a05e415840478312052200ac0f10d56001a004c0b91411001e14b82c2800b11f424488f4800727b4001838912e1000e4f6800313e60f144f7400380e2276400189d513da02641128215043e089c4f089dd13b6278c5cc8357059a03fc681400393da000c03889d9000a065c4f8846504b1000e001810b065a044c03889d900a627c40cb89ed000b2e540028b9900e2276404c8b7d13d2089c4f18357000e044c02981b313e213cc31283f90012295c4f587330ced002603889d9044e278c1ab8113036618942e4805313e21144262400793b20264001810b08ca27bc4f884f302660fe438187010c69001603889d909d227ba001c32d000627540238009000e00144ee804b13ae066403d80630a6627d410085350a2a00542eb8561081a19d4046808f0c15012e06280c703ed001602589710006275400e8005033e06644f889d7081a03140638080800b000c4ea800505a2279403d80070a2a002403082c7069627b404c8b8f13be31544eb80630dbe071c19489da80c309b413989e113be04045c7404b800a))))) (q (q (q (ReplayFast.packedGroup 6 0x227c20e84ff0dc20a2c15e81e1189e227205ac2f10d7a162417e84ff0f461e9420e81930f3a2dac0f08c4f0d6100b608782008017095c30886ab0bc6002c45085e9124e1ebc48582fd0b861bcc37686cb0cba1a6c1c8858508b6117419d8581097a32bc28f400b8bc2178c3088257001607c444d889d113e225c1c887990d56095c016837719221aec361869b0cfe0f3c0918392805b09741788257081e0edc01686c90d7a02d4648402d900e033444b839109fe1e6417885210a3e157c05a802d192219f436183cf0c4204b40978180819b01ac44940b586fa224a016c7270e461af464f8c9106f2078401681e31a062dac318888b035a108c06680f902ae0a4c05a41f18d56162427f85e305fa1e944fc86b1072207c41bb8c910d761a6c3638521059a0e4e60d845c83e30bf41c981f10d910e4e17e87a5072213fc29082cd03e21a7422d845d0836108425e844d0f4e26d43b88a570a7e2a020f8c6bd06be1e82005c2570c221aac2e186ef0d7a178c005889d06be224a005c2570c221aac00581a18b861bb434d865d0de61b2c2f187ab120e2484024c0fb072213fc22e851f0b0a12f4514400b84ae184435585c30dda1a6c32e86f30d961bbc36786bd0bc2178c64f8c9106be0de401688ef0eea13ec47383930722148402481f10f4203ec2c2845b08ba108c21081a10016130a345c6a30abb0d7c475439389fe15741c9851e876f16e4380877a81af0a5c06b427384e61c4217ac58d076d01b617a8ca08047008c036450b852a27f227ec2a5125d014647f80510f5d0de61bc84fd0a1518460c285b90636097412b85b38a9e2caa29fc37d0f410b3e24c82ce8a7b0dd42c5853c83bf07f40ef450385d60f746238502876f164c1db84b4871700fc1c543e58b5a0f920c2c53f030915962b185648a7f0a5418485b50406153c2b18cd70a7e184430c4185830a0c4c048829701ae360c2808013003a007c3a744b7883a3512167c4810f49061637882cf0122059425b85b919ae12f42f085e3148a26bc4fc8905030a226a25bc54f0d150b3e167854f04ae043c3aa85e10bc627e4482889b01f62a32167c4250b66158c37c8091052e059463e80c3059e05aa1f2c3e5096d15860f481eb057615821d1c0ef07451d4e14b8bcb01fe07ac003458581f616145d4474f852e2dac5bc85ad07f205aa1fdc3fb11e91d36483897911f512ae14884aa8e970f9421a420185fa0802215c10d136a10ac2244743803a0f7206bc31301ae1ee239dc4cb0ee108b60618c7c826b04d4116473580d60564631473189fe0f542fe471989a600f2355c5990d551c5620f8c988c07180c0fb42a5854a0bdc17d885e854b227c180884a82cf0a940b3432b86561c1662382be8e071c140f581e90e051c2e21686fd0e1505362c9829b02991c1615e82c501d61452381c3eb0a2a0afa048c0910cc51c0617e83050fb11bee20e8ca684db09b42bc4531853214c237bc5e316a51bc633182a901211bae40381e5113917f614885fc8d57166c2ce88b68c7701ac355458985f60bf43d642838b120a0a12bc2570c7517ae2f785ea876f132c1db46e399760f5452443b78656176a10cc3b7043227041dd89c88dbf206c4918233119d1ac617d82fd0f551aae06880028d2705c4265803c8d1b0c7c3ec42578d1a152c2d6861d0b72150c2b18cd70c32095c154899c8d1b150c345c26f0d03158c29785788cf30bdc33c467b8eba212433cc2fb10b915961f28538873315941cc853e8cef15ac2d880608507163c265828308f919d6527802f031d15be2f185e1103113462b784d109d919ce2698cca8ad70d242b58ce88cdf13a422346618cc20c0c18087a28cc31e441828854800b0014482847711f1193e2db88648c9b16c456f81d505dd128627f84a08c7b2e2438c461d8c3a18ee2a585e30a92248231ccb890e6118d6297822a8a07140c20482ea8c6730e44bf850285d7109c05cc271017212e205bc0b705d512de2748594886b109c2ca4433886610d41ee8169096d0b765298d08816f0a5416e810b016e0afa316c543011a2f742bc433981e20ce212cc58f04b21122271c29d0e36138c260462594d6112230ec61d0bfe152c351438784d60e1c1854623808234ba30ec2030b6a150c2b18cd70c3314e429f85011781185e213861682df02e40b7458789922c4220cc58717ad0ce606f802085df0a741a282ef14a6042c20c833882070a840814163853a30ac1a28a5305dd03260b180c88c2f1aac0e8426984d21e1204fc1eb013d184e05c80f487470e8c224460b883e35dc5eb44a7852208cc253400d864a00321a5ccd70696198a304c4d90079181627d866b0cda1ae431b86d30a221d141f485588b7f1b4c2df423787a608da300c6cd192917f611987048bef056416cc42105b1129e1ea842102b219bc25345e78892162c2efc87100c1177620d898c8b93132c1f945bf9af21dc20bec17d094d0b6616c8c948b5316bc26985da88ff21c426240c1834e11fc060458782b22e1a2b7cad7011915b62108159097a2e7a2b0c4e9089115561198c10869731a41a54553810e06fa26bc4d70119150607783b28a6b26245574047843e011a299c7b519cd14c609382c2814b029403b408180d6286a006c00d01010fe600683f880cf003403343a3801a0e8a06cc00d01b1096600682588a5f) (ReplayFast.packedGroup 6 0x1400582570096048c2f185c1113a225404d8897083a3514449412380960124002800b04ae178c449889d112a026c68580cd112d012e00580c70092002c0028123107e16e433d84e70d1a13ec2f1883d06fa0d7c35d86c50cce191c32d88070dd601ac0258aa311160f542e4884482470124005800504ae178c44e883d100e1bac65c8c9f051e1b14445865b04fa179a024c6f7000b178c0028923027e001400585b911e225ec024890b018e048a09fc005103e167412b85b90c0607dc14681e5031a25ec09f86ef124e170c2ff8481121506b621685af08c9048e47f838103ea061449340cd88ee076a055cbfd0e0902a62d787188093026c005400580160014024809b8b5e133c04d803c8093178c02485b90e42002c002825504ae0332024c5e3000a002c02486a30b3a095c2dc84fb01561784522881911d609bc0358123135e02a41cd81db1a8a1aec06582f1083e1b343dc890f119a327437c412391d6109407482490896243c1ef86e28157095c2dc8165176202ac64f85e1135e1aec40c88eb119a352433382910466243c25183268157078405540cd8b721784351876d103202bc34140498b3a095c2dc85e1015e078a002c5e3000900b617a8594800b06b40028123030a248427f80cd11f6241c2ce8257072200b434e86c9009100b612b802c835b048c2e082f1019a00141498257035a07c440a82af06fe1f2c361841b02221a5c26584430966032c1e987b90db608cc46541f184ae08020d6c59d0526001406681230b82095c47a802d030a1a7436488fd072203f4166845b08ba106c08884bd096a12cc62c8a571511048e066859d04ae00b437785070b8500b634886bd03e200b2088c5f107f5033600280c70015001612b85b9019a001417b86790d3e080442b4005819a0014091885d0fd623ec08880d50cb21a5c3a6412384ae03342ce85070b861bbc35e8cc70059044642e87eb133623ea066c293000a002c12b80cd05ee19e43e888570b82044440086f1054a0e440d6844f01ce048a0d6c3770e22324454486bb059a1b1c07e4123907e01e41be84b0819b0a4c00580050b3a095c0d684810b861bbc35e86530cd208b40658449024609ec2c585df019908b61168c0906be214a091c5e702450aae27d8b0085270a4c12b85b90bc21a8c4d7820112090a4e15582f100160a4c5d68b510b3a095c2f086a3120a233427d81850522246c40c839104660bf434e86c90a420b34164845b08ba0c8c21084bd0cda16fc48742fd8d7a1572157c90715aa23d2149c5b905260aae12b859d16a2078a149c2f70ed909ee27d86bd0dc2324412ec41b196d08c60618336845b302442e420189021f4a0f8c439199e0802002c00b09ce0012016c02d11f500162ce81f1000a1784178800b04ae16e447c8905015e107407082bf058a061414581e11236246427f84de800b07c42f08004840323ec4838b8111d9001612b859d000a23e448c81db11d507c65a8800b01c6095c2dc81f105e21784057840f057e2eb401d837712320a2c466881902aa32441198c190d7507c612b859d03c7170c37786bd0bc21a2a0d6c857102a1a0c483400b801606b42f18bf1059d06b64fc84990015048e146812283430ab42bf85c282bf2fd423840f98e26057c3d140cd8fd6233c36f829106460c9c19d815502b2244425a84cb06d9014606782b28017178c028800b17e22d4a05acb89141501462f182570b3a03e405a85c30dde1a443d781a10fda014447f80d108860dfc491405181f203340c282570b3a02d42e186ef0016249c35e82571246014455541a1819a03e40058c0f11fe095c2ce80b51246076c47840cd84ae167407c80b50b861bbc329800b0bc607dc05a8c0901961ebc0668c3511fd064e31e80f482af23941ea88f682470a4442740f981f2055c09182570b3a1ac42e186ef0d22178c3d587eb0bc225dc48c83d11221048e07c800b04ae178c2ce812305fa27e4176855b06fe1f2c620841f07a62fec3d3415781f2002c0ab826f0d462f9c17684cf04f614b20abc257002e055c17d82fd0f061e743d08233070227e42488a0682af167412b81db0bc62fc42f088ea8247170c37786bd15a903e6005812301f2178c2ce82570b7223ec40987a305fa170c37786bd0d9e327c0f089af05da156c6ac8709046208cc1e988c917f60a5c00b8007066e2d6c2d78297045903e600580f905fa2fc44fc40f9801603e4096cbf10d45048e2ce825704ba170c37786530246178c47d88130d6a2152091c25d0016178c12b859d0b861bbc32980f910ba30240658c3481f3095c2ce85c30dde1af4648805186ee0c2a016c35f11c9002e0168867005a03e40288257030a1aac01680b50b861bb434d800b0be6178c0c285e9124e0e4415540f98bc6242a05ac2fb05fa1eba028c02d0016219c0fb825d04ae167414685c30dde178c028402d8bc6002c12b802d112a225c20e87cb113900b6685800b04ae00b412e80b505fa061434e86c90f461eb43d284ff0722012629082cd055500b6685800b04ae170c377802d11ea331c483402d84ae342c2e186ed0d36197437986cb001600b40c28049083a1f2c0d040498f46012447e402d9a16170c37685b9063616cc01640cd851a0aba016c5b9063600b43d187ad0f1a10745ce40b58d7a342c12b82f104ba061405a8895112e)) (q (ReplayFast.packedGroup 6 0x1f6c3fa82450fbd01de56e892880232a540528baf00ee01e411580850022081203ac8210fde23cc48b88d302b201ac50640298b1612d2011c3b70651006601482b70196088c10e854306260c540c280190b5e008c3ab847b07060dec3a0816515c62c5c193847d048e2c2a011c309003216bc0148be9030a0c5415b80cb044e088c10e854306262a84011837b0a6200742828a0b083610b4226847d08ba11143dd87c9154e1f12011c5af17d2032c5f884250ce6282c0ee847d08ba11145a040198052089c1098223043a150c1898315030a00641c1837b03662bc44e28ae3162e02c40b980eb0046290403a8087066d02c61bd80cb15420c5c1934019861200a45f48185062a0adc11382130446087418980ef154200640e083230846123c022c1c10646108c02286068033150c2b880190f0e1ecc3e487c50f0201ac1be8a9707a60f5439d87c0803313d42a980b107a20e84550844d07be2a9407a801915162a0c08b80fb0fea256422c806b1809045e3ed88bd118a231c03583d5180902c62a98aa101962fe405884a508b902c608a82410889025e00e88ab073e01c2032c8210fde228c49588f3121a245c03580fb07aa27fa022c3b503820472014c309044e150c1898315030a12041bd8117021206b4184821d000e061418a83130a86089c1bd81170b5e11f413783830426088c1ef847b05861d040a68a61138a2bc45718b171616019454283db005201140e38097050202c41ae85ea821316bc1d48109053602d208bc383036629844e283bb022e043c542448f8bca1f0a240c453043a0b0a23ecb61177e1762238c741025104ce4138607026511b638b860886d304341b4446991ba2304122895488c31a4c25a445d9042203c3c3880b0f9a066441943a9886211845e885da86df01ac0d289f686d301ec0944185830a00141b4845d18390da622e800507520da44c282d10c7205a413783df17e216e42348a9506dd11a622e800507520da431c898502d20b4413783df17e216e46198aa106df17842f18a4512f623ac46688190e6a243a1b4c00508ba0a54234826903f616c41d4847103d6082c10484e90b2a14141b4836f043111a6002845d075203a45da4465892e1e9a1d4c0050c3a0ea423480570766032c5f8849308c911a600283a90c721174285826f08da133c234446d8c3a2ed4065846c88cf0dbc233447b8ae20bb223bc5b90bc2178c4d7899d120a002c0fa891a8753001414a84710b6202fc1d442698b62070c5c4826887530e0c1d444718efa0012236c5b915ee11962dc82af92f626bc157899c878f141438e41b98a46111a0c7c0df01e200841b383c6826b16c41a481ff05cd011e6258725031e03840dc804707f204d222ec3090009076e2ce81da835706ac0d287f8834f069c22581ab0ff1116e0948b17157a0d6c3d841dd84620774226445598861dc43bb8c7318ad11360618bd888971ec40d387ee877b265c2fc83bd08a910de22386250dd1108e3d8811d1041103e46f87c5118608544ab440b81a220aa126c7c5129a257c46f87fb10de249208ec11d134a093429a43ff8f8a0dfc3dd41a983521e021fdc449186a162c61841bf837e13d21e3c0f10cdd0ee646f8233106d0dae5698a330c650ae61dc88d483a72fcc0e98436831f07ac2c9858d05360ae41b581711a6904d60c78c5300ea00bc09a413391461ec441081331219011e07087250372011a1b5cbfb09921c0c1b58466877323cc454882316ae24fa1d7c4f90a3e313428642a592a20a9446b4135810a04d21d6c5010a790ea6038821f074d054602e81bd02a10e9e1d48a93074e2cec1d68b3687530ffc1d48b39075e2cd21d3c3b9074e2d121bdc3c706f625321fcc1eb18f10f2e1e383c9917631ac4b7437b86f60dfc49d43c786fa0dfc49841a7834e069448f41a98f8606a43d843c587821fc21e1c005077d0f0646a88a9126a066447943bf8f921e043df87c10f3e1f143d985f70f0d079e41d87ff12da256c4a881e7127d0eee3e487bf0f8a1ecc25b87ba876f2fcc2364385870608621bcc6d9070a06d61bc81b507960efc1e289c287631dfc24784990fe50e961de83b116250de60da837907820ee44e84379938e0f1c59d436d967e0db2193c37910750476500811d143506d60da832707760ef44e94327939e0f0c5a6413381f604ca185c30b0749006600c83271322263a17ec51505f90ed63aa832287570eac28c851b16490eae573851715d50e965908b29137d0b7624f82dc86db051416241b5967a2ce41e489c481eb06d41b6401d803a004c07a4393852e0fe205bc2950b6a02da1bcc82b055e20da1b6c36d13550dc665f8c9e86db269c1d289a8836b06d41de83b115d906d60da8af4866f0e84038424b93620e944d942198432092a193c3bd07562a1a191c323092a11ec3df43238f86120c4aa430b861626f41d689b886170ed458f42fd86720afa17bc0fb11850b2606882af86fe28c466742a5846620aa149c4fb1acd09f61bf8d470dc909ee2d383150a9909e661184f484ab12fc4a34249899e12ba0f8c1f111f508b647384850f4107c623b890683c716c409f84cb08fa127420583dd094a00740b4413f868a0dc2091c5990b36242204dc5b10406335c2b1854f0c31002e475838111f10016002800b10cd012e63680a8809309e42ec400b8092) (q (ReplayFast.packedGroup 6 0x1340f083c90d761b0c32e8621010a0694039404d830a000c23780110196117408b8aa1077e01d42c9804d06da13d203ac0030579013606583c5010e26d40a58115088e2a941028279045100462298003057d00264ab87c5049a11e44a64003861200242d7831300060a5c00884d3085a31f43da83e28023000c14b80090626004416a802983ba345c00cc1270899004600182970012001c5bc8023002205ac5f384cf04c613c2008c16516f2008c0b54003861200242d78313000600442698947141e1c2a008c309001216bc00c82b7002203fc0148313062a0614137847d07be01d43a0804c80eb24943d888a3125223cc48088d3122e247c1c084f90b420a4420f848b1955013602685e51a4901365168b85135e25ec4ce85e501a20f541fe84fb12ce230446e8b0906420d0200cc003061200240258309001216bc189810900320ad40118513085e0eda011c4310169006618483130012042400185af00320b0c2c9829905360114396802f04560a1c1448c5e80230e8c001c029061200242d7801906260c540c28011004609bc05480030576049c0c98045006218d2001c04d091e000c026c0f50f61000e4d785e500061fe2011c30900120c4c084804d056e109450585af004501361848313001200640148315030a0b444ce816d04de004402689290a8e01d2026cb4105a20f7c0b681c1009901fe2f2854712cd01360d58a2d170a25ec2f283d50ff205d4547402986120c44004400d8fb61ff43ef87f30fee1ffc3fd83b10b420a4420f829280130034004816500510036004802900fe0024014800d01de0adc0658313062a061402681b3002d01364a6893b12ae1f144b6896b12be0f5464b84ff0d2a1a3c3698b9b0ab2191469940298012003407780cb06120c4c18a8185005201ec36a80b1012e228c494890d1202234c02682910b4213e437d40b182661e6a04bca2b114e0e04221868f0bca1974234402980120034184809710da132c0c180290079025e1848009001a03bc0658313062a0bc40c281b301920434394843d0d2a1a3c34c86c10da619743338615057204dc0588355081e04f41488097042a256c4a98c95105d04f61c488e0826f2244461880b117a325446340b181621f14099c79f0522025a058c137016203ec4ad8953105e325446c410d916225244a2894f129a235c053863f05221222064c821114624a447988d30222245c49585a10e61029e458895110562d5c46b404d921a325c480400d801200341898309009a14cc00c8315030a029c10d82b501920e8c0be871707420e12053c009001a0c4c184804d00320b0c2c682990cea08f40228634809b00340048309009a001c01d82c2809b002400684cb0032085c27785788077132c37e85930b1a1182006c313009a061418a81e1001a1b5401d807b014e03465168381135d029e5c289af087e25ea026c315030a003400483090626001c161828b0b1a0a6414d810d074601ec36a846d0486013404bc79b0f661f1c3df87bb0b4213e420e8cac809b04a4110802f026501264138606801b00640068297000e07a410b84630af231bc198403b87460022006c009003200ec0f481eb043634d40b8800d06f100ee004801905860a6c0b8872d1a6a00ec017801308520e7c1c24045840a067402440098626034415d82b7014e00242988bd90c2600c404b4009801203440c2831506120064008831307a228bc5a0818506120c54189813d056e0aec3b884d50a5e0134022818f0b9e0fb2032c1c110421fbc45181bf11e501365528c4480130c4c00c80d105760adc05383090462192c004813d030a0c54008844d003e0f841cf8aa5009a1e1c3d987c70f8a1e04035854706fa290a026c065009a24ec3f8893d151606942a38a68809b01341be81410ffa07343fa4141834a2ae450b8a6508b201ac0a0404d8ff620dc058836e801308c42a980090666061c026822a814f0c24068813d0576061418a801900220c4c05381ad003a05341c581b0835b109c175850306ca06b40d8c6d5168228b40e081b110421fbc45181bf921a112c03586ae8363289c0d5860700d6287450b8509142106b662384b483331ca41c084410d1e197404281a51979029e0c28309062a0c4c00c801101a2032c0b783c3022e11740538167878a070451381ab00d6280c5c285e502b22372053c0a709e9052e1be814b0fb61ffc3fe87f50fbe1fdc2d084fb0a8e0a442108b008297069403589f712e6049450d40a78296029c0df414b8aa60e8436c40d18612006418a81850626034414b800705ba086c10b811d0296059c1e881c102fb0da45a0414b96f205540f0816b16b62e242ca817d0f661efc3dd87c50f821f2420e8381029505f60be81b3025105f608a8c13066217442bc411d852e001c5bc81e903d630f4006816a81a3061418a830900320044189811d01a2053403d81c1168205a607a8a2b144e06ac50d8a5900d6102a068c0d10785053643684cb0aa610cc25284b30e8605a2068c14d0ffe03443f9414d81ea069400181e7129220ac49888d70c7e0f540ac806b02f9034600187db0ffa1fc43fd87f50fbe1fdc2d084790935000e068800308ba01ac1e0411d8ac206c208bc8210fde228c479890d11a6245c253892a81eb20843f788f30c762402058c2f712ad021e3fd89251186257c0cc88de810b) (ReplayFast.packedGroup 6 0x2f64309803700620fbc11e852f047e01242114015803a0a5c001801501be1d2a00cc027003a0a5c00c8027000616b400e829701be03c41f281fd0085009e00185ad003a0a5c3dc800703d208741038b79004e0584289852b17e629741d64027803a001c0c287b904360b74013802f038201ec0948b40805f00741548002804f047400ec027003a000c14a830904062d7c2de810708e5009e0488002803b009c00185ad003a080c017809f0206010e2a78564805f009c00e82950006080c2d68042803b000c013801d0e061404017401d800616b400e8027005e08f42c7850107ba02ac25c401d8006026c00e834b0005007600e809b0005010e05b82e680771b9c122402f8b5a153c3318563023e14e2013c003061216b42a78cd70cc6158c010c11f0c310076378800280231d8c1d2824a80132e143ea897a8007000c008800904c213d40b24011800611bc00480210efa07a40f0802f030a15041d980eb00060a542d8802701fe015c1bd8741003a2c2c12a80810e0602f40084021805e0614004803b03c20084023804b133a0f2c02186bb0cce1b3415c897b0bca04dc46e8b571069011e042802180760784017818500ea00ec0048003005e07840108c4b0b2603842244021830a1b540048185076a0e8c1bd8020807700bc0048003030a0b14392873d01961d0403c402f8012000c01782950b62015c1d985410efa03fc07580db03d22fc42d8826903a608241058218805f00240018185008e00bc0f5803b01de2fc4065880903c20e0c0d9837b16160a940408a31079100ee15f8d35053600ec0b8402f8006002416282bd0e7a03ac06d858d05320114349802f007a0c441c1814518ae01c2017c02f031502166078008805f00bc629822880cb10542754009800600245b581eb03d20214033829700ca282c2d784d308ce1412032c00308de0194042800300120a5c5b581e903c2061460e8b79039631641e8838306f634745788b1d150a008416688c280cb0214001800916d607ac0f4829705fa2e4403285af19c2251a032c00300121ee45d6829716d630743218085152a06140438b4100ca06ac0e083b508aa2acc56082f90bca0fd2043c3d1010b002414b800316d607a422687b880eb0dec68e8021133901361c883ae801b0dac1928270801300242d7800304de0034269842d0bb60cac25d83dd06e61d9401e401197e633041e584bd0d762e6c5168b85135e1c544bd400d801a01340c28b91133a0dec02180110a8e25bc4a78961127a1a1c4b3404d97e20022006c00d052a00245f8804d01d207040c28b911682037c4ce826f07be16bc021808503d214ac03a40858efa003203ac1ab145a2e144bd837d07aa2ae2006c185009a03a45c8800917e2032c5a0899d078a00341be8074809b00240c28b9100062fc44ce804d03c20b12026c04d10421fbc49488f3123e151c2024043945a00365c2897b1252247c20a83d509510026001846f0012003407480cb0086061468e8079933a0abc029c54700ed010e0068aa1001203a4001818500860a5409a805a8087032c1e8837b022e010c086872908821a5434786c10cce0ae41c488e10ffa25841a688c4803b02fc68e8bcb06f60084029400d801a007202dc5b117da14bc1fb808c803b000c237801c80430f2436189af0d2e2dfc58a401d80120084235818507060dec03c8d1d003a07844048b0b054a02041e586bb0d8628b4333869716fe016c4864081877225b203cc00300420bd415f405b814e2e044ad805b1171014e4b688df106e255c4b5823307222c1a010c1851722014c0108043022e04341bf807580fe0042010c1851722014c0218117021a00241c1802103c20f2c35d86c30cce1b3434b82b9026e2e044ad805b905e2d5c46c4043927625b446f87fb1186257c41b84a712ad008600182c10b2616342c8829905362fb402283df07420dd4010805b008602941144053818e0022026c71f00220f242a386bb11c225bc4b0893d0c0220e200ec003058900465168b8512f617941ea8a97106a01ac3fc4009800611bc00e800900220a542d8804d024e078c0e08003030a2d041348193001e00c404283e700a501362818a5d05d500760068011800611bc00e81850022013403d81c1136a2a845a08a2d00ca181c51381ab0101013600e8009084e140c06f80f105d6007c0dc401d800611bc00481850022070461e807b0daa02c40b48baf00f2003c1b44011829a0026001846f009a00442d882950012049c00e4009830a00440268aa10b62000c14a80270012070406f81c303f60ce452e8367077e02141f383b500ea014c4108209041a209a042c5b102160ba203ac1ab076a2af45618a1b07d228aa026c00300220a542d88009038206146198269041608242e683bf02320b846748d190bb500460088009000611bc0c2816f01962a8408b845d02ce0efa008c003001211bc00181c1030a045c30383bf144e06ac515806b058a2a544048a1514260be4463823311210026004800308dd0026008800300120a542d8826903f6013400ec01d078d0136004800d80062ed2004c185002200340658009077e045c22e83c503320432006c185002200241df8117021a06cc1c1837f044a0032008c00300220a542d88269017e1df410582090db1004600880cb030a000c23783bf022e117404383c506fa)))) (q (q (ReplayFast.packedGroup 6 0x20e2d8834509c501f600885e1013e012202bc80106061e0a008c00305e2004404385c10bc2178c178801100ae16e44d7876d0ade079403e87e905620644487407d8b72028c137808d00ba17842f184c7119a26bc0db815306fe032c13f407b853e07ec3954057884a2ec408285b70016027405b401d8ab607ca008c5e3003a01ec30e838300ae026c2d8856b17da02341d081bd00b600440b98a95001500462b585b117da023404784db02260b1c02d852f00ba01a400883bd00fa189c31586650bde0c1c1428a5b1ab501ee04d8476803b19dc00185b905e2026c03d80a5003a16c42f185e101221db430b891b120a0e24108890f09f21aec04188cc803b038c00e81550b72178c2f080910eda15bc0b28629119a08cc05a8ace814b026c00585b90bc61784048876d0ade059448d8905123a23342d881e506fa11f41c88233159609cc564405786fe0df44724055868a1c6a024c0a7015100b61bb850e80470ddc61b400b8016008c2f188ec8047000c00586a30bc6002c42e8005004619dc13b40238c3a008c00589070b361fac02a85b1005a244433b87ab090a01242e188cf0dde287c35284bd1326248a02ac8fb03e2015a011c12d0017000c01180910b72008c00580c30f1d008e00185e3019a044c011800b05e200142dc85c10b761db452280d70bc2241400285b1148a1874163809b06fa246c55584f907221aec36186c70cfe03f428f83cf079a07bc132855b00aa105c11485d70c5e029462b856f00d6288206bc56b0bc21874137808d0a5e017411481ef04060df448d8aab0d761b0c363869701fa07241c78a9111f1033600185e30016008c2f080a98152216a011c023018719dc00240238046002c00280030b622fc401685e30b7602ac06184fb01921aec66440c99736032418187a70f4a020c3ce40c990ae21641a18c8a8047178c011800b05e200142e08087013600142d88bed07060df41d080c911fa23d41c881e307be23fc0ab8b308193000c30e80c91212080449340c9870213e40fa8ad10735021e08281510a51008e2f1800b0006001433083810c3a170401180ab03c604443a34023870216e4169861d05da17fc2ad80c901560b24232400b8006002c048800b000a18742f187e110a619dc5f887a1045a035c408400b800600142dc800b053a16c41a280870bc6178450f8ce90822030c3b68a450cc6033426c8a9d004605ac1b040cd884e10d44c1881902aa01ac0f28d230c3e1acc0bf40c3800a16c41a28ce9053a00b406684490b2a030c1b040cd868a16c414e84070662130413a84d10179021e0058005068a18742dc80870bc6178450f8ce9097a156c33180cd135e25ec23b85f509a6243a066c61d09ca04fc088812301be033447e88ff130223da066c0d5019a039448540df8fc603343f24087801600141a2861d0b72178c3b6885509ca198c42b81230199002e2f1800b000a021c30e85e101be0384466828f197215ba070c00501be13ec30e8bf103c6038414780e906fa324435d86c50cb62f5c06580cf01d6166c33b87a481d7159c20d844881d31f9c3f2859b08420df415540e197e21874465859b0cee1e7424285c30dde1af41af40df8c3a16e44bd87ed11a219dc5f887af1216012606784850b360cd2005c5e3010e001430e85b90092038400581e302da037c1be8c910d8a196c4528bd711ee03e40ac830d07062a7a06fc7e30fce107c2468d44801717842dc8a45001626bc06f8c9081c325ec47f87ed03c60e0406a860b122901263ee80491191037e65188a4810f178c0fb80050b62021c42a8801109e16e43b68bf1005a215c42c834305b1021e0fb861d1696178435d885b1736078c043402d884e0a0c01640db9636215c17d884281af079418180cf031a0acc37786570b861b046c540c997f6310c2c340c789ca193205ec4e505dd02de00181d0816b079430240798b62058a024c48d00ad00362138049001a01e2058cca3196902b61538a5c815707dc1808a9b03ed02a618187a8814f0c04182879281470d240ff82e481430c34595409f8ad6131204bc4cb08ad02462f08d4080eb1bfc03a408790a60d0c6998858810b10742b340838842159a03dc59b0b32048c180887680f3012461c4075986a09ac21280830c9e03ca01ac105029e028401a875e80af03542be87390b85012e06a8d77133501260418502808f178c5a8404392ae257c4b68993127500c62ba8030806f028c27a4031815a149a014c93b12be0f544b6402791e624ac1ea8916803b00e469a401980d60f5455140158bca24a2003c5e31135000e001801d000e0c241c64007800609ec001801d052e006400a861b0052009c018800702020fac0b281df0476133c0a1852c8063007414b8d1b0a2500a6001801d052e006400a861b09a600a425d84e112b900a600c8015003a0a5c2168a0b09a61ed45b14027803200540148026805f252c1c089368053007414b80190051009e001801d052e006400a861b0b5a06143dc80070436085c2898b7908621ed461a802703821d4c3a0847107fe116a013c5ad05da133c0af4019800616b400e82970626035c6c183f90f72007c28083930899005600a801d005e059200ac027000616b400c8015024e007414b803103d6184c5ec4031830a000c2d68027003200541e889b500f60704093801d052e) (q (ReplayFast.packedGroup 6 0x1c8444d854b03b503ae073856e81d316e400185e100dd039e2f08031800a000c2dc806f0062178c52287330e6e000c0578165123a02cc27d802b00a500c600285e1000602bc0f280090c3a063437780d30062039c15986570d82327c31440e78bc2000c05780cb01aa028461b80468063039c2f08003015e0794002861d00120ddc4ca814919ea07ec05980cf00620c344fc40e782e6002a069c61d0012170c0d0857b19490296178846f014901ee03d80d31105039604380e103822ad400280e4803b007442840e5834e06a206ecc3f17a602ca013c0271009030e2568625140a1122058c0b10d6902ee36c87110369011e02380c30bc60b3a00dc01b01ba02ec2264007800e2302071c1f704ae327a070c0030635037e5d3879f0bc61e7206dc009063d036600482ca81af00244224091812228b2069c00904bd03360048cfa8193002412d40bd8b6202f205cc0d5083e056420c88e914c502be3b98ba710fd01be00480ae80ab0d1414e8c61095a30aa015c1e509f60a3c1198bd30e1a17ec32b8651005618dc36986670e8a21042ab8559177a024c0bc83e904ce10040cd806e80a708cc0048bd700a6015432840b599362adc41240b3865a2e9c46e40a3974e028a055c41507e2330c1c440498b460122054c2f3118d029e1d583d8814b044c043c003010d028e59687968027007c00981ec81432e9c4d7409d848a197c5ab409b95f62d3c28e8b44812f2bf428d8b46811707942868ca317a501de00480a0809b001449588c7067a238a024c41f01aa2f7a019c0330ffa01344708003110e01dc04580cb0092033c2f387c68117000c04b89290006221c41c80330ffa022c15986570cb218dc310893d00d6094c1ad8180812f02cc4b5403380ee013447080330b1a11fa019c003110e0134470896b107207940478333066200cc273807f06361ed40ea81891189023e1a384c480ff139403ccadf03aa01e2026c003110e022c4b580b317a619443338839011e25bc119804d00fd023e0018887011625ac0598bd30ca2199c41c8929118a2d5c4b7408b8012000c27e407f907208cc44380b31ab224e45e9407d80121a7a03dc0090cf501c600480db10f222e4179890c80a708cc4168bd68083050c1ab808c807300142da800504b2153c1018052806701f403d80330082004c03f84ed007220246098071065e022c1ce85250dba117c095408780121c1a03fc1cf08c501f60b2880880f7073c00181ec80d307945f0406585422e3202bcaf30f0d003e00d800f03d90026001800900ca139c02b800900ca002c54a805b8ad6016a004c057001209da02bc00919a2220c02b867700cb240c004899c80af249417f87c480ab199c026c55b032a2ef2024c94f01aa1ff2013c7cd019e1e1a00ec15910f900460f2801c801300242d585c6801b151c00a400980222fc400482f10106003200ec5470099003600880090006003403e80490b622fb4297802700f6015c210801d0f1e0f7c1ea807b00d2167c1d08391072a2c64147835910c5012600881430a9e1a02013c5b1012e078a008c00d00060024013801100aa01a4024876d0bca1ec424580d30a8e0aba013c00d0006002402a8069000601242f287b1092a151c27c878f0712288c20a82390d860f4c09786b700ca12f43b8802680fb0b8c469407b90f21efc17f890c80d31f1c49482ff110d015e43e87c105fe245a02ac09b0406153c1cc86808093247c3e182ff10fd00760fb87c905fe24aa008c7bb12020bfc439400985e230740048a750022000c00682f10b6215ac5f6805b0a5e023403484f700ba320c00e83a1070a150c024887303ee005443c4049809201544178015107501561bf81e51ab609f446c823312b501264a7882b054a25442a38250802b107423a87ca8013334400182f1002a012402a837f05e2131c006876d12f601dc2a38c910d76199c004891f106a23741a78860801301dc2a384870322002202ac1050b6e080c2a785ed00a7158c29c401d8a9e267a00ac01506fe012200ac01119a234740068035013616c400a8967003a255200ac5b1001a0054586801d8722167c5bf89b70d2a12f4365801d0bad005600680148093004401accd1135d00c62d88054802319dc008800d05e211bc2d88003006a039c2b58031020a01ec2128a7f032209bc26b80d903da14bc02e83b7045e08a42a182df17fe28b45c2897b0ab60df424b403188de01242d8803100a601f2018c00308de00d455085b10c2e015c2d8823d053a0d1467482e90a5e04e409d8031045d015e516837d0eda109c06580b90a0625ec52e828b1346261a024c035013601ec548839701b100d62378049006a014c02b85b100fb28b45c2897b06fa324424b86bb0d86156c5cd86890bae354c25e84151326255202bc5b118722a9402b829d06ce141421a405798720c94213836b04e1012661a809a806b01ec2128c370c7200d2008c00d0022150c1878547009201fc494404981c6080c1fd4011801a0bc42378987001a0bc423788290b622ec40018165170a28b43b6897b03ca0f5464f83710d76156c5cd86cd0bae325425e899311b1003600180110bc201245f880110b7202ac27d85e300ae17042dd861d05e201f41698083001a198404382c90f19021e18180f903ca07143ce400d815613ec2dc800b0f1e00340f080c91add) (ReplayFast.packedGroup 6 0x1342c5856d0079003e00283d1005a000c0fb800b0ffe02e44a8400b92f60014007800b11c6000c0fb8043107600a40f28bd30ca2197432d84e700ae00ac0dd84f4805700141e8802d000607dc471828f0a52256c210824502ba231c0208032801f0014495400b92f6023c00281af005a25ec5f3895b084220ec495800303ee00a43318033020a1cbc46385b10ad6018403c40058072002c0028003001e00e4015854f00ea004c1cf821f043a016c185402b800a18740018013001e0e1c0238077000a00ac377865303c200e4001805b006a178c42e87eb00a21eaa01cc005006a16e404f899c806b01b400180050c3a002402780350bc600e4408818d10a5013e37780988073013c2dc86cf0006003c27383d117e200e4043802d0152048c2108073109e200464a81f680e7013c039880d103a0a3c6b140738ca606340f286b50c3a15145e9888e80db000c002802b0dde194c35e861d0012002c0f08c9f0a1a160c15681f6809f03ac0278bf100f20012027c0050cee00d2025c0090135010e2738086805300a44ab8bf1133900a602185b10096015c001888300521fec0678925034a01ec2f280a3005a222421088df068a25b4060893a8087012c02b8003110600a43fd892500f6230c070828d00da194432e804312ae01cc07d8ba9021e0d4c13c8a78808724942f28bf112c900a602188df02ca012c014807f01c100a600180c90086237c4b6802502ca2fc44ab80290096015c03d80831186043c0274043906e26740018883051e0c740648925015a16c425782490ad611f45f684bd174625b4040802909e6010c55686ad06aa19c441240ad863a012c03d88c301c203344ab85af08fa020401480ad1605033649288370096015c04e896c8097267449d807b07a200b427387fb01a6253400a80cd083e237c02588c3068a03044b6404b89ce1fec001888307a200b403d80d3129a107c1bd804a81a725b406988df07a200b45f889570842249400188830cee177c2f388c30b2e16b40658c150065034e27387fb07a200b40ac8bf112ae108449d892516ba1ab433886770346230a066c0031106253405cc0150171032649285e50145030633185db0bb200cc25e855b094102de0f282b281532e9c052c0a50dde239c483890d0d7a0d7c48540a5921a0266015800480e7220c461896512ae03043fd40538c1a02da016cba700e603e4039802d0a9202a400180a50192205c42c8899031a014a016c02d00e6003c01c8098815302a403940c98bc601ce5c2800310fa01cc46d828f12be20cc0f2893506fa02942fd8962814b000c0644073805a257c5f884e712a6015c2418016805b01cc0168003063221f406980730cee034c039802d063222f4378802d00e60c644af80a5006613e42a380fd10650296039802d0632245a039c073005a2e9c02b402d801e000c06b80f9000a00ac30e86ef0016078406686530d7a33dc15680cb0b0600b42274073974e039c4af80df122e069407180cf014a20cc0f282b30cb21884039893481cf037c07180cf014a001401586ef19ee078400540e3974e000c42c85e310f9037e5d382db0fcd034e5d38d3881530b1c002407b800601ea050c00f1289026e525882080fb0024054400f801e00d62b780e70d45003e00a800f000a00ac2f180350dea1a5c3768b9b0ad62fb41e8824908ae13cc0238111097a10ec1078d2c801f003c02dc0090009003e002800f0006002c01586ef0d7a07842f1807c801f002c1e8805b000a000c007816b1855016e5f8800b03c22a541e88005008e00ac2f186ef006a044432986910d0a016c5e980de80fb038c42e40158b4a16bc2d685b1005e01f41e880050e1e026c01981050006165c050837f0a8e2c04146887b002a22e2050c8c312ae257c03d8925051a012423a85cb0ff61a84266805681370014019800310f2220c00681f680fb16942d680d3006600bc1e889490b6222c42d78945000621cc4a684f912ea1944415807d0d6900be2d8802f01d2041a017c5a50b6200bc46085a50b622b6a017c5a5021225942d281090b5e25540508103051a16b4019809b09f200bc69f4109821216944d741098212041c2d285ad006613e4068841d02060a3404d8597195504262d285af1619041e2d2899c820b13e427f896c8207000c2d2876c813716bc2d28d1c812f025c04d40ad800602b41f040f796ca2f4c44640858b3e021204bc0970a32145c57a40d38bc600d60108035000a034a010c0f7120200840528350804323ec409800310aa03dc480802111fa13e46688551112a05dc35a88f50ca225d41e888f681ef000c47d802111fa15142dc881310aa01f40c680f700a71bbc015402180062d5448080a111f6152c03e88550a9e204c0c686ef0cc6158c66b85ad0bfe0aa401580208003000402940d3974e2402018c56f130d00ae2f185e10056246401888188057178c30e800917e2000c02385c30b36241c42b881503ca034a000c0010055040600084dc81ff24fc411823311a900462cf801081fb07946528acc81f3178c48840cd8bc62162059c5e50165028e1e8896480af1ec42f287c30f8a0f443e08003014603343c380570f661f2427d80f501be2fc43df84210e5e01fc3cd40f597a624e464a40f190d61f5c035880481df1794057400180060002074c0e90b72178c2f089af0122))) (q (ReplayFast.packedGroup 6 0x40b280210af2149c01a800d000608ac00989950ec20862010c00b0002003401982890ae614bc01384d50812103401680f10261007e00f8463004a00340228871000205940018bd90662008411e852f011a15e42ea853b0966251c03380bf00b2188c10c401f803e003401585790ad22a941ce83a6806b00cc014805d0a8e0392015c871001a0a2401384d7017e2a941d340278a4e175a012c00102ca16c41a28a1f00aa33a2011c58b088e00ba010c16b16b603145c640118aa2004200ec1d7008900665d380118022002a00ac1e517a6195c32886d30cce0a3c05a40118002004400a8017001a00cc00080310052007406b8021003202140524021805207942d0828f09fe008401680230caa1ae435f819f00d2032c12e4023803a0794119828f0c8219ac3688745108212ac4128d590aaa024c0ad833f0c9100860f2828f084e21a433586d1095608dc2aa401d83b22d5a00bc00300021db200ac0010165004603a8006801b158c11a8cd7001a1354297400d8a5e335c5d18577097a16b4000800304de103429b8b55005a002c048802906fa0f54006868700c6105405080c90072014c0f28ae4801b02bc030804b03ca352a000cba70052002c27d800d07a200b400180810132026c5f8808f0022014407580150012000200ac051051e10840f2808109f6028c2d18d650ace17f4320866b0ca20f5c1278745104a2b3c07b809303360402008c3d1005a2e9c0068bf1011e108404d8003013200a400584fb01061cbc051856b0cee031a006cba7001600a41e8800d002205cc014801907a200b4011803d07aa13ec0018017002a007401c804700b610842d18bdf0196179c013401d83ca01ac1be8aa2802f005c0144011805200641e8802d004600f427d8011002f038c050802100e61cbc0364011805200641e8802d007a0f5427d80030022139c02180570856038400e8025002e29f408d8121024a297c55889bb01da06ec02f401d89f600640328421003a013c023805b051e168c01d401d884213ec0f280f501721cbc0264011808200ac0088d7100f90056001801d015201c4069817b0bba005200ec3d50842005405c804d051a168c5b78bdf17de156c06584bd06c6112200ac28f02b22d7435386ad0d7e19c42cb8bd506760302006c019001a00b400a803d00160f5400184fb011201dc06485a3084200d416b803700f200741488d36806f0064005802d001a00541ea803d0006022401a807b004a00dc074803f1476021c1ac834f0bbe28dc51e858b0a5e17442e98437082500fe07085e7028e13d201ac003019201dc03d800b09ce015c043842b01c200d404e80fb00f2009453e403d800600b42b5803f007a131416b403f82e600fc1a280090006002c27d84ed097a01944c986a90da6324c02480e680cb0324069803903ca03d201fc5b10006002c33180c10836037c0328447089200fc33b80f2807b15ac2d8800b005a00f40608421098a00aa01ec00b013e0d142d88bed0ad6002401e84ed051e17543168cb900f901262d8842101820cec27d8049051e065c69d81f880930d14004867709da015c25e80cf1326013c3538655016d0056001800b09f6006405580d9010602640478015014615ac33b84ed098a015c061807f019e05ec0288345053a130405e40158842000c04c872f0135003600c802d0016008c04780030132020c06c8439002a107c27d800d0bb2012403f84c5013615ac39780a28093000c04c80d502f6012402883450145003600c802d0016008c0478563001a00ca011c439002a107c0608439002a2fb427684bd0baa17d4316854304d900665f880030eda00640f280308033008c066802d001613ec01881650122291c1be801880eb179403a4023801602cc001876d09f603440198663067603e433586550d72067c30785110196008c4d740f980061db4059828f104a00c2068c0030eda0a3c2d788bb0d76199c36680b500610336001876d0df2134c2d4800b0ab6158c066833b006602cc45d85470d760dc433383d317aa055464040cd8016000c3b6816507e60334523408583ca02142cf8451051e151c5e383d101c5021627c81e5135e021435d80d10a2102ce05980b881e30f5404840cd81a228d44d7404b819a264c6a14005800a012a014c0050051030600280c081d7001407f40e9800a03c2013c005004d015e0028056803b001400e4033800a00ca073c0050ea1034600280d081c7001438740df800a18fa06bc0050e7d034e00288d8819b00144aa40c9800a21e205cc00511a502b6002891e8157001449840a3800a22a204dc00510450266002886a811f00144994083800a23ca040c0050e9101fe00287f080fb00143e6407b800a218a03cc00510a101de002884c80eb00144514073800a22c2036c00510550186002883480b700144104051800a2352027c005101d01360028890808f00144054041800a1fba01ec0050fbd00e6002882e806b0014402402b800a1fd2008c0050fb5002e002892b00161b5a007c37d0155002e002800303ee003c005802b068a198c019802919d2156c272895b002220ea015c97b000a000c0fb88c7001e002c1e88bf1005a256c210802910761cbc08282a90065003e002807c8017001400181f711c60a3c00587ff0bca25a41e8802d001e2fc44ad817b0196033c02b86770892) (q (ReplayFast.packedGroup 3 0x1ac0078028800b00040058ba7002a004c2a18003005213e400b83890d861a24003806f05e6001420180da800f004c2a1800b174e00a400a84f9002e00040034017813603f4051400786fa00c42f280b1000d0056009800d0aa200ca005c0130ae216c40048013000233a41a285510015004e009801919a2004c00c85b100120004005c00b0052005c05980150061004e00985af001a02ec00e80130b4a00340198001005e162c0018449003615e4110820d014e025c037841501b1006e0008013005e16340b280030b9e17441f98333003605aa00ec001002616bc00687110045004e2e2801f054600340128593003a) (ReplayFast.packedGroup 2 0x4c2a880070026150c0068001000600cc0028011005200243b680310bca079404a80dc800b00140008164800f00140008165002600440048ba70172000c03d800d0066150c02d802909f2022a002c0070006000400280ee800f004c2a880150002016c05680410106))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21376 : (runProg 6 (evenMask 217) (s21376,get4 s21376 0) p21376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h36 h64 h69 h79 h84 h96 h104 h108 h118 h120 h127
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u127 Z3211 127)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have good : Claims4 f s21376 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5195 u86 86) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z950 84),(R Z6913 u108 108),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u7 Z1993 7),Z3382⟩,⟨⟨(R u7 Z317 7),(R (R Z5404 u114 114) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z7265,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R u36 Z2250 36),Z3663⟩,⟨⟨Z519,(R Z5615 u96 96),Z519,Z519⟩,⟨Z1407,(R Z7639 u108 108),Z1407,Z1407⟩,(R u121 Z2547 121),Z4021⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6733,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1729,(R u57 Z2945 57),Z4749⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z5245 u86 86) u96 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1013 84),Z6952,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u57 Z2095 57),Z3456⟩,⟨⟨(R u71 Z361 71),(R (R Z5439 u96 96) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z7358 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2316 u46 46) u61 61),Z3722⟩,⟨⟨Z553,(R (R Z5638 u96 96) u114 114),Z553,Z553⟩,⟨Z1464,(R Z7750 u108 108),Z1464,Z1464⟩,Z2637,(R Z4299 u117 117)⟩,⟨⟨(R u7 Z725 7),Z6795,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1816 u100 100),(R u57 Z3033 57),(R (R Z4827 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5317,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u117 117),(R Z7012 u108 108),(R (R (R Z1073 u69 69) u86 86) u117 117),(R (R (R Z1073 u69 69) u86 86) u117 117)⟩,(R (R Z2161 u46 46) u58 58),Z3530⟩,⟨⟨(R u65 Z427 65),Z5492,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1338 u122 122),(R Z7470 u108 108),(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2405,Z3780⟩,⟨⟨Z578,Z5754,Z578,Z578⟩,⟨(R Z1577 u63 63),Z7822,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2665,(R Z4462 u96 96)⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z6856,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,(R u36 Z1833 36),(R u64 Z3090 64),Z4881⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5348 u96 96) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z7148 u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2228,Z3575⟩,⟨⟨Z478,Z5579,Z478,Z478⟩,⟨Z1384,Z7533,Z1384,Z1384⟩,(R u64 Z2462 64),Z3835⟩,⟨⟨Z631,Z5830,Z631,Z631⟩,(R u1 Z1672 1),(R (R Z2850 u56 56) u63 63),(R Z4634 u117 117)⟩,⟨⟨Z864,Z6890,Z864,Z864⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),(R u64 (R u62 Z3276 62) 64),(R (R Z4980 u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5212 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z999 84),Z6925,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u71 Z2018 71),Z3388⟩,⟨⟨(R u71 Z329 71),(R Z5413 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z7274 u108 108),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,Z2254,Z3677⟩,⟨⟨(R Z540 u79 79),(R Z5620 u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u84 Z1422 84),Z7661,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2576,(R (R Z4202 u86 86) u96 96)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z6753,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R (R Z1762 u100 100) u114 114),(R u121 Z2955 121),Z4784⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5273 u86 86) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1017 84),Z6972,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u121 Z2117 121),Z3472⟩,⟨⟨(R u71 Z366 71),(R Z5462 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1288,Z7405,Z1288,Z1288⟩,(R Z2321 u61 61),Z3738⟩,⟨⟨Z557,(R Z5645 u96 96),Z557,Z557⟩,⟨Z1484,(R (R Z7759 u104 104) u108 108),Z1484,Z1484⟩,Z2651,(R Z4399 u114 114)⟩,⟨⟨Z774,Z6811,Z774,Z774⟩,(R u36 Z1821 36),(R u121 Z3047 121),(R Z4831 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5321 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z7023 u108 108),Z1079,Z1079⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3545⟩,⟨⟨Z436,(R Z5511 u96 96),Z436,Z436⟩,⟨Z1346,Z7504,Z1346,Z1346⟩,Z2428,Z3786⟩,⟨⟨Z593,Z5766,Z593,Z593⟩,⟨(R u127 Z1597 127),(R Z7828 u108 108),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u36 Z2674 36),(R Z4545 u102 102)⟩,⟨⟨(R u1 Z817 1),(R Z6864 u104 104),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u36 Z1837 36),(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z4899 u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z5369 u102 102) u117 117),Z247,Z247⟩,⟨(R u71 Z1158 71),Z7200,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2237 u108 108),Z3591⟩,⟨⟨Z482,(R (R Z5600 u96 96) u102 102),Z482,Z482⟩,⟨Z1390,Z7595,Z1390,Z1390⟩,Z2472,Z3841⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5848 u117 117),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,(R u65 Z1695 65),(R u127 (R u120 Z2859 120) 127),(R Z4651 u114 114)⟩,⟨⟨(R u84 Z892 84),Z6894,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1931,Z3319,(R Z4984 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5236 u86 86) u96 96) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1004 84),Z6932,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u71 Z2023 71),Z3427⟩,⟨⟨(R u7 Z335 7),Z5429,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z7308,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2258,Z3708⟩,⟨⟨(R Z545 u79 79),(R (R Z5626 u96 96) u114 114),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1430,Z7675,Z1430,Z1430⟩,(R (R Z2585 u54 54) u58 58),(R Z4222 u86 86)⟩,⟨⟨(R u7 Z707 7),(R Z6759 u104 104),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u36 Z1773 36),(R u121 Z2962 121),Z4789⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5288 u86 86) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z6977 u104 104),Z1023,Z1023⟩,(R u121 Z2125 121),Z3500⟩,⟨⟨(R u1 Z389 1),Z5471,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z7447,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2339,Z3754⟩,⟨⟨Z564,(R Z5715 u102 102),Z564,Z564⟩,⟨(R (R Z1495 u94 94) u125 125),Z7797,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2657,(R Z4438 u96 96)⟩,⟨⟨Z781,Z6831,Z781,Z781⟩,(R u36 Z1825 36),(R u127 (R u121 Z3057 121) 127),(R Z4836 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5338,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z7043,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2189,Z3563⟩,⟨⟨Z453,(R (R Z5517 u96 96) u117 117),Z453,Z453⟩,⟨Z1358,(R Z7508 u108 108),Z1358,Z1358⟩,(R u127 Z2435 127),Z3805⟩,⟨⟨(R Z597 u108 108),(R Z5784 u117 117),(R Z597 u108 108),(R Z597 u108 108)⟩,Z1614,(R u120 (R u84 Z2710 84) 120),(R Z4574 u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z6876 u104 104),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u36 Z1844 36),(R u127 Z3255 127),(R Z4939 u96 96)⟩⟩,⟨⟨⟨Z284,(R Z5378 u117 117),Z284,Z284⟩,⟨(R u71 Z1167 71),Z7205,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2241,Z3596⟩,⟨⟨Z486,(R (R (R Z5604 u96 96) u102 102) u117 117),Z486,Z486⟩,⟨Z1394,(R Z7608 u108 108),Z1394,Z1394⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),Z3861⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z6713,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,(R u65 Z1703 65),(R u120 (R u118 Z2905 118) 120),(R Z4675 u114 114)⟩,⟨⟨Z932,Z6898,Z932,Z932⟩,(R (R Z1950 u46 46) u54 54),Z3327,(R Z5010 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5240 u86 86) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1008 84),Z6940,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R Z2054 u56 56),Z3446⟩,⟨⟨(R u7 Z341 7),(R Z5435 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1270 121),Z7336,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u36 Z2262 36),Z3715⟩,⟨⟨Z549,(R (R Z5632 u96 96) u114 114),Z549,Z549⟩,⟨(R u84 Z1440 84),Z7712,(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2620,Z4274⟩,⟨⟨(R u7 Z716 7),Z6786,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1808,(R u57 Z3020 57),(R Z4800 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5305 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,(R Z6988 u108 108),Z1049,Z1049⟩,Z2136,Z3506⟩,⟨⟨(R u65 Z418 65),Z5479,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,Z7462,Z1322,Z1322⟩,(R (R Z2346 u110 110) u125 125),Z3763⟩,⟨⟨Z573,(R (R Z5738 u102 102) u114 114),Z573,Z573⟩,⟨(R Z1499 u125 125),(R (R Z7808 u104 104) u108 108),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2661,(R (R Z4447 u96 96) u114 114)⟩,⟨⟨Z797,Z6841,Z797,Z797⟩,(R u36 Z1829 36),Z3071,(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5344 u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1135 7),(R Z7078 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2212,Z3569⟩,⟨⟨Z470,Z5557,Z470,Z470⟩,⟨Z1364,Z7522,Z1364,Z1364⟩,(R Z2449 u79 79),Z3823⟩,⟨⟨Z609,Z5809,Z609,Z609⟩,(R u64 Z1624 64),(R (R Z2744 u54 54) u61 61),(R Z4607 u117 117)⟩,⟨⟨(R u65 Z853 65),Z6886,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1893,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z4953 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),Z5388,(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,⟨(R u71 Z1174 71),Z7238,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2246,Z3644⟩,⟨⟨Z497,(R Z5610 u96 96),Z497,Z497⟩,⟨Z1400,Z7622,Z1400,Z1400⟩,(R u57 Z2509 57),Z3866⟩,⟨⟨Z657,Z6720,Z657,Z657⟩,(R u36 Z1715 36),(R (R u120 (R Z2929 u104 104) 120) u128 128),Z4735⟩,⟨⟨Z943,Z6903,Z943,Z943⟩,(R u7 Z1986 7),Z3353,Z5040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5204 u86 86) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z952 84),Z6917,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u7 Z1996 7),Z3384⟩,⟨⟨(R u71 Z319 71),(R Z5406 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z7267 u104 104),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R u36 Z2251 36),Z3671⟩,⟨⟨Z522,(R Z5617 u96 96),Z522,Z522⟩,⟨Z1410,Z7646,Z1410,Z1410⟩,(R u121 Z2548 121),Z4023⟩,⟨⟨Z679,Z6738,Z679,Z679⟩,(R (R (R Z1759 u100 100) u102 102) u114 114),(R u57 Z2946 57),(R (R Z4771 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5266 u86 86) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1014 84),Z6953,(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R u57 Z2099 57),Z3458⟩,⟨⟨(R u71 Z362 71),(R Z5441 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),Z7377,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2318 u46 46) u61 61),Z3733⟩,⟨⟨Z554,(R (R (R Z5639 u96 96) u114 114) u117 117),Z554,Z554⟩,⟨(R (R Z1469 u30 30) u61 61),Z7752,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2642,(R Z4317 u96 96)⟩,⟨⟨Z758,Z6800,Z758,Z758⟩,Z1817,(R u57 Z3034 57),(R Z4828 u96 96)⟩⟩,⟨⟨⟨Z87,Z5318,Z87,Z87⟩,⟨(R (R (R Z1074 u69 69) u86 86) u117 117),Z7014,(R (R (R Z1074 u69 69) u86 86) u117 117),(R (R (R Z1074 u69 69) u86 86) u117 117)⟩,(R (R Z2162 u46 46) u58 58),Z3531⟩,⟨⟨(R u65 Z428 65),(R Z5497 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z7475 u108 108),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R Z2425 u63 63),Z3782⟩,⟨⟨Z580,(R Z5757 u117 117),Z580,Z580⟩,⟨(R Z1579 u63 63),(R (R Z7823 u104 104) u108 108),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2666,(R Z4514 u102 102)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z6858 u104 104),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,(R u36 Z1834 36),(R Z3095 u58 58),Z4887⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5350 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z7192,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2232,Z3579⟩,⟨⟨Z479,(R Z5582 u117 117),Z479,Z479⟩,⟨Z1387,(R Z7542 u108 108),Z1387,Z1387⟩,Z2463,Z3837⟩,⟨⟨Z632,(R Z5833 u117 117),Z632,Z632⟩,(R u65 Z1689 65),(R u127 (R u120 Z2856 120) 127),(R Z4635 u117 117)⟩,⟨⟨Z871,Z6891,Z871,Z871⟩,(R (R Z1923 u69 69) u117 117),(R u64 (R u62 Z3277 62) 64),(R Z4981 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5220 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1000 84),Z6926,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u71 Z2019 71),Z3390⟩,⟨⟨(R u71 Z332 71),(R Z5418 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z7282,Z1235,Z1235⟩,Z2255,Z3679⟩,⟨⟨(R Z541 u79 79),(R (R Z5621 u96 96) u117 117),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1423,(R Z7663 u108 108),Z1423,Z1423⟩,(R (R Z2581 u54 54) u58 58),(R (R Z4203 u86 86) u96 96)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6754,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R (R Z1763 u102 102) u114 114),(R u121 Z2956 121),Z4785⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5275 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1019 84),Z6974,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u121 Z2119 121),Z3473⟩,⟨⟨(R u71 Z368 71),Z5464,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1302,(R Z7407 u108 108),Z1302,Z1302⟩,Z2332,Z3739⟩,⟨⟨Z558,(R (R Z5648 u96 96) u117 117),Z558,Z558⟩,⟨Z1485,(R Z7764 u108 108),Z1485,Z1485⟩,Z2652,(R (R Z4426 u96 96) u102 102)⟩,⟨⟨Z777,(R Z6813 u104 104),Z777,Z777⟩,(R u36 Z1822 36),(R u121 Z3048 121),(R (R Z4832 u96 96) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5322,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,Z7025,Z1082,Z1082⟩,(R (R Z2186 u108 108) u122 122),Z3546⟩,⟨⟨Z440,(R Z5512 u96 96),Z440,Z440⟩,⟨Z1347,Z7505,Z1347,Z1347⟩,(R u127 Z2430 127),Z3789⟩,⟨⟨(R Z594 u108 108),Z5772,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1600 u79 79) u96 96),Z7842,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u36 Z2680 36),(R Z4546 u102 102)⟩,⟨⟨(R u1 Z823 1),(R Z6865 u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u36 Z1838 36),(R (R Z3121 u108 108) u122 122),(R (R Z4924 u86 86) u96 96)⟩⟩,⟨⟨⟨Z267,(R Z5371 u102 102),Z267,Z267⟩,⟨(R u71 Z1161 71),Z7202,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2238 u108 108),Z3593⟩,⟨⟨Z483,(R (R Z5601 u96 96) u102 102),Z483,Z483⟩,⟨Z1391,Z7596,Z1391,Z1391⟩,(R Z2476 u46 46),Z3854⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5855 u114 114),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,(R u65 Z1698 65),(R u127 (R u120 Z2860 120) 127),Z4655⟩,⟨⟨(R u84 Z904 84),Z6895,(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R Z1945 u46 46) u54 54),Z3323,(R (R Z4985 u96 96) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5237 u86 86) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1005 84),Z6934,(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R Z2024 u104 104),Z3433⟩,⟨⟨(R u7 Z337 7),(R (R Z5432 u96 96) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1254 57),Z7314,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u36 Z2259 36),Z3710⟩,⟨⟨Z546,(R Z5627 u96 96),Z546,Z546⟩,⟨(R u84 Z1434 84),Z7705,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R Z2586 u54 54) u58 58),(R Z4227 u86 86)⟩,⟨⟨(R u7 Z710 7),(R Z6760 u108 108),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1782,(R u121 Z2963 121),Z4792⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5290 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,(R Z6978 u108 108),Z1032,Z1032⟩,(R u121 Z2126 121),Z3501⟩,⟨⟨(R u1 Z398 1),Z5473,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z7449 u108 108),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R (R Z2342 u110 110) u125 125),Z3756⟩,⟨⟨Z565,(R Z5723 u102 102),Z565,Z565⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7798 u104 104),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2658,(R Z4441 u96 96)⟩,⟨⟨Z783,Z6832,Z783,Z783⟩,(R u36 Z1826 36),(R u121 Z3058 121),(R Z4857 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5341 u96 96) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z7049 u108 108),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2196,Z3564⟩,⟨⟨Z456,(R Z5519 u96 96),Z456,Z456⟩,⟨Z1359,Z7509,Z1359,Z1359⟩,(R u127 Z2439 127),Z3806⟩,⟨⟨(R Z598 u108 108),Z5794,(R Z598 u108 108),(R Z598 u108 108)⟩,(R u64 Z1615 64),Z2735,(R Z4575 u117 117)⟩,⟨⟨(R u65 Z847 65),(R Z6879 u108 108),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1871,(R u127 Z3256 127),Z4942⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u86 86),Z5380,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R u71 Z1169 71),Z7206,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2243,Z3610⟩,⟨⟨Z487,(R (R Z5606 u96 96) u102 102),Z487,Z487⟩,⟨Z1395,Z7612,Z1395,Z1395⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),Z3862⟩,⟨⟨Z652,Z6716,Z652,Z652⟩,(R u65 Z1704 65),(R u120 (R u118 Z2908 118) 120),(R (R Z4679 u114 114) u117 117)⟩,⟨⟨(R Z938 u20 20),Z6899,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1977,Z3339,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5241 u86 86) u96 96) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),(R Z6942 u108 108),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2083,Z3447⟩,⟨⟨(R u7 Z342 7),(R Z5436 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1271 121),Z7337,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2295,Z3716⟩,⟨⟨Z550,(R Z5633 u96 96),Z550,Z550⟩,⟨(R Z1443 u96 96),(R Z7713 u104 104),(R Z1443 u96 96),(R Z1443 u96 96)⟩,Z2623,Z4275⟩,⟨⟨(R u7 Z719 7),(R Z6788 u104 104),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1813 u100 100),(R u57 Z3021 57),Z4811⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5308 u86 86) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1060,Z6995,Z1060,Z1060⟩,(R (R Z2157 u46 46) u58 58),Z3519⟩,⟨⟨(R u65 Z421 65),(R Z5484 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,(R Z7463 u104 104),Z1328,Z1328⟩,(R Z2347 u125 125),Z3775⟩,⟨⟨Z574,(R (R Z5741 u102 102) u114 114),Z574,Z574⟩,⟨Z1553,(R Z7810 u104 104),Z1553,Z1553⟩,Z2662,(R Z4451 u96 96)⟩,⟨⟨Z799,Z6842,Z799,Z799⟩,(R u36 Z1830 36),(R u64 Z3078 64),Z4866⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5345 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1137 7),Z7089,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2213,Z3570⟩,⟨⟨Z472,Z5564,Z472,Z472⟩,⟨Z1366,Z7525,Z1366,Z1366⟩,Z2454,Z3825⟩,⟨⟨Z615,(R Z5812 u117 117),Z615,Z615⟩,(R u64 Z1626 64),Z2825,Z4623⟩,⟨⟨(R u65 Z854 65),Z6887,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1908,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4964⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5393 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1175 71),(R Z7244 u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u36 Z2247 36),Z3645⟩,⟨⟨Z503,(R (R Z5611 u96 96) u114 114),Z503,Z503⟩,⟨Z1401,(R Z7625 u104 104),Z1401,Z1401⟩,(R u57 Z2512 57),Z3868⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6725,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u36 Z1723 36),(R u57 Z2939 57),Z4736⟩,⟨⟨(R u84 Z945 84),Z6905,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u7 Z1987 7),Z3355,(R Z5045 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5206 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,Z6919,Z969,Z969⟩,(R u7 Z1997 7),Z3385⟩,⟨⟨(R u71 Z321 71),(R Z5408 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z7268 u108 108),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,Z2252,Z3674⟩,⟨⟨Z529,(R Z5618 u96 96),Z529,Z529⟩,⟨Z1413,(R Z7648 u108 108),Z1413,Z1413⟩,(R (R Z2556 u114 114) u117 117),(R Z4191 u86 86)⟩,⟨⟨Z680,(R Z6744 u108 108),Z680,Z680⟩,(R (R Z1760 u100 100) u102 102),(R u57 Z2947 57),(R Z4777 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5268 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1015 84),(R Z6955 u108 108),(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u121 Z2112 121),Z3469⟩,⟨⟨(R u71 Z363 71),(R Z5454 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),Z7387,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2319 u46 46) u61 61),Z3735⟩,⟨⟨Z555,(R (R Z5641 u96 96) u114 114),Z555,Z555⟩,⟨(R (R Z1470 u30 30) u61 61),Z7753,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2647,(R Z4318 u96 96)⟩,⟨⟨Z770,(R Z6802 u108 108),Z770,Z770⟩,(R u36 Z1819 36),(R u127 (R u121 Z3045 121) 127),(R Z4829 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5319,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1075 u69 69) u117 117),Z7016,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,Z2171,Z3533⟩,⟨⟨(R u65 Z430 65),Z5501,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1340 u94 94) u122 122),Z7491,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R Z2426 u63 63),Z3783⟩,⟨⟨Z583,Z5759,Z583,Z583⟩,⟨(R u127 Z1592 127),(R Z7825 u104 104),(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2668,(R (R Z4531 u102 102) u114 114)⟩,⟨⟨Z811,(R Z6859 u108 108),Z811,Z811⟩,(R u36 Z1835 36),(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z4892 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5363 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z7194,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2233,Z3583⟩,⟨⟨Z480,(R (R Z5598 u96 96) u102 102),Z480,Z480⟩,⟨Z1388,(R Z7552 u104 104),Z1388,Z1388⟩,(R u64 Z2464 64),Z3839⟩,⟨⟨Z635,(R Z5841 u114 114),Z635,Z635⟩,(R u65 Z1692 65),(R u120 Z2857 120),Z4642⟩,⟨⟨Z882,Z6892,Z882,Z882⟩,Z1925,(R u64 (R u62 Z3280 62) 64),(R Z4982 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5222 u86 86) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1002 84),Z6930,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u71 Z2021 71),Z3403⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z5420 u102 102),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u57 Z1239 57),(R Z7288 u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u36 Z2256 36),Z3696⟩,⟨⟨Z543,(R Z5623 u96 96),Z543,Z543⟩,⟨(R u84 Z1428 84),(R Z7673 u104 104),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R Z2582 u54 54) u58 58),(R (R Z4211 u86 86) u102 102)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6756,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R (R (R Z1764 u100 100) u102 102) u114 114),(R u121 Z2957 121),(R Z4786 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5277 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1021 84),Z6975,(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u121 Z2121 121),Z3491⟩,⟨⟨(R Z386 u104 104),Z5465,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1310 u30 30) u58 58),Z7428,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2334,Z3741⟩,⟨⟨Z560,(R Z5708 u102 102),Z560,Z560⟩,⟨Z1487,(R Z7765 u108 108),Z1487,Z1487⟩,Z2655,(R Z4430 u96 96)⟩,⟨⟨Z779,Z6818,Z779,Z779⟩,(R u36 Z1823 36),(R u127 (R u121 Z3055 121) 127),(R Z4833 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5325,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,Z7026,Z1088,Z1088⟩,(R (R Z2187 u110 110) u122 122),Z3547⟩,⟨⟨Z441,(R Z5514 u96 96),Z441,Z441⟩,⟨Z1349,Z7506,Z1349,Z1349⟩,Z2432,Z3801⟩,⟨⟨(R Z595 u108 108),(R Z5777 u114 114),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1611,(R (R Z7844 u104 104) u108 108),Z1611,Z1611⟩,(R u120 Z2697 120),Z4563⟩,⟨⟨(R u65 Z840 65),Z6867,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u36 Z1839 36),(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z4935 u86 86)⟩⟩,⟨⟨⟨Z268,Z5373,Z268,Z268⟩,⟨(R u71 Z1163 71),Z7203,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2239 u108 108),Z3594⟩,⟨⟨Z484,(R (R (R Z5602 u96 96) u102 102) u114 114),Z484,Z484⟩,⟨Z1392,Z7605,Z1392,Z1392⟩,(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),Z3858⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5858 u114 114) u117 117),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,(R u65 Z1700 65),(R u127 Z2868 127),(R Z4659 u117 117)⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R Z6896 u104 104),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,(R (R Z1948 u46 46) u54 54),Z3325,(R (R Z4987 u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5238 u86 86) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1006 84),Z6936,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u36 Z2041 36),Z3439⟩,⟨⟨(R u7 Z339 7),(R Z5433 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1265 121),Z7326,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u36 Z2260 36),Z3712⟩,⟨⟨Z547,(R (R Z5628 u96 96) u117 117),Z547,Z547⟩,⟨(R u84 Z1435 84),(R Z7707 u104 104),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2613,(R (R Z4239 u86 86) u117 117)⟩,⟨⟨(R u7 Z713 7),Z6783,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1791,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4793 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5296 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,Z6979,Z1044,Z1044⟩,(R u121 Z2128 121),Z3503⟩,⟨⟨Z410,Z5474,Z410,Z410⟩,⟨Z1316,Z7451,Z1316,Z1316⟩,(R (R Z2344 u110 110) u125 125),Z3757⟩,⟨⟨Z566,(R Z5730 u102 102),Z566,Z566⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7799 u108 108),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2659,(R Z4442 u96 96)⟩,⟨⟨Z784,(R Z6834 u104 104),Z784,Z784⟩,(R u36 Z1827 36),(R u121 Z3059 121),Z4859⟩⟩,⟨⟨⟨Z141,(R Z5342 u96 96),Z141,Z141⟩,⟨Z1129,Z7072,Z1129,Z1129⟩,Z2207,Z3566⟩,⟨⟨Z459,(R Z5540 u102 102),Z459,Z459⟩,⟨Z1362,Z7516,Z1362,Z1362⟩,(R u127 Z2441 127),Z3808⟩,⟨⟨Z599,Z5800,Z599,Z599⟩,(R u64 Z1616 64),(R (R Z2740 u54 54) u61 61),Z4582⟩,⟨⟨(R u65 Z849 65),Z6884,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1879,(R u127 Z3257 127),(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z5382,(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,⟨(R u71 Z1171 71),(R Z7211 u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u36 Z2244 36),Z3613⟩,⟨⟨Z488,(R Z5608 u96 96),Z488,Z488⟩,⟨Z1397,(R Z7613 u104 104),Z1397,Z1397⟩,(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),Z3863⟩,⟨⟨Z653,Z6717,Z653,Z653⟩,Z1706,(R u120 Z2911 120),(R Z4695 u117 117)⟩,⟨⟨(R Z940 u20 20),Z6900,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u7 Z1981 7),Z3341,Z5027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5242 u86 86) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1011 84),Z6944,(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R u57 Z2086 57),Z3451⟩,⟨⟨(R u7 Z343 7),(R (R Z5437 u96 96) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1274 121),(R Z7338 u104 104),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2310,Z3718⟩,⟨⟨Z551,(R (R Z5634 u96 96) u117 117),Z551,Z551⟩,⟨Z1447,(R Z7744 u108 108),Z1447,Z1447⟩,Z2632,Z4283⟩,⟨⟨(R u7 Z720 7),(R Z6789 u108 108),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1814 u100 100),(R u57 Z3022 57),(R Z4813 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5314 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1070 u69 69) u86 86),Z7003,(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,(R (R Z2159 u46 46) u58 58),Z3524⟩,⟨⟨(R u65 Z422 65),Z5486,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z7464 u108 108),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2401,Z3776⟩,⟨⟨Z575,(R Z5745 u102 102),Z575,Z575⟩,⟨Z1554,(R Z7813 u108 108),Z1554,Z1554⟩,Z2663,(R (R Z4454 u96 96) u117 117)⟩,⟨⟨Z802,(R Z6843 u104 104),Z802,Z802⟩,(R u36 Z1831 36),(R u64 Z3088 64),Z4869⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5346 u96 96) u114 114),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1139 7),Z7112,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2214,Z3572⟩,⟨⟨Z473,Z5570,Z473,Z473⟩,⟨Z1373,(R Z7527 u108 108),Z1373,Z1373⟩,Z2459,Z3830⟩,⟨⟨Z620,Z5821,Z620,Z620⟩,Z1659,Z2837,(R Z4627 u114 114)⟩,⟨⟨(R u65 Z856 65),Z6888,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z4966 u96 96)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5395,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,Z7251,Z1182,Z1182⟩,Z2248,Z3653⟩,⟨⟨Z515,(R Z5612 u96 96),Z515,Z515⟩,⟨Z1404,(R Z7626 u104 104),Z1404,Z1404⟩,(R u57 Z2515 57),Z3875⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z6727 u108 108),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u36 Z1724 36),(R u57 Z2940 57),(R Z4738 u96 96)⟩,⟨⟨(R u84 Z947 84),Z6906,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u7 Z1990 7),Z3372,Z5049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5209 u86 86) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z998 84),Z6920,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u71 Z2016 71),Z3386⟩,⟨⟨(R u71 Z322 71),Z5410,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z7273 u104 104),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,(R u36 Z2253 36),Z3675⟩,⟨⟨Z535,(R (R Z5619 u96 96) u114 114),Z535,Z535⟩,⟨(R Z1415 u20 20),Z7660,(R Z1415 u20 20),(R Z1415 u20 20)⟩,Z2563,(R Z4199 u86 86)⟩,⟨⟨Z683,Z6749,Z683,Z683⟩,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4782 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5269 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1016 84),Z6965,(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u121 Z2115 121),Z3471⟩,⟨⟨(R u71 Z365 71),(R (R Z5458 u102 102) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1282,Z7399,Z1282,Z1282⟩,(R (R Z2320 u46 46) u61 61),Z3737⟩,⟨⟨Z556,(R (R Z5643 u96 96) u117 117),Z556,Z556⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7755 u108 108),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2649,(R Z4319 u96 96)⟩,⟨⟨Z771,Z6810,Z771,Z771⟩,(R u36 Z1820 36),(R u121 Z3046 121),(R Z4830 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5320,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z7022 u104 104),Z1077,Z1077⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3534⟩,⟨⟨(R u65 Z431 65),(R Z5504 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,Z7492,Z1341,Z1341⟩,(R Z2427 u63 63),Z3784⟩,⟨⟨Z584,(R Z5764 u117 117),Z584,Z584⟩,⟨(R u127 Z1594 127),(R Z7826 u104 104),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u36 Z2669 36),(R (R Z4539 u102 102) u117 117)⟩,⟨⟨(R u1 Z814 1),Z6861,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u36 Z1836 36),(R (R Z3119 u122 122) u128 128),Z4896⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5365 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R Z7198 u108 108),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2236 u108 108),Z3589⟩,⟨⟨Z481,(R (R Z5599 u96 96) u102 102),Z481,Z481⟩,⟨Z1389,Z7590,Z1389,Z1389⟩,(R u64 Z2471 64),Z3840⟩,⟨⟨Z644,Z5845,Z644,Z644⟩,(R u65 Z1694 65),(R u120 Z2858 120),Z4643⟩,⟨⟨(R Z885 u20 20),Z6893,(R Z885 u20 20),(R Z885 u20 20)⟩,Z1928,Z3318,(R Z4983 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5233 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1003 84),Z6931,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u71 Z2022 71),Z3425⟩,⟨⟨Z334,Z5426,Z334,Z334⟩,⟨(R u57 Z1242 57),Z7301,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u36 Z2257 36),Z3707⟩,⟨⟨(R Z544 u79 79),(R Z5625 u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u84 Z1429 84),(R Z7674 u108 108),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2584 u58 58),(R Z4215 u86 86)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6757,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1765,(R u121 Z2961 121),(R Z4788 u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5283 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1022 84),Z6976,(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u121 Z2123 121),Z3498⟩,⟨⟨Z387,(R Z5469 u117 117),Z387,Z387⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z7440 u108 108),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2336,Z3750⟩,⟨⟨Z563,(R Z5709 u102 102),Z563,Z563⟩,⟨Z1490,Z7768,Z1490,Z1490⟩,Z2656,(R Z4434 u96 96)⟩,⟨⟨Z780,Z6823,Z780,Z780⟩,(R u36 Z1824 36),(R u127 (R u121 Z3056 121) 127),(R (R Z4834 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5327 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z7038,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3550⟩,⟨⟨Z452,(R (R Z5515 u96 96) u114 114),Z452,Z452⟩,⟨Z1352,(R Z7507 u104 104),Z1352,Z1352⟩,(R u127 Z2433 127),Z3803⟩,⟨⟨(R Z596 u108 108),Z5781,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u64 Z1613 64),(R Z7848 u104 104),(R u64 Z1613 64),(R u64 Z1613 64)⟩,(R u120 (R u84 Z2699 84) 120),(R Z4567 u114 114)⟩,⟨⟨(R u65 Z843 65),(R (R Z6874 u104 104) u108 108),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u36 Z1842 36),(R u127 Z3254 127),Z4937⟩⟩,⟨⟨⟨Z269,Z5374,Z269,Z269⟩,⟨(R u71 Z1165 71),Z7204,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2240 u108 108),Z3595⟩,⟨⟨Z485,(R (R Z5603 u96 96) u102 102),Z485,Z485⟩,⟨Z1393,(R Z7607 u104 104),Z1393,Z1393⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3859⟩,⟨⟨(R Z650 u69 69),(R Z5864 u117 117),(R Z650 u69 69),(R Z650 u69 69)⟩,(R u65 Z1701 65),(R u127 Z2869 127),Z4666⟩,⟨⟨Z917,(R Z6897 u108 108),Z917,Z917⟩,(R (R Z1949 u46 46) u54 54),Z3326,(R Z4989 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5239 u86 86) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1007 84),Z6938,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u36 Z2043 36),Z3443⟩,⟨⟨(R u7 Z340 7),(R Z5434 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1268 121),Z7335,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2261,Z3713⟩,⟨⟨Z548,(R Z5630 u96 96),Z548,Z548⟩,⟨Z1436,(R Z7708 u108 108),Z1436,Z1436⟩,Z2619,(R Z4271 u102 102)⟩,⟨⟨(R u7 Z714 7),Z6785,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1805,Z3018,Z4797⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5301 u86 86) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,Z6986,Z1046,Z1046⟩,Z2131,Z3505⟩,⟨⟨(R u65 Z415 65),Z5476,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1317,Z7461,Z1317,Z1317⟩,(R (R Z2345 u110 110) u125 125),Z3762⟩,⟨⟨Z569,(R Z5736 u102 102),Z569,Z569⟩,⟨(R (R Z1498 u94 94) u125 125),Z7801,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2660,(R Z4443 u96 96)⟩,⟨⟨Z795,(R Z6835 u108 108),Z795,Z795⟩,(R u36 Z1828 36),(R u121 Z3060 121),Z4861⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5343 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1132 7),Z7076,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2210,Z3568⟩,⟨⟨Z469,Z5549,Z469,Z469⟩,⟨Z1363,(R Z7518 u108 108),Z1363,Z1363⟩,(R u127 Z2444 127),Z3809⟩,⟨⟨Z605,(R Z5805 u114 114),Z605,Z605⟩,Z1623,(R (R Z2741 u54 54) u61 61),Z4603⟩,⟨⟨(R u65 Z851 65),Z6885,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1885,(R (R u127 (R Z3258 u125 125) 127) u128 128),Z4950⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u86 86) u102 102),Z5385,(R (R (R Z297 u69 69) u86 86) u102 102),(R (R (R Z297 u69 69) u86 86) u102 102)⟩,⟨(R u71 Z1172 71),Z7227,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2245,Z3620⟩,⟨⟨Z491,(R Z5609 u96 96),Z491,Z491⟩,⟨Z1398,Z7621,Z1398,Z1398⟩,Z2507,Z3864⟩,⟨⟨Z654,Z6719,Z654,Z654⟩,Z1712,(R u120 (R u118 Z2917 118) 120),(R Z4714 u117 117)⟩,⟨⟨(R Z942 u20 20),Z6902,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u7 Z1984 7),Z3351,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5243 u86 86) u96 96) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1012 84),Z6947,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u57 Z2089 57),Z3454⟩,⟨⟨(R u7 Z344 7),(R Z5438 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),Z7354,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2313,Z3719⟩,⟨⟨Z552,(R Z5636 u96 96),Z552,Z552⟩,⟨Z1461,(R Z7749 u104 104),Z1461,Z1461⟩,Z2634,(R Z4291 u114 114)⟩,⟨⟨(R u7 Z723 7),Z6794,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1815 u100 100),(R u57 Z3032 57),Z4824⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5316 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1072 u69 69) u86 86) u117 117),Z7010,(R (R (R Z1072 u69 69) u86 86) u117 117),(R (R (R Z1072 u69 69) u86 86) u117 117)⟩,(R Z2160 u58 58),Z3527⟩,⟨⟨(R u65 Z424 65),Z5489,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z7469 u104 104),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2402,Z3778⟩,⟨⟨Z577,(R (R Z5748 u102 102) u117 117),Z577,Z577⟩,⟨Z1564,Z7821,Z1564,Z1564⟩,Z2664,(R Z4461 u96 96)⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z6844 u108 108),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,(R u36 Z1832 36),(R u64 Z3089 64),Z4874⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5347 u96 96),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1141 7),Z7131,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2226,Z3574⟩,⟨⟨Z476,(R Z5575 u114 114),Z476,Z476⟩,⟨Z1378,Z7528,Z1378,Z1378⟩,(R u64 Z2460 64),Z3833⟩,⟨⟨Z625,(R Z5826 u114 114),Z625,Z625⟩,(R u1 Z1666 1),Z2838,Z4631⟩,⟨⟨Z859,Z6889,Z859,Z859⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),(R u127 (R Z3263 u125 125) 127),Z4977⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5401,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1203 u20 20),(R Z7253 u108 108),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2249,Z3658⟩,⟨⟨Z518,(R (R Z5613 u96 96) u117 117),Z518,Z518⟩,⟨Z1406,Z7637,Z1406,Z1406⟩,(R u57 Z2518 57),Z3881⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6731,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u36 Z1726 36),(R u57 Z2941 57),Z4741⟩,⟨⟨(R u84 Z948 84),Z6911,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u7 Z1992 7),Z3375,(R Z5052 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21376 ok21376)
