import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s31553 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3228003) (lf 90117) (lf 90117)) (node (lf 12148121765) (lf 7822230229749414133804) (lf 12148121765) (lf 12148121765)) (node (lf 121509793800333) (lf 9150666044325327929434) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712016101) (lf 7674737328758622568468) (lf 16712016101) (lf 16712016101))) (node (node (lf 94568470126724) (lf 1026919677798285323) (lf 94568470126724) (lf 94568470126724)) (node (lf 7449468971) (lf 8486322028001467220020) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 1103509462390210586) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 8781505950983259668512) (lf 1859795) (lf 1859795))) (node (node (lf 7822122132367603810436) (lf 7527082313574408159256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 171531867439128) (lf 8486457137089800208438) (lf 171531867439128) (lf 171531867439128)) (node (lf 999920078253801626) (lf 5903624711100845686792) (lf 999920078253801626) (lf 999920078253801626)) (lf 2105593)) (node (node (lf 18143888236557) (lf 8486529178191163850776) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289221) (lf 8855446073854818779212) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859779) (lf 6124985642184786214924) (lf 1859779) (lf 1859779)) (lf 3211569))) (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 8855256905078282829868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712209) (lf 9150666049822886068324) (lf 1712209) (lf 1712209)) (node (lf 925741) (lf 7674566193072293806102) (lf 925741) (lf 925741))) (node (node (lf 2214731785) (lf 1035944469373550603) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 7896161325630509187124) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 1103500666968145956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 8560081973902582349860) (lf 7986798679) (lf 7986798679))) (node (node (lf 100065759912082) (lf 8412535036313332006936) (lf 100065759912082) (lf 100065759912082)) (node (lf 69823216705583) (lf 9371927874227233570870) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 7305604282303086018568) (lf 69825498701915) (lf 69825498701915)) (lf 3260681)) (node (node (lf 990878240020267148) (lf 8412490002516081475612) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14564253893) (lf 9150548947436481200212) (lf 14564253893) (lf 14564253893)) (node (lf 1099005867796758692) (lf 7305586270103599759372) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3506491))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 127555161342116) (lf 8265096202707324796972) (lf 127555161342116) (lf 127555161342116)) (node (lf 1728595) (lf 1103486371437723656) (lf 1728595) (lf 1728595)) (node (lf 17114734831) (lf 8560199059796312801302) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403111059) (lf 1117018059967332359) (lf 10403111059) (lf 10403111059)) (node (lf 3557187621) (lf 8412697181293080428596) (lf 3557187621) (lf 3557187621)) (node (lf 14564384981) (lf 1103492971191943216) (lf 14564384981) (lf 14564384981)) (node (lf 8121032793) (lf 8560262132181328658494) (lf 8121032793) (lf 8121032793))) (node (node (lf 5972893717) (lf 8265060162915189489688) (lf 5972893717) (lf 5972893717)) (node (lf 17181311136) (lf 8043699252721969889338) (lf 17181311136) (lf 17181311136)) (node (lf 17114587355) (lf 7453232278088559411208) (lf 17114587355) (lf 17114587355)) (lf 3277079)) (node (node (lf 10625473221738958618640) (lf 8855256896282189807644) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15638077577) (lf 9372026969911710318676) (lf 15638077577) (lf 15638077577)) (node (lf 127008828350631) (lf 8781370831999322030092) (lf 127008828350631) (lf 127008828350631)) (lf 3162443))) (node (node (node (lf 1188963496839159814) (lf 1080947480969019399) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 26941055082509) (lf 8855446056262632734764) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 1103478675661520916) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153054011731804368) (lf 7674737332057157451802) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 99516071190675) (lf 8855139800492854706200) (lf 99516071190675) (lf 99516071190675)) (node (lf 100617327796375) (lf 9150666023434607001652) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272217) (lf 1103500669920936016) (lf 15101272217) (lf 15101272217)) (lf 1720444884563509310)) (node (node (lf 972865490711117960) (lf 8412679151501408124952) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 55531042086981) (lf 8265096220299510841420) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005126304) (lf 7969885227341442498568) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211553)) (node (node (lf 12013838499) (lf 9150548916650155622428) (lf 12013838499) (lf 12013838499)) (node (lf 13758980291) (lf 9150621006130030886998) (lf 13758980291) (lf 13758980291)) (node (lf 1621361843598311524) (lf 8560289126291302236172) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3424599)))) (node (node (node (node (lf 155659) (lf 3424615) (lf 155659) (lf 155659)) (node (lf 15369412773) (lf 8412526040109193527340) (lf 15369412773) (lf 15369412773)) (node (lf 990904631520952460) (lf 8855464099248444571744) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974505) (lf 8191327227616722354196) (lf 1974505) (lf 1974505))) (node (node (lf 918828892453707908) (lf 1080962874132037643) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1450033) (lf 7896044232040197341236) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 1103489671583268896) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2040053) (lf 7674737335355692335136) (lf 2040053) (lf 2040053))) (node (node (lf 7822230220957885309060) (lf 8264952076524132401176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1414164371814629418) (lf 8043744286519220420662) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853205) (lf 5682272789415183171592) (lf 14832853205) (lf 14832853205)) (lf 3162371)) (node (node (lf 1279038238836817932) (lf 8855473066865280729112) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1468220762288046086) (lf 8855464088253328293964) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 57731139264581) (lf 7231790286609372577804) (lf 57731139264581) (lf 57731139264581)) (lf 3375413))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 126456052375714) (lf 8412553061706957799468) (lf 126456052375714) (lf 126456052375714)) (node (lf 1513262256791060496) (lf 9372026979807314968678) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1957999) (lf 8781370837496880168982) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 1117010363385823243) (lf 5436088337) (lf 5436088337)) (node (lf 3691405347) (lf 8486457135990288580660) (lf 3691405347) (lf 3691405347)) (node (lf 53332287348821) (lf 1103478676869480486) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 7674755353052736733222) (lf 16712130791) (lf 16712130791))) (node (node (lf 117659959222418) (lf 9371765728147973521432) (lf 117659959222418) (lf 117659959222418)) (node (lf 12819325111) (lf 9371954895824997842998) (lf 12819325111) (lf 12819325111)) (node (lf 69825364451415) (lf 6125039683181291503624) (lf 69825364451415) (lf 69825364451415)) (lf 3244301)) (node (node (lf 4228128799) (lf 7896017197248293535772) (lf 4228128799) (lf 4228128799)) (node (lf 15638077639) (lf 9150566961834990714964) (lf 15638077639) (lf 15638077639)) (node (lf 61029942616135) (lf 8559964867118130970636) (lf 61029942616135) (lf 61029942616135)) (lf 3277119))) (node (node (node (lf 13221666949) (lf 810731499300257799) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 8043744281021662281772) (lf 1400875) (lf 1400875)) (node (lf 5839151123) (lf 1103496267042521096) (lf 5839151123) (lf 5839151123)) (node (lf 17114718439) (lf 8191327228716233981974) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161240211) (lf 1117019159478976523) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 8412724202890844700724) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930391) (lf 1103509463866605616) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410315284712) (lf 7969903275824812474438) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 84628054144109948558278664) (lf 9150503878454858579992) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 5033746499) (lf 7896161328929044070458) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018385) (lf 7305676339897124077576) (lf 53332690018385) (lf 53332690018385)) (lf 3162395)) (node (node (lf 10805813401) (lf 8855355975473992138780) (lf 10805813401) (lf 10805813401)) (node (lf 1044949476048404616) (lf 9150566962934502342742) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9076870068535266394310) (lf 7969759128750899150860) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178833))) (node (node (node (lf 221195) (lf 774704900767711243) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 9150611975841031946284) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522401300) (lf 1103503964429336596) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1153054011328954544) (lf 7305649331493499338784) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 117110136283283) (lf 6715389545532692463640) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968320663) (lf 9150422830154240180278) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 1103503968992739416) (lf 1794139) (lf 1794139)) (lf 140204310257855)) (node (node (lf 85232590831888008332066826) (lf 9371909843336049639448) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13758931139) (lf 9150539935839179931724) (lf 13758931139) (lf 13758931139)) (node (lf 6913040483) (lf 7969903241739952013320) (lf 6913040483) (lf 6913040483)) (lf 3326241)) (node (node (lf 15235080355) (lf 8855446047466539712540) (lf 15235080355) (lf 15235080355)) (node (lf 1794251) (lf 9372062999808240975958) (lf 1794251) (lf 1794251)) (node (lf 15638257893) (lf 8559964871516177481748) (lf 15638257893) (lf 15638257893)) (lf 3391835)))) (node (node (node (node (lf 548883) (lf 3342697) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 9371756731943835041836) (lf 125905692565637) (lf 125905692565637)) (node (lf 1827025) (lf 9150621011627589025888) (lf 1827025) (lf 1827025)) (node (lf 15235375275) (lf 5903651740395191353366) (lf 15235375275) (lf 15235375275))) (node (node (lf 253963) (lf 1035927976698888203) (lf 253963) (lf 253963)) (node (lf 11216124826914795126800) (lf 7896125296833490157620) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311441649815) (lf 1103512761327796256) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 8781559994178788212768) (lf 2023543) (lf 2023543))) (node (node (lf 84023517438318590189256710) (lf 9150395792063801491480) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11584834533905444192282) (lf 8855401025763917086774) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101305037) (lf 7305586267904576503816) (lf 15101305037) (lf 15101305037)) (lf 3252619)) (node (node (lf 86322065875085) (lf 9372026936926361485336) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 9150621000632472748108) (lf 1630403) (lf 1630403)) (node (lf 57731139018789) (lf 7969660049559096819724) (lf 57731139018789) (lf 57731139018789)) (lf 3522869))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 11879637129) (lf 8043699245025388494892) (lf 11879637129) (lf 11879637129)) (node (lf 15101206733) (lf 1103463281693196296) (lf 15101206733) (lf 15101206733)) (node (lf 1648379043718676526) (lf 7453340372176197894166) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 1812111379) (lf 1117012562409111563) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 8043744285419708792884) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348761) (lf 1103503965637296166) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114783959) (lf 8560289140584953397286) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143619768329) (lf 8412553050711841521688) (lf 18143619768329) (lf 18143619768329)) (node (lf 139650796044470) (lf 9371972910223507357750) (lf 139650796044470) (lf 139650796044470)) (node (lf 12913288357382577635358) (lf 7674566185375712411656) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3244303)) (node (node (lf 6375596059) (lf 8855247889082935050268) (lf 6375596059) (lf 6375596059)) (node (lf 15637995657) (lf 9150593983432754987092) (lf 15637995657) (lf 15637995657)) (node (lf 56631493189671) (lf 6125039685380314759180) (lf 56631493189671) (lf 56631493189671)) (lf 3178821))) (node (node (node (lf 188423) (lf 837753097467133963) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 8855401020266358947884) (lf 11611234467) (lf 11611234467)) (node (lf 14295916691) (lf 1103512759717183496) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913489) (lf 7010483408616565243930) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801122323) (lf 6346382606463792283672) (lf 46732801122323) (lf 46732801122323)) (node (lf 1499191) (lf 9371954894725486215220) (lf 1499191) (lf 1499191)) (node (lf 136903762043033) (lf 1103509465208782916) (lf 136903762043033) (lf 136903762043033)) (node (lf 2105589) (lf 8781623070961850581072) (lf 2105589) (lf 2105589))) (node (node (lf 119307280507017) (lf 8265096191712208519192) (lf 119307280507017) (lf 119307280507017)) (node (lf 15235326147) (lf 8855464078357723643962) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315920) (lf 7305766411889671651336) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326235)) (node (node (lf 123156108116120) (lf 8486457122796149047324) (lf 123156108116120) (lf 123156108116120)) (node (lf 1663051) (lf 8855446079352376918102) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 8560081960708442816524) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342673))) (node (node (node (lf 42334217805837) (lf 810742494416699403) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119165653132) (lf 9150666019036560490540) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510330671253) (lf 1103473178237517846) (lf 121510330671253) (lf 121510330671253)) (node (lf 1666396739890462770) (lf 7453232291282698944544) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516071190661) (lf 7895981166252251250712) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107986125593821334) (lf 8412634131997808754742) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1558297154224209946) (lf 1103512765488545886) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 1153061708313116862)) (node (node (lf 120409073868947) (lf 8855419023669752184856) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840311491) (lf 8855401037858544992332) (lf 125907840311491) (lf 125907840311491)) (node (lf 13060754226330580041762) (lf 8781587002582412951560) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3260711)) (node (node (lf 1351717) (lf 9371972895929856196636) (lf 1351717) (lf 1351717)) (node (lf 5436448843) (lf 9150593986731289870426) (lf 5436448843) (lf 5436448843)) (node (lf 16175145191) (lf 7969741118750436147220) (lf 16175145191) (lf 16175145191)) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 7896026213243641315372) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1958091) (lf 9372063005305799114848) (lf 1958091) (lf 1958091)) (node (lf 15168258218) (lf 8781343815899115896854) (lf 15168258218) (lf 15168258218))) (node (node (lf 1140957193) (lf 1116994970222805003) (lf 1140957193) (lf 1140957193)) (node (lf 16174686381) (lf 8486421107193269551156) (lf 16174686381) (lf 16174686381)) (node (lf 135804653068439) (lf 1103486373316771876) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147447) (lf 8560289137286418513952) (lf 8121147447) (lf 8121147447))) (node (node (lf 100615582834835) (lf 7822239225953552613400) (lf 100615582834835) (lf 100615582834835)) (node (lf 104466155454618) (lf 8412697182392592056374) (lf 104466155454618) (lf 104466155454618)) (node (lf 14832738461) (lf 8191029983444245594120) (lf 14832738461) (lf 14832738461)) (lf 3514795)) (node (node (lf 121506572181645) (lf 6862963500321660567580) (lf 121506572181645) (lf 121506572181645)) (node (lf 1892551) (lf 8265105231896812109908) (lf 1892551) (lf 1892551)) (node (lf 1099005867797004484) (lf 5903633720499123699724) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3309881))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 15637815461) (lf 8855355984270085161004) (lf 15637815461) (lf 15637815461)) (node (lf 15101206733) (lf 1103472077786349576) (lf 15101206733) (lf 15101206733)) (node (lf 17114734831) (lf 7674728322658879438870) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 1144037459110920203) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 8855401024664405458996) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865689) (lf 1103509463463952426) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577650871) (lf 7969930285327948841008) (lf 16577650871) (lf 16577650871))) (node (node (lf 5972893719) (lf 9371783742546483036184) (lf 5972893719) (lf 5972893719)) (node (lf 17248428193) (lf 9150666024534118629430) (lf 17248428193) (lf 17248428193)) (node (lf 15101321431) (lf 8781370829800298774536) (lf 15101321431) (lf 15101321431)) (lf 3195157)) (node (node (lf 1318945) (lf 7822239228152575868956) (lf 1318945) (lf 1318945)) (node (lf 14564237449) (lf 9371972926716181774420) (lf 14564237449) (lf 14564237449)) (node (lf 108203214782563847118798886) (lf 7453205258689818394636) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227975))) (node (node (node (lf 9739988966106397196292) (lf 981868287690473483) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 8412697176895033917484) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 1103478675124649996) (lf 14698569923) (lf 14698569923)) (node (lf 7584161841) (lf 8560009910810986151962) (lf 7584161841) (lf 7584161841))) (node (node (lf 46732801187861) (lf 7895909108658213191704) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 9371972909123995729972) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885013) (lf 1103509465343000646) (lf 16711885013) (lf 16711885013)) (lf 2089087)) (node (node (lf 7969714099905612644488) (lf 9150539907251877609496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15235375299) (lf 9150620990736868098106) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179297) (lf 7674728314962298044424) (lf 123710025179297) (lf 123710025179297)) (lf 3473693)) (node (node (lf 2886000675) (lf 8265105201110486532124) (lf 2886000675) (lf 2886000675)) (node (lf 13758980291) (lf 8855464093750886432854) (lf 13758980291) (lf 13758980291)) (node (lf 66527500755045) (lf 7969885229540465754124) (lf 66527500755045) (lf 66527500755045)) (lf 3473749))) (node (node (node (lf 95118293049477) (lf 819754091852234759) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 7822239241346715402292) (lf 4228259887) (lf 4228259887)) (node (lf 9003002017000365523092) (lf 1103503964563554326) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007219) (lf 7305766425083811184672) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670533) (lf 8855211858086892765208) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120623129) (lf 7896161326730020814902) (lf 8120623129) (lf 8120623129)) (node (lf 122610245001371) (lf 7231754255613330292744) (lf 122610245001371) (lf 122610245001371)) (lf 17249067233)) (node (node (lf 981886983818403986) (lf 8486511163792654336024) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15369674949) (lf 8855419052257054507084) (lf 15369674949) (lf 15369674949)) (node (lf 15369789603) (lf 5534689831825006821388) (lf 15369789603) (lf 15369789603)) (lf 3195179)) (node (node (lf 12148056227) (lf 9372026939125384740892) (lf 12148056227) (lf 12148056227)) (node (lf 44535388872717) (lf 9371972930014716657754) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803301) (lf 7305793440084505690132) (lf 136905372803301) (lf 136905372803301)) (lf 3440993))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 7896017206044386557996) (lf 11611185285) (lf 11611185285)) (node (lf 990906280989769924) (lf 9372026973210245202010) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1908965) (lf 7969885233938512265236) (lf 1908965) (lf 1908965))) (node (node (lf 112160656171140) (lf 1035926877187244039) (lf 112160656171140) (lf 112160656171140)) (node (lf 4228243495) (lf 8855256909476329340980) (lf 4228243495) (lf 4228243495)) (node (lf 47834326425623) (lf 1103472079396962336) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859763) (lf 7453367399271520305184) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957885309074) (lf 7822230218754297856024) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 171531867422744) (lf 8855392018564662329398) (lf 171531867422744) (lf 171531867422744)) (node (lf 990912328639266970) (lf 6124985639985762959368) (lf 990912328639266970) (lf 990912328639266970)) (lf 17248952545)) (node (node (lf 10477894764999764770828) (lf 8855464059666025971736) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8412670172895966150788) (lf 9150593979034708475980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859747) (lf 6272559594774731063308) (lf 1859747) (lf 1859747)) (lf 3244337))) (node (node (node (lf 106663500726404) (lf 3391859) (lf 106663500726404) (lf 106663500726404)) (node (lf 12282290339) (lf 9150404810258172526636) (lf 12282290339) (lf 12282290339)) (node (lf 62128917192781) (lf 9372026978707803340900) (lf 62128917192781) (lf 62128917192781)) (node (lf 827469) (lf 7969714098252183502870) (lf 827469) (lf 827469))) (node (node (lf 3288473609) (lf 1117009263874179083) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 8043735278220454035508) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061472918) (lf 1103503965503078436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 8560289139485441769508) (lf 7986798647) (lf 7986798647))) (node (node (lf 117657945956498) (lf 8486322012608304431128) (lf 117657945956498) (lf 117657945956498)) (node (lf 69823216705567) (lf 8412724203990356328502) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701911) (lf 7674539163777948139528) (lf 69825498701911) (lf 69825498701911)) (lf 3293449)) (node (node (lf 990879889489035404) (lf 8855211860285916020764) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15637995717) (lf 8412697198885266473044) (lf 15637995717) (lf 15637995717)) (node (lf 1892455) (lf 7453160222693544607756) (lf 1892455) (lf 1892455)) (lf 3522875))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 127554490237064) (lf 8412670155297269645356) (lf 127554490237064) (lf 127554490237064)) (node (lf 5839167571) (lf 1103489669972656136) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 8781559988681230073878) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 1117018059967332363) (lf 12013723795) (lf 12013723795)) (node (lf 3557187605) (lf 8855419039062914973748) (lf 3557187605) (lf 3557187605)) (node (lf 136903762043093) (lf 1103496269726875696) (lf 136903762043093) (lf 136903762043093)) (node (lf 1693419988264484952) (lf 7969903274725300846660) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2214797321) (lf 8412634115505134338072) (lf 2214797321) (lf 2214797321)) (node (lf 1597507) (lf 8265060181606887161914) (lf 1597507) (lf 1597507)) (node (lf 17114587351) (lf 7674593206973476683784) (lf 17114587351) (lf 17114587351)) (lf 3293463)) (node (node (lf 10625756950164884652056) (lf 9150404801462079504412) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 15638143113) (lf 8412697199984778100822) (lf 15638143113) (lf 15638143113)) (node (lf 135805726941351) (lf 7969732107153134878732) (lf 135805726941351) (lf 135805726941351)) (lf 3195211))) (node (node (node (lf 1122437) (lf 1080947480969019403) (lf 1122437) (lf 1122437)) (node (lf 3288703013) (lf 9150593961442522431532) (lf 3288703013) (lf 3288703013)) (node (lf 1531272257522516036) (lf 1103492969312894996) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1153054011731804336) (lf 7969885237237047148570) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 117108257235091) (lf 9150287705672744402968) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642742935) (lf 9372026952319524274228) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930329) (lf 1103503968455868496) (lf 136904298930329) (lf 136904298930329)) (lf 14093884494345342271550)) (node (node (lf 1269787) (lf 8486466127796380549144) (lf 1269787) (lf 1269787)) (node (lf 55531042021381) (lf 8412670172889455689804) (lf 55531042021381) (lf 55531042021381)) (node (lf 9445746397715736690848) (lf 8560181037701221892104) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3244321)) (node (node (lf 15235063971) (lf 8412697168098940895260) (lf 15235063971) (lf 15235063971)) (node (lf 14698520779) (lf 9371981935014948159574) (lf 14698520779) (lf 14698520779)) (node (lf 1621361844068098150) (lf 5903633724897170210836) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3490135)))) (node (node (node (node (lf 286731) (lf 3178857) (lf 286731) (lf 286731)) (node (lf 15369281669) (lf 8486313016404165951532) (lf 15369281669) (lf 15369281669)) (node (lf 990906280989720716) (lf 9150612004428334268512) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2040041) (lf 8560262109091584475156) (lf 2040041) (lf 2040041))) (node (node (lf 139275) (lf 1116991671687872523) (lf 139275) (lf 139275)) (node (lf 62125695688749) (lf 8264979113515059462196) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151126) (lf 1103490771094913056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007269) (lf 8781541979780278698016) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 8412526029114077249560) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629402) (lf 8265105215404137693238) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853197) (lf 5903633718300100444168) (lf 14832853197) (lf 14832853197)) (lf 3187075)) (node (node (lf 1279039888305586188) (lf 9150620972045170425880) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1468229558381068294) (lf 9150611993433217990732) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 57731139264549) (lf 7305577262904345001996) (lf 57731139264549) (lf 57731139264549)) (lf 3391797))) (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (node (lf 11879637157) (lf 8855274919476792344620) (lf 11879637157) (lf 11879637157)) (node (lf 1513271052884082704) (lf 9372063008604333998182) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 69826572574823) (lf 7453223278585886048278) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436219409) (lf 1144031961552699403) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 8855392017465150701620) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882133) (lf 1103486373450989606) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130775) (lf 7969903258232626429990) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253401) (lf 7822257240352062128152) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 8486529194683838267446) (lf 17114325179) (lf 17114325179)) (node (lf 12913153249393756520478) (lf 7010483398720960593928) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3326221)) (node (node (lf 6375612447) (lf 8043591149838238384156) (lf 6375612447) (lf 6375612447)) (node (lf 14027382921) (lf 8412724220483030745172) (lf 14027382921) (lf 14027382921)) (node (lf 61029942616103) (lf 8781325796003048243212) (lf 61029942616103) (lf 61029942616103)) (lf 3309887))) (node (node (node (lf 13221798021) (lf 810731499300257803) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 8265105209906579554348) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14430150867) (lf 1103500665089097736) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 8560262110191096102934) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 1144040757645852683) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152566751396) (lf 8486511179185817124916) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709622509721) (lf 1103512762401538096) (lf 123709622509721) (lf 123709622509721)) (node (lf 1153058410315284696) (lf 8781587038866296668234) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 88520954929301) (lf 9371864807339775852568) (lf 88520954929301) (lf 88520954929301)) (node (lf 13356277955) (lf 8412679170193105797178) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 7674611221371986198536) (lf 53332690018337) (lf 53332690018337)) (lf 3195163)) (node (node (lf 123705863938201) (lf 7896161312436369653788) (lf 123705863938201) (lf 123705863938201)) (node (lf 1044953874094915720) (lf 9371927891819419615318) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9076870068535266394278) (lf 8560054939110678544396) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211601))) (node (node (node (lf 352267) (lf 810733698323546123) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 9371972904725949218860) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330785989) (lf 1103509461987557396) (lf 121510330785989) (lf 121510330785989)) (node (lf 974947) (lf 7674584212968361459744) (lf 974947) (lf 974947))) (node (node (lf 86321931657349) (lf 6862963498122637312024) (lf 86321931657349) (lf 86321931657349)) (node (lf 855784546461073558) (lf 7822338321638029361206) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232909840411) (lf 1103509466550960216) (lf 52232909840411) (lf 52232909840411)) (lf 1153061708850118878)) (node (node (lf 85232590957989897410068490) (lf 8265123213309972791320) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295802051) (lf 9371900864724097204300) (lf 14295802051) (lf 14295802051)) (node (lf 6778806307) (lf 8560199052099731406856) (lf 6778806307) (lf 6778806307)) (lf 3195173)) (node (node (lf 12013887651) (lf 8486529180390187106332) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 8412724223781565628506) (lf 14698504387) (lf 14698504387)) (node (lf 15638257893) (lf 6125057704176870785044) (lf 15638257893) (lf 15638257893)) (lf 3440987)))) (node (node (node (node (lf 548899) (lf 3162479) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 6863008545114027376684) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1958097) (lf 9371981940512506298464) (lf 1958097) (lf 1958097)) (node (lf 15973761226) (lf 7010456384819777716246) (lf 15973761226) (lf 15973761226))) (node (node (lf 385035) (lf 1080963973643681803) (lf 385035) (lf 385035)) (node (lf 1369155862660497424) (lf 8043699249423435006004) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 122609976631447) (lf 1103473179177041956) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523817079) (lf 8560226086891635212320) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517546404981246148614) (lf 9371756720948718764056) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911276699) (lf 9150548930943806783542) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101304989) (lf 7453160220494521352200) (lf 15101304989) (lf 15101304989)) (lf 3260675)) (node (node (lf 88521223348365) (lf 9372062965723380514840) (lf 88521223348365) (lf 88521223348365)) (node (lf 14430036163) (lf 9371981929517390020684) (lf 14430036163) (lf 14430036163)) (node (lf 6778560549) (lf 8191020978444014092300) (lf 6778560549) (lf 6778560549)) (lf 3178809))) (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (node (lf 15637815463) (lf 8265060173910305767468) (lf 15637815463) (lf 15637815463)) (node (lf 16174948557) (lf 1103464381204840456) (lf 16174948557) (lf 16174948557)) (node (lf 13503584177088541540398) (lf 7674701301061115166742) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1812127763) (lf 1144034160575987719) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 8265105214304626065460) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882073) (lf 1103509463195516966) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114783927) (lf 7969786166841337839658) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214797335) (lf 8486340027006813945880) (lf 2214797335) (lf 2214797335)) (node (lf 12819243169) (lf 8855473083357955145782) (lf 12819243169) (lf 12819243169)) (node (lf 123710025195735) (lf 7969714090555602108424) (lf 123710025195735) (lf 123710025195735)) (lf 3260687)) (node (node (lf 4228112407) (lf 9150395794262824747036) (lf 4228112407) (lf 4228112407)) (node (lf 14564335813) (lf 8486529211176512684116) (lf 14564335813) (lf 14564335813)) (node (lf 65428391780423) (lf 6272613637970259607564) (lf 65428391780423) (lf 65428391780423)) (lf 3195205))) (node (node (node (lf 319495) (lf 918817891967762443) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 9150548925446248644652) (lf 12550774955) (lf 12550774955)) (node (lf 14698602707) (lf 1103463281961631756) (lf 14698602707) (lf 14698602707)) (node (lf 62129856913457) (lf 7305631313796454940698) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29139004497941) (lf 6641530511643681980440) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309031) (lf 8486529193584326639668) (lf 4228309031) (lf 4228309031)) (node (lf 15101272277) (lf 1103496271203270726) (lf 15101272277) (lf 15101272277)) (node (lf 2105565) (lf 8560289168072744091736) (lf 2105565) (lf 2105565))) (node (node (lf 119307817394325) (lf 8412670144302153367576) (lf 119307817394325) (lf 119307817394325)) (node (lf 14161600707) (lf 9150611983537613340730) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315872) (lf 7674701293364533772296) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3375389)) (node (node (lf 1335331) (lf 8855392004271011168284) (lf 1335331) (lf 1335331)) (node (lf 12175256454401242972170) (lf 9150593984532266614870) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 9076870067985174806694) (lf 7969849200743446724620) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375445))) (node (node (node (lf 80999653353768227677749252) (lf 819749693805658123) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768634421388) (lf 9372026947921477763116) (lf 96768634421388) (lf 96768634421388)) (node (lf 9003002018649834406084) (lf 1103478675795738646) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023669) (lf 7674593220167616217120) (lf 2023669) (lf 2023669))) (node (node (lf 117108257235077) (lf 8043555118842196099096) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220062870) (lf 8486421108292781178934) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1558295504352788506) (lf 1103512766159634536) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 1148553160883421374)) (node (node (lf 102265051635858) (lf 9150566928849641881624) (lf 102265051635858) (lf 102265051635858)) (node (lf 14295867589) (lf 9150548943038434689100) (lf 14295867589) (lf 14295867589)) (node (lf 15504023779) (lf 8560262102494514708488) (lf 15504023779) (lf 15504023779)) (lf 3309863)) (node (node (lf 55528894341157) (lf 8855473069064303984668) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 8486529214475047567450) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712016103) (lf 8191102047635353419796) (lf 16712016103) (lf 16712016103)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 8043600165833586163756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1827015) (lf 8855473108646722584676) (lf 1827015) (lf 1827015)) (node (lf 130857051963562) (lf 7010483406417541988374) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 2214731789) (lf 1035940071326973963) (lf 2214731789) (lf 2214731789)) (node (lf 16174686381) (lf 8855355988668131672116) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571270) (lf 1103489671851704356) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 7969759141945038684196) (lf 8523800679) (lf 8523800679))) (node (node (lf 118207768879251) (lf 7896026202248525037592) (lf 118207768879251) (lf 118207768879251)) (node (lf 102816283967642) (lf 8486484158687564480566) (lf 102816283967642) (lf 102816283967642)) (node (lf 8265136760400524181660) (lf 8559964864919107715080) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3178761)) (node (node (lf 720662262378037388) (lf 7527046286976412385308) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15503909063) (lf 8412679184486756958292) (lf 15503909063) (lf 15503909063)) (node (lf 1099005867797004452) (lf 6124994649384040972300) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3359035))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 15637717129) (lf 9150503889449974857772) (lf 15637717129) (lf 15637717129)) (node (lf 16174948557) (lf 1103473177297993736) (lf 16174948557) (lf 16174948557)) (node (lf 1974511) (lf 7453376400973216923670) (lf 1974511) (lf 1974511))) (node (node (lf 10403094675) (lf 1035953265466703883) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 9150548929844295155764) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769369) (lf 1103486374122078256) (lf 66526963769369) (lf 66526963769369)) (node (lf 9372063017957162926262) (lf 8191327243009885143088) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 18143619751945) (lf 7822338305145354944536) (lf 18143619751945) (lf 18143619751945)) (node (lf 12752126112) (lf 9372026953419035902006) (lf 12752126112) (lf 12752126112)) (node (lf 140202833862871) (lf 7674584199774221926408) (lf 140202833862871) (lf 140202833862871)) (lf 3162391)) (node (node (lf 53328528793629) (lf 7896026204447548293148) (lf 53328528793629) (lf 53328528793629)) (node (lf 15637979273) (lf 8855473099850629562452) (lf 15637979273) (lf 15637979273)) (node (lf 131407277777063) (lf 7674566187574735667212) (lf 131407277777063) (lf 131407277777063)) (lf 3260743))) (node (node (node (lf 9739988966106397196292) (lf 1008889885857349643) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 8855419034664868462636) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 1103492968776024076) (lf 14698569875) (lf 14698569875)) (node (lf 7583965233) (lf 8781370839695903424538) (lf 7583965233) (lf 7583965233))) (node (node (lf 46732801122309) (lf 8043483061248158040088) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307581975) (lf 8855473082258443518004) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368537) (lf 1103496271471706186) (lf 14564368537) (lf 14564368537)) (lf 69826438225983)) (node (node (lf 972865490711134356) (lf 9371900836136794882072) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8338874188302428700867) (lf 9150666026733141884986) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397716005191888) (lf 8781532959386884407304) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3490077)) (node (node (lf 3422871587) (lf 8412679153700431380508) (lf 3422871587) (lf 3422871587)) (node (lf 14698520779) (lf 9150611998930776129622) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642343) (lf 7969903243938975268876) (lf 66528037642343) (lf 66528037642343)) (lf 3490133))) (node (node (node (lf 112710479093893) (lf 819754091852234763) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449485359) (lf 7896026217641687826484) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834291348) (lf 1103509462121775126) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023651) (lf 7453340377673756033056) (lf 2023651) (lf 2023651))) (node (node (lf 117110136348821) (lf 9150359763266782461976) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120606745) (lf 8043735279319965663286) (lf 8120606745) (lf 8120606745)) (node (lf 120410684874907) (lf 7453115184498247565320) (lf 120410684874907) (lf 120410684874907)) (lf 2105599)) (node (node (lf 119859250946194) (lf 8855446045267516456984) (lf 119859250946194) (lf 119859250946194)) (node (lf 14295801989) (lf 9150566957436944203852) (lf 14295801989) (lf 14295801989)) (node (lf 1892579) (lf 5682263784414951669772) (lf 1892579) (lf 1892579)) (lf 3244331)) (node (node (lf 15369281699) (lf 6715425585324827770924) (lf 15369281699) (lf 15369281699)) (node (lf 12248998395249496195084) (lf 8855473103149164445786) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175145189) (lf 7453367392674450538516) (lf 16175145189) (lf 16175145189)) (lf 3490145))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 286725) (lf 286725)) (node (lf 15369347237) (lf 8043591158634331406380) (lf 15369347237) (lf 15369347237)) (node (lf 936861435992506508) (lf 9372063002007264231514) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712081641) (lf 7674755343157132083220) (lf 16712081641) (lf 16712081641))) (node (node (lf 112161729912964) (lf 1035926877187244043) (lf 112161729912964) (lf 112161729912964)) (node (lf 7449468967) (lf 9150404814656219037748) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 1103473178908606496) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 7674728328156437577760) (lf 1728691) (lf 1728691))) (node (node (lf 7822230218758660702340) (lf 7896017195049270280216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1531963) (lf 9150539923744552026166) (lf 1531963) (lf 1531963)) (node (lf 999919527894007962) (lf 7305577260705321746440) (lf 999919527894007962) (lf 999919527894007962)) (lf 2105585)) (node (node (lf 1279039888305635348) (lf 9150611964845915668504) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1630279) (lf 9371954907919625748556) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 6493920523659648335884) (lf 1876069) (lf 1876069)) (lf 3309873))) (node (node (node (lf 1089541) (lf 3424627) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 9371765739143089799212) (lf 15503515811) (lf 15503515811)) (node (lf 53331750395921) (lf 9372063007504822370404) (lf 53331750395921) (lf 53331750395921)) (node (lf 827437) (lf 8191075027137100775446) (lf 827437) (lf 827437))) (node (node (lf 5435957257) (lf 1008923970718318603) (lf 5435957257) (lf 5435957257)) (node (lf 3557187603) (lf 8265096207105371308084) (lf 3557187603) (lf 3557187603)) (node (lf 9076798001593970114710) (lf 1103509463061299236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 7453340380972290916390) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870386017198226) (lf 8855256894083166552088) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11732412989545260630046) (lf 8855446061760190873654) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690001951) (lf 7969687068957837836296) (lf 53332690001951) (lf 53332690001951)) (lf 3326217)) (node (node (lf 2214846491) (lf 6715425576528734748700) (lf 2214846491) (lf 2214846491)) (node (lf 13356277897) (lf 8486484175180238897236) (lf 13356277897) (lf 13356277897)) (node (lf 61029942616163) (lf 7674521151578461880332) (lf 61029942616163) (lf 61029942616163)) (lf 3211583))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 127555161342088) (lf 8855392013067104190508) (lf 127555161342088) (lf 127555161342088)) (node (lf 6107603027) (lf 1103490769484300296) (lf 6107603027) (lf 6107603027)) (node (lf 1958119) (lf 8560226081394077073430) (lf 1958119) (lf 1958119))) (node (node (lf 14161207443) (lf 1080990361923141639) (lf 14161207443) (lf 14161207443)) (node (lf 3557072917) (lf 9150566944242804670516) (lf 3557072917) (lf 3557072917)) (node (lf 119311441764505) (lf 1103500667773452336) (lf 119311441764505) (lf 119311441764505)) (node (lf 136905775456473) (lf 8191327254005001420868) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972959257) (lf 8486421091800106762264) (lf 5972959257) (lf 5972959257)) (node (lf 4765294659) (lf 8412634134196832010298) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479638) (lf 8560036922513145774088) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3326231)) (node (node (lf 10625756950164884619280) (lf 7896044218846057807900) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1044953874766020804) (lf 8486484176279750525014) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 131407143297191) (lf 8560027917512914272268) (lf 131407143297191) (lf 131407143297191)) (lf 3342667))) (node (node (node (lf 1253513) (lf 1116976278524854283) (lf 1253513) (lf 1253513)) (node (lf 97318390292645) (lf 8486529189186280128556) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522515988) (lf 1103496267847827476) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1085498367650955440) (lf 8191327230915257237530) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 99516339626131) (lf 9371648634557661675544) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322663) (lf 8264979114614571089974) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711884953) (lf 1103509466014089296) (lf 16711884953) (lf 16711884953)) (lf 140204310388959)) (node (node (lf 50031738724379) (lf 8855401009271242670104) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953868503918561476612) (lf 8486457149184428113996) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9445746396616225063072) (lf 8781541966586139164680) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3277089)) (node (node (lf 11476983971) (lf 8486484144393913319452) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 9150666042126304673878) (lf 14698504387) (lf 14698504387)) (node (lf 1621361844068098148) (lf 6124994653782087483412) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3227993)))) (node (node (node (node (lf 548875) (lf 3228009) (lf 548875) (lf 548875)) (node (lf 99517413499013) (lf 8855247897879028072492) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712331) (lf 9371972933313251541088) (lf 1712331) (lf 1712331)) (node (lf 16040878251) (lf 8781623037976501747732) (lf 16040878251) (lf 16040878251))) (node (node (lf 253969) (lf 1008906378532012043) (lf 253969) (lf 253969)) (node (lf 1369121227842879504) (lf 8412553066105004310580) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 103367511405016791359471638) (lf 1103500666699710496) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007253) (lf 7674755349754201849888) (lf 2007253) (lf 2007253))) (node (node (lf 47832447000599) (lf 8486313005409049673752) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414164371814563866) (lf 8412679167994082541622) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853149) (lf 6124994647185017716744) (lf 14832853149) (lf 14832853149)) (lf 3195139)) (node (node (lf 88521223397525) (lf 9371981900930087698456) (lf 88521223397525) (lf 88521223397525)) (node (lf 1468229559387742214) (lf 9371972922318135263308) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 6778806341) (lf 7453151215494289850380) (lf 6778806341) (lf 6778806341)) (lf 3424565))) (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (node (lf 11208532105) (lf 7822338316140471222316) (lf 11208532105) (lf 11208532105)) (node (lf 1513271053890756624) (lf 9372063014101892137072) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 62129856897071) (lf 7453232285785140805654) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1204243) (lf 1008926169741606923) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 9150539922645040398388) (lf 12550840499) (lf 12550840499)) (node (lf 48934106603545) (lf 1103496269055787046) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130743) (lf 8191327237512327004198) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619768341) (lf 7896044216647034552344) (lf 18143619768341) (lf 18143619768341)) (node (lf 17114325175) (lf 8855464076158700388406) (lf 17114325175) (lf 17114325175)) (node (lf 12913288357932669026334) (lf 7305631303900850290696) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3162383)) (node (node (lf 2080595991) (lf 8412526031313100505116) (lf 2080595991) (lf 2080595991)) (node (lf 15638143175) (lf 8486511196778003169364) (lf 15638143175) (lf 15638143175)) (node (lf 57731273252903) (lf 5903651734897633214476) (lf 57731273252903) (lf 57731273252903)) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 819738698689216523) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994520702000933650442) (lf 8412679162496524402732) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698586323) (lf 1103503963624030216) (lf 14698586323) (lf 14698586323)) (node (lf 7584211049) (lf 8560289131788860375062) (lf 7584211049) (lf 7584211049))) (node (node (lf 1220629) (lf 1117024657037197323) (lf 1220629) (lf 1220629)) (node (lf 134152566751380) (lf 8855446060660679245876) (lf 134152566751380) (lf 134152566751380)) (node (lf 16711885015) (lf 1103500668712976446) (lf 16711885015) (lf 16711885015)) (node (lf 1121531563521933528) (lf 8191327257303536304202) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88520954929289) (lf 7896161310237346398232) (lf 88520954929289) (lf 88520954929289)) (node (lf 13624713411) (lf 9150593969139103825978) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 8560054936911655288840) (lf 53332689952801) (lf 53332689952801)) (lf 3244315)) (node (node (lf 15100813469) (lf 8043735265026314502172) (lf 15100813469) (lf 15100813469)) (node (lf 1044953874766020744) (lf 8412724221582542372950) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 8781695141208057757862) (lf 7674638245168773726220) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244369))) (node (node (node (lf 614411) (lf 1035913683047514123) (lf 614411) (lf 614411)) (node (lf 96768634470564) (lf 8855473077860397006892) (lf 96768634470564) (lf 96768634470564)) (node (lf 121510599237781) (lf 1103469879702585366) (lf 121510599237781) (lf 121510599237781)) (node (lf 811091) (lf 7010510433512864399392) (lf 811091) (lf 811091))) (node (node (lf 99516339658901) (lf 7527046284777389129752) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107989974220161190) (lf 8043699250522946633782) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1558297154224275530) (lf 1103512765085892696) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 1153061708850118846)) (node (node (lf 102814874558611) (lf 8412697165899917639704) (lf 102814874558611) (lf 102814874558611)) (node (lf 15369543875) (lf 8265105227498765598796) (lf 15369543875) (lf 15369543875)) (node (lf 6913024067) (lf 8781559980984648679432) (lf 6913024067) (lf 6913024067)) (lf 3162407)) (node (node (lf 15235113123) (lf 8855464061865049227292) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 8486511200076538052698) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 7969732111551181389844) (lf 136905372803303) (lf 136905372803303)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244399) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 7527091331768779194412) (lf 56628540137507) (lf 56628540137507)) (node (lf 1663175) (lf 9150666047623862812768) (lf 1663175) (lf 1663175)) (node (lf 15973761194) (lf 7305604289999667413014) (lf 15973761194) (lf 15973761194))) (node (node (lf 385055) (lf 1116992771199516683) (lf 385055) (lf 385055)) (node (lf 1369155862660481040) (lf 8265060178308352278580) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 118211661586583) (lf 1103475378200330276) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 8781587015776552484896) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279848181766) (lf 6863008534118911098904) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015911211163) (lf 9371909859828724056118) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 7674521149379438624776) (lf 14832804045) (lf 14832804045)) (lf 3318163)) (node (node (lf 121506840682645) (lf 6641602571436743295004) (lf 121506840682645) (lf 121506840682645)) (node (lf 15503777987) (lf 9150666036628746534988) (lf 15503777987) (lf 15503777987)) (node (lf 13134550210374361710628) (lf 8559955859918876213260) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3227961))) (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (node (lf 15637733513) (lf 8412634126500250615852) (lf 15637733513) (lf 15637733513)) (node (lf 1843409) (lf 1103466580228128776) (lf 1843409) (lf 1843409)) (node (lf 1648386740300070958) (lf 8191210135125922136086) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 3422740499) (lf 1035951066443415563) (lf 3422740499) (lf 3422740499)) (node (lf 12282388643) (lf 8412679166894570913844) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 1103478677137915946) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781975) (lf 8560081977201117233194) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910025) (lf 8855274908481676066840) (lf 1677910025) (lf 1677910025)) (node (lf 17248542897) (lf 9150620988537844842550) (lf 17248542897) (lf 17248542897)) (node (lf 15101321435) (lf 8191075019440519381000) (lf 15101321435) (lf 15101321435)) (lf 3293455)) (node (node (lf 6375596055) (lf 9371756723147742019612) (lf 6375596055) (lf 6375596055)) (node (lf 14027366537) (lf 8855464092651374805076) (lf 14027366537) (lf 14027366537)) (node (lf 61029808136231) (lf 7010483400919983849484) (lf 61029808136231) (lf 61029808136231)) (lf 3162439))) (node (node (node (lf 581639) (lf 954846689523597323) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 9371909854331165917228) (lf 12550758563) (lf 12550758563)) (node (lf 14430134467) (lf 1103469879031496716) (lf 14430134467) (lf 14430134467)) (node (lf 62129856716849) (lf 7453205266386399789082) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190542357) (lf 6715317487938654404632) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309015) (lf 8855464075059188760628) (lf 4228309015) (lf 4228309015)) (node (lf 136904298930389) (lf 1103500669249847366) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007261) (lf 8781650096957661364312) (lf 2007261) (lf 2007261))) (node (node (lf 119307817394313) (lf 8486457120597125791768) (lf 119307817394313) (lf 119307817394313)) (node (lf 15235342531) (lf 9371972912422530613306) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457250336) (lf 7969849198544423469064) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391773)) (node (node (lf 2617548835) (lf 9150539909450900865052) (lf 2617548835) (lf 2617548835)) (node (lf 1486229663507824650) (lf 9371954913417183887446) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 1908841) (lf 7969876222341210996748) (lf 1908841) (lf 1908841)) (lf 3391829))) (node (node (node (lf 81000833945388945089052676) (lf 1035922479140667403) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 9372062976718496792620) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406036) (lf 1103486372377247766) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007267) (lf 8781397864592202580000) (lf 2007267) (lf 2007267))) (node (node (lf 117110136316053) (lf 8264916047727113371672) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421721) (lf 8855355989767643299894) (lf 3691421721) (lf 3691421721)) (node (lf 12765570287405265141786) (lf 5460866824533992112136) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 17249067257)) (node (node (lf 119857237680274) (lf 9371927857734559154200) (lf 119857237680274) (lf 119857237680274)) (node (lf 15369609413) (lf 9371909871923351961676) (lf 15369609413) (lf 15369609413)) (node (lf 1876195) (lf 8560289124092278980616) (lf 1876195) (lf 1876195)) (lf 3326247)) (node (node (lf 10773348927598900822020) (lf 9150620974244193681436) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 42336231399437) (lf 8855464095949909688410) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016103) (lf 8560036929110215540756) (lf 16712016103) (lf 16712016103)) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 10847144912192639614982) (lf 8264961094718503436332) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1958087) (lf 9150621013826612281444) (lf 1958087) (lf 1958087)) (node (lf 925797) (lf 7305631311597431685142) (lf 925797) (lf 925797))) (node (node (lf 3288473613) (lf 1080976068271767559) (lf 3288473613) (lf 3288473613)) (node (lf 1974449) (lf 9150503893848021368884) (lf 1974449) (lf 1974449)) (node (lf 8191327264458147414166) (lf 1103490771363348516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 8560054952304818077732) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782161559) (lf 8043600154838469885976) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564735) (lf 8855419040162426601526) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 8781325793804024987656) (lf 1826911) (lf 1826911)) (lf 3211529)) (node (node (lf 990879889489084564) (lf 7895981168451274506268) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127008023044291) (lf 8486466160781729382484) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003056068993060733092) (lf 7010438364923710062604) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391803))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 15637815433) (lf 9371864818334892130348) (lf 15637815433) (lf 15637815433)) (node (lf 132506252353741) (lf 1103475376321282056) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735783) (lf 7674737329858134196246) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013707411) (lf 1080989262411497479) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 9371909858729212428340) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12691900407449987498008) (lf 1103489672657010736) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2039929) (lf 8781623053369664536624) (lf 2039929) (lf 2039929))) (node (node (lf 2214797333) (lf 7896125281440327368728) (lf 2214797333) (lf 2214797333)) (node (lf 17181425840) (lf 9372062982216054931510) (lf 17181425840) (lf 17181425840)) (node (lf 17114603743) (lf 7231871349203642138632) (lf 17114603743) (lf 17114603743)) (lf 3211543)) (node (node (lf 53328528777241) (lf 8412535038512355262492) (lf 53328528777241) (lf 53328528777241)) (node (lf 15638143185) (lf 9150621005030519259220) (lf 15638143185) (lf 15638143185)) (node (lf 128108608413863) (lf 7969714092754625363980) (lf 128108608413863) (lf 128108608413863)) (lf 3293511))) (node (node (node (lf 1188959098322862084) (lf 1026904284635267083) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131661) (lf 9150566939844758159404) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972369429) (lf 1103496267310956556) (lf 48933972369429) (lf 48933972369429)) (node (lf 62129454063665) (lf 7969759136447480545306) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83417800140907063963435012) (lf 8412417942723020161048) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015642841255) (lf 9150620987438333214772) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762026649) (lf 1103503968053215306) (lf 136903762026649) (lf 136903762026649)) (lf 1720444884563640414)) (node (node (lf 972861642219094152) (lf 8043744270026546003992) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1613893) (lf 7896161338824648720460) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 7453376393276635529224) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522845)) (node (node (lf 11208532131) (lf 8486466129995403804700) (lf 11208532131) (lf 11208532131)) (node (lf 1679563) (lf 9371972927815693402198) (lf 1679563) (lf 1679563)) (node (lf 66528037642341) (lf 8191327223218675843084) (lf 66528037642341) (lf 66528037642341)) (lf 3539285))) (node (node (node (lf 112711552835717) (lf 918833285130780683) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154468903) (lf 8264961099116549947444) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 1103472078994309146) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 7674701306558673305632) (lf 2023635) (lf 2023635))) (node (node (lf 117110136283269) (lf 9371720692151699734552) (lf 117110136283269) (lf 117110136283269)) (node (lf 171527438237720) (lf 8265096208204882935862) (lf 171527438237720) (lf 171527438237720)) (node (lf 999920078253867210) (lf 7674476113383164837896) (lf 999920078253867210) (lf 999920078253867210)) (lf 17249018097)) (node (node (lf 1286173) (lf 9150593950447406153752) (lf 1286173) (lf 1286173)) (node (lf 15369543813) (lf 9371927886321861476428) (lf 15369543813) (lf 15369543813)) (node (lf 15504007363) (lf 5903624713299868942348) (lf 15504007363) (lf 15504007363)) (lf 3309867)) (node (node (lf 99517413499043) (lf 6862999537914772619308) (lf 99517413499043) (lf 99517413499043)) (node (lf 121509793849541) (lf 9150621008329054142554) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175145189) (lf 7674728321559367811092) (lf 16175145189) (lf 16175145189)) (lf 3514795))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 548869) (lf 548869)) (node (lf 12148056197) (lf 8264952087519248678956) (lf 12148056197) (lf 12148056197)) (node (lf 990906280989769868) (lf 8486529217773582450784) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712081641) (lf 7969930269934786052116) (lf 16712081641) (lf 16712081641))) (node (node (lf 112161730035853) (lf 1080962874132037639) (lf 112161730035853) (lf 112161730035853)) (node (lf 7449600047) (lf 9371765743541136310324) (lf 7449600047) (lf 7449600047)) (node (lf 65426780905495) (lf 1103475377931894816) (lf 65426780905495) (lf 65426780905495)) (node (lf 1108019663920054450) (lf 7453376406470775062560) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7822230220957683957892) (lf 8043591147639215128600) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638576050203) (lf 9371900852629469298742) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 7969660047360073564168) (lf 15101305051) (lf 15101305051)) (lf 2105569)) (node (node (lf 1279039888305635340) (lf 9371972893730832941080) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 56630687883331) (lf 8486529206778466173004) (lf 56630687883331) (lf 56630687883331)) (node (lf 7047258211) (lf 7010429357724455305228) (lf 7047258211) (lf 7047258211)) (lf 3326257))) (node (node (node (lf 872488965) (lf 3506547) (lf 872488965) (lf 872488965)) (node (lf 15503646887) (lf 8264979109117012951084) (lf 15503646887) (lf 15503646887)) (node (lf 62128917192721) (lf 9150666050922397696102) (lf 62128917192721) (lf 62128917192721)) (node (lf 630829) (lf 8560009908611962896406) (lf 630829) (lf 630829))) (node (node (lf 3288604689) (lf 1035945568885194763) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 8412670159695316156468) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 1103512761596231716) (lf 1777753) (lf 1777753)) (node (lf 17114800375) (lf 8191210143922015158310) (lf 17114800375) (lf 17114800375))) (node (node (lf 117659959230615) (lf 9150404799263056248856) (lf 117659959230615) (lf 117659959230615)) (node (lf 11732696719070564040734) (lf 9150593966940080570422) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825498701855) (lf 6051252706886319079432) (lf 69825498701855) (lf 69825498701855)) (lf 3195149)) (node (node (lf 2214846487) (lf 7527082315773431414812) (lf 2214846487) (lf 2214846487)) (node (lf 14564335815) (lf 8855419056655101018196) (lf 14564335815) (lf 14564335815)) (node (lf 57731273482311) (lf 7969669056758351577100) (lf 57731273482311) (lf 57731273482311)) (lf 3244351))) (node (node (node (lf 11074183301) (lf 702645106632753163) (lf 11074183301) (lf 11074183301)) (node (lf 127555161325704) (lf 9150539918246993887276) (lf 127555161325704) (lf 127555161325704)) (node (lf 6107619411) (lf 1103492968507588616) (lf 6107619411) (lf 6107619411)) (node (lf 2089199) (lf 8781587010278994346006) (lf 2089199) (lf 2089199))) (node (node (lf 12013756563) (lf 1080990361923141643) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 9371927873127721943092) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101272279) (lf 1103503966308384816) (lf 15101272279) (lf 15101272279)) (node (lf 9445854497302812360920) (lf 7674755370644922777670) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5972893705) (lf 8855355973274968883224) (lf 5972893705) (lf 5972893705)) (node (lf 5033730115) (lf 8855355991966666555450) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 8781397851398063046664) (lf 1843297) (lf 1843297)) (lf 3522841)) (node (node (lf 10625756950164750401552) (lf 8412634117704157593628) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 972891882010476680) (lf 8855419057754612645974) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 135805189808295) (lf 7969741114352389636108) (lf 135805189808295) (lf 135805189808295)) (lf 3457357))) (node (node (node (lf 106507) (lf 774704900767711239) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 8855464070661142249516) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531270608053633044) (lf 1103500665894404116) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1153054011731607728) (lf 8560262112390119358490) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 117108525670547) (lf 6641602569237720039448) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322647) (lf 8855274924974350483510) (lf 135802505322647) (lf 135802505322647)) (node (lf 9150593986187843240088) (lf 1103512764549021776) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 140204310388927)) (node (node (lf 85231410240267290920763402) (lf 9150548914451132366872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11953940561512599404548) (lf 8855392030659290234956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1859683) (lf 7674755336560062316552) (lf 1859683) (lf 1859683)) (lf 3293473)) (node (node (lf 12013854883) (lf 8412724189696705167388) (lf 12013854883) (lf 12013854883)) (node (lf 1663171) (lf 9372026971011221946454) (lf 1663171) (lf 1663171)) (node (lf 136904835916005) (lf 7969669061156398088212) (lf 136904835916005) (lf 136904835916005)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3309929) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 9150395803058917769260) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712327) (lf 8855473106447699329120) (lf 1712327) (lf 1712327)) (node (lf 16040681643) (lf 8560289130689348747284) (lf 16040681643) (lf 16040681643))) (node (node (lf 385041) (lf 1026920777309929483) (lf 385041) (lf 385041)) (node (lf 1369155862660497452) (lf 8855274923874838855732) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 122610110881943) (lf 1103509462792863776) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007221) (lf 8560199065293870940192) (lf 2007221) (lf 2007221))) (node (node (lf 84022336846697872777953286) (lf 8855247886883911794712) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1414162721943142426) (lf 8486466144289054965814) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305045) (lf 7231799291609604079624) (lf 15101305045) (lf 15101305045)) (lf 3227907)) (node (node (lf 88521223397517) (lf 9150666008041444212760) (lf 88521223397517) (lf 88521223397517)) (node (lf 12027736550504384708614) (lf 8855473095452583051340) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258181) (lf 7674512144379207122956) (lf 7047258181) (lf 7047258181)) (lf 3506485))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 15637733541) (lf 7896125292435443646508) (lf 15637733541) (lf 15637733541)) (node (lf 1712333) (lf 1103458883646619656) (lf 1712333) (lf 1712333)) (node (lf 69826438291503) (lf 8191102048734865047574) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1543675923) (lf 1035947767908483083) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 9371900851529957670964) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 1103500667102363686) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783975) (lf 8560262118987189125158) (lf 17114783975) (lf 17114783975))) (node (node (lf 1677910037) (lf 8264979098121896673304) (lf 1677910037) (lf 1677910037)) (node (lf 140200551866551) (lf 9150611981338590085174) (lf 140200551866551) (lf 140200551866551)) (node (lf 12913288357932668993566) (lf 7453205256490795139080) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3211535)) (node (node (lf 4228112411) (lf 8486313007608072929308) (lf 4228112411) (lf 4228112411)) (node (lf 14564253833) (lf 8855446078252865290324) (lf 14564253833) (lf 14564253833)) (node (lf 61029808365639) (lf 6272586616372495335436) (lf 61029808365639) (lf 61029808365639)) (lf 3547567))) (node (node (node (lf 73735) (lf 837753097467133959) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 8486466138791496826924) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295916739) (lf 1103509461182251016) (lf 14295916739) (lf 14295916739)) (node (lf 7584211025) (lf 6125039693076896153626) (lf 7584211025) (lf 7584211025))) (node (node (lf 46731190509587) (lf 1144050653250650123) (lf 46731190509587) (lf 46731190509587)) (node (lf 134152566636692) (lf 9150593965840568942644) (lf 134152566636692) (lf 134152566636692)) (node (lf 14564384921) (lf 1103509464806129726) (lf 14564384921) (lf 14564384921)) (node (lf 1153058410180968664) (lf 8781623067663315697738) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 119307817394327) (lf 8043735262827291246616) (lf 119307817394327) (lf 119307817394327)) (node (lf 14161584323) (lf 8486529196882861523002) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 8191147077034557440008) (lf 53332287299617) (lf 53332287299617)) (lf 3277083)) (node (node (lf 15100813465) (lf 8412670146501176623132) (lf 15100813465) (lf 15100813465)) (node (lf 1044953874766004360) (lf 8486511197877514797142) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 9076843046387410583718) (lf 7969786150348663422988) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260753))) (node (node (node (lf 1155085) (lf 1116978477548142603) (lf 1155085) (lf 1155085)) (node (lf 96768634470540) (lf 9150620983040286703660) (lf 96768634470540) (lf 96768634470540)) (node (lf 119311307415701) (lf 1103472078725873686) (lf 119311307415701) (lf 119311307415701)) (node (lf 679987) (lf 7305658338692754096160) (lf 679987) (lf 679987))) (node (node (lf 117108525703317) (lf 7822194189957278826520) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220161174) (lf 8265060179407863906358) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1558297154224275482) (lf 1103509466953613406) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 1153061708849987774)) (node (node (lf 120409073885339) (lf 8486484142194890063896) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111747289283) (lf 8412679180088710447180) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913024035) (lf 8560226073697495678984) (lf 6913024035) (lf 6913024035)) (lf 3227943)) (node (node (lf 8338730055520019054755) (lf 9150611967044938924060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 8855446081551400173658) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145191) (lf 8560027921910960783380) (lf 16175145191) (lf 16175145191)) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3260783) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 7822239236948668891180) (lf 56628540203047) (lf 56628540203047)) (node (lf 1827019) (lf 9372026976508780085344) (lf 1827019) (lf 1827019)) (node (lf 15973564586) (lf 7453178242589612261398) (lf 15973564586) (lf 15973564586))) (node (node (lf 9961448981879765155846) (lf 1035930175722176523) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 1450157) (lf 8412634130898297126964) (lf 1450157) (lf 1450157)) (node (lf 122609976533143) (lf 1103478676735262756) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147479) (lf 8560262115688654241824) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279781031942) (lf 7527091320773662916632) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155454634) (lf 8265123229802647207990) (lf 104466155454634) (lf 104466155454634)) (node (lf 14832803997) (lf 7969669054559328321544) (lf 14832803997) (lf 14832803997)) (lf 3326211)) (node (node (lf 121506840682637) (lf 6715389547731715719196) (lf 121506840682637) (lf 121506840682637)) (node (lf 1761479) (lf 9372026965513663807564) (lf 1761479) (lf 1761479)) (node (lf 125909316706469) (lf 8781316788803793485836) (lf 125909316706469) (lf 125909316706469)) (lf 3277113))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 11879620745) (lf 8486421102795223040044) (lf 11879620745) (lf 11879620745)) (node (lf 1974481) (lf 1103469878763061256) (lf 1974481) (lf 1974481)) (node (lf 16175194343) (lf 7453367393773962166294) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570224147) (lf 1117015860944044043) (lf 5570224147) (lf 5570224147)) (node (lf 12282388627) (lf 8486466143189543338036) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332377) (lf 1103500667370799146) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577781943) (lf 8560262121186212380714) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945346057) (lf 9150422813661565763608) (lf 48929945346057) (lf 48929945346057)) (node (lf 17248542881) (lf 9371981917422762115126) (lf 17248542881) (lf 17248542881)) (node (lf 140202833862875) (lf 8560009900915381501960) (lf 140202833862875) (lf 140202833862875)) (lf 3326223)) (node (node (lf 6375858207) (lf 7527091322972686172188) (lf 6375858207) (lf 6375858207)) (node (lf 15638143173) (lf 9150611997831264501844) (lf 15638143173) (lf 15638143173)) (node (lf 108203214782563847118798918) (lf 7305631306099873546252) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211591))) (node (node (node (lf 1122313) (lf 963853888912556043) (lf 1122313) (lf 1122313)) (node (lf 102266125508770) (lf 8265123224305089069100) (lf 102266125508770) (lf 102266125508770)) (node (lf 14430134419) (lf 1103472078054785036) (lf 14430134419) (lf 14430134419)) (node (lf 7584161873) (lf 7674566195271317061658) (lf 7584161873) (lf 7584161873))) (node (node (lf 46732801155093) (lf 7822122132363240767512) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691307031) (lf 9150611980239078457396) (lf 3691307031) (lf 3691307031)) (node (lf 123709622493337) (lf 1103503967784779846) (lf 123709622493337) (lf 123709622493337)) (lf 17181868252)) (node (node (lf 720660063086346376) (lf 8855392002071987912728) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161633475) (lf 8855473085556978401338) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401054597152) (lf 7453367386077380771848) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440925)) (node (node (lf 2885984291) (lf 9371900838335818137628) (lf 2885984291) (lf 2885984291)) (node (lf 1486237360089219082) (lf 8486529212276024311894) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 62129454243941) (lf 8560172032700990390284) (lf 62129454243941) (lf 62129454243941)) (lf 3424597))) (node (node (node (lf 81000834017446539126980612) (lf 1116987273641295883) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 7527091336166825705524) (lf 3288719399) (lf 3288719399)) (node (lf 9002984002601856041108) (lf 1103500666028621846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007251) (lf 7674611234566125731872) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626117) (lf 8412490000317058220056) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120623157) (lf 9150503894947532996662) (lf 8120623157) (lf 8120623157)) (node (lf 121510733373595) (lf 5534653800828964536328) (lf 121510733373595) (lf 121510733373595)) (lf 17249067249)) (node (node (lf 119859250954395) (lf 8412724187497681911832) (lf 119859250954395) (lf 119859250954395)) (node (lf 13758931077) (lf 8412697194487219961932) (lf 13758931077) (lf 13758931077)) (node (lf 15369789635) (lf 8781695088973470040072) (lf 15369789635) (lf 15369789635)) (lf 3162411)) (node (node (lf 11611185315) (lf 9150666010240467468316) (lf 11611185315) (lf 11611185315)) (node (lf 5436448837) (lf 9150612001129799385178) (lf 5436448837) (lf 5436448837)) (node (lf 1908967) (lf 7969786154746709934100) (lf 1908967) (lf 1908967)) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109417990) (lf 8412535047308448284716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1958111) (lf 9371981942711529554020) (lf 1958111) (lf 1958111)) (node (lf 925773) (lf 7453205264187376533526) (lf 925773) (lf 925773))) (node (node (lf 5435957261) (lf 1117004865827602443) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 9371864822732938641460) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1103496268921569316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800631) (lf 7969786163542802956324) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782145171) (lf 8264961083723387158552) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823216705591) (lf 9150566945342316298294) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 5903651732698609958920) (lf 53332690034775) (lf 53332690034775)) (lf 3227913)) (node (node (lf 990879889489084556) (lf 8264916049926136627228) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14027382981) (lf 8855401042256591503444) (lf 14027382981) (lf 14027382981)) (node (lf 1099004218327990436) (lf 7231799293808627335180) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3440955))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 96768164659336) (lf 7896161321232462676012) (lf 96768164659336) (lf 96768164659336)) (node (lf 16175079633) (lf 1103478674856214536) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 7674755344256643710998) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 1080989262411497483) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 8265123228703135580212) (lf 1482805) (lf 1482805)) (node (lf 123709622509781) (lf 1103490772168654896) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121147497) (lf 7674737351848366751806) (lf 8121147497) (lf 8121147497))) (node (node (lf 1677893641) (lf 8043699234030272217112) (lf 1677893641) (lf 1677893641)) (node (lf 17181425824) (lf 7896125300132025040954) (lf 17181425824) (lf 17181425824)) (node (lf 14967070935) (lf 7305658325498614562824) (lf 14967070935) (lf 14967070935)) (lf 3227927)) (node (node (lf 53328528777233) (lf 8486322014807327686684) (lf 53328528777233) (lf 53328528777233)) (node (lf 14564335753) (lf 9150666041026793046100) (lf 14564335753) (lf 14564335753)) (node (lf 131407143526567) (lf 8560009903114404757516) (lf 131407143526567) (lf 131407143526567)) (lf 3342663))) (node (node (node (lf 1188963496369373188) (lf 1035911484024225803) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 24741897609229) (lf 8412724198492798189612) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 1103509461450686476) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192074449) (lf 7969876230037792391194) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 86321931657363) (lf 8486204919017992585240) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015642841239) (lf 9371981916323250487348) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950553) (lf 1103509465611436106) (lf 16711950553) (lf 16711950553)) (lf 1720444884563640382)) (node (node (lf 972865490711134344) (lf 8265105198911463276568) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 55531042021443) (lf 8043735291414593568844) (lf 55531042021443) (lf 55531042021443)) (node (lf 9445746397716005191840) (lf 7674737322161552801800) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3178785)) (node (node (lf 11476967587) (lf 8855401011470265925660) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 8855473100950141190230) (lf 120410282221763) (lf 120410282221763)) (node (lf 1621357445551800420) (lf 8560262104693537964044) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3359063))) (node (node (node (lf 112711552966797) (lf 963869282075574283) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243499) (lf 8412535051706494795828) (lf 4228243499) (lf 4228243499)) (node (lf 52232775721031) (lf 1103478676064174106) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 8560145022098342395936) (lf 2023603) (lf 2023603))) (node (node (lf 6641530511650192507012) (lf 6715425574329711493144) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 171531867439156) (lf 8412670160794827784246) (lf 171531867439156) (lf 171531867439156)) (node (lf 999920078253867162) (lf 5534689829625983565832) (lf 999920078253867162) (lf 999920078253867162)) (lf 17249018081)) (node (node (lf 18143888236565) (lf 9371954879332323426328) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377247941) (lf 8412724216084984234060) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 6051198665889813790732) (lf 15504007331) (lf 15504007331)) (lf 3178801)) (node (node (lf 125905692565667) (lf 7527082324569524437036) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 9371981937213971415130) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712016101) (lf 8560172037099036901396) (lf 16712016101) (lf 16712016101)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p31553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20843384571900215c200ac71700291c3e38980148e1b1c3c00a47098e1a0052192c70900290166050804f00b109fe18381af04fe0c923e1c0530f853e4e05980511f253c4e3448f129e5b1bf47964efd8d123bf2367c6890d9d166e345859a8d8f1a2436344758d1a11d22d0c68b0b411676345859c8b3f1a2c2cf447b8d1a11ea23bc68d08ed11ce346847288f31a3423c42cd8d1e0b32167c68f059d1b2634486c88d9b1a243664f038d1e3c0a7dbc6f90dad1c2e13a806b0e1501667db80589f0b052c7c2501f8b02008a80ec14d02411e9626686ab0d8d1de63838ee8849b01a40d783070506076416d824c80c3028c030424d849a1de441c87a4a03718e437b86f08f571fcc3d550198da60cf23b9c2d70ee5405e16982d51c5940562918a488f8b1eb43e250138876100a3a4c8370e914046057812d021d403e00f8382a01b00740bd500b80420e0a804c0b909413f961cd84a08f4b1e947f2500789c21592802c3bb0805400e21f85649f77013c095812105a23eec10c50018f6a1c6a7ffc65505253f4e7e981c49eef0d241eb47c384fa3dda396c8390f85025e02780970e5a20dc38d805d000a3de27ccc045010514c636d85308f73053c0914731812e3e64088405b812e1cb4398883710521c6c3dc805b000e0e227fec2e306613fee26385649ff30fc42154ff7809e001c02e4ff585b61dca7f9c02700ed1dee7da877a9f47013c7d14ff1809e0e2a7f7c0970e5a20dc3e4842a8e6f1cdc04b4fed8a9a128a388c04f0e211c7e38f88290f060a4a7f5c04f00c13dce04b8f7305253fa604b872d106e1c6c02e4f799ef2086a411c83b104619c27f3c7c908513f860278fe09fcb0c1c1924fe39f6a1e0a7f0c02b00b13e76027805a9f07013c016805a8ee7013c7ce87f30ee6086400780051f053e7602787230e863e727efc6db064d1cce04b83270e661ea640c87a88e9b1cfc3a6477d8fe61df27eec48f02451efe3d687be8e5f1cbc04b44a3812e10b4251872c9f6f3edc0e04073809e0264039805b1fb73ed43944fd9888e147c2774fd78a3e30327eac8410f3b20ec3ce4fd38e7e1d8a395c7d10f5a1caa7e8c26b1f5d3f3e0dc833e9f9b12940a7849a8e331c643ed4fcb90821fa641d87e8905f20c441747358e6a025a7e4c31d067d3f1e3f187fd10891f5641d87d49f8b172c20e85ce9f871a7429186e09f8302ec0bd4fbf85da08ac19e4f6b9ed60d027dec2a7063e0c2a41ec83f107a3d4a7ddc00500b93ee639980968eef20dc3bb476f90521dba7dbc7631f6b20a438f4fb3826207027c8c051012e3e6408b479b907e1e6a385c24b0eee1c2c7c847818ef21e04148472790721c9a7bfc6711efe200a7d8c6090cc53ebe02180809f5b0ec41204fab839a0d027d2c0531f493e5e02280848edb00e404047158eda1dcc38587150e361ef47cb4711812e1cb4398870b0e221c6c3dc8f979f2e01727d4c8290f713e9e3b987f30f793e960ec821a9f470d241c54fa1869212141c74f9f8bee172a7cec0590006043a7cdc073051a1c9c3c0c8390f011cfe414873e9f331cfc41487308f0b1c543c24f97800e0e2a7b5c1931ed53e563c9873b906e1cea7b8c059012e3dc438d474f90321d3a7c9c1ad021d3e463bf828c9f1f20dc3b6474b90721d2a7c6c10f0e7e1c447c5c731012d1ed641b87b49f1301540d880970e5a1cc438587110f921ee4214851f07113e1e0e080971ee21d7a7c2c0b902411d063a088190ee13e0e08780591f031cec41b871a8e7320e439c4f7f907e20827bec7150ee53dee05481c09ef31dcc04b87150e693dde0ec82189eeb03040bd4f738efe3dc641b872c9edf1dfc7b6c70b0e5a025a7b5c04101013da634986df1dc73b8c3614f6784120b2a7b2c29d1ec7198c7b0c4130cd13d7e34683730a2a11ca7aec6a70d12182c78947198e3220d27adc1bd0aa53d6620d84a09eaf04741784f5582ca06127a9c6930dc13cbe797879a8f1720ec3c54f5181da3d3e34782ab05993d363568f3a9e9707840114f498d3e1b827a3c6050cc13d163ea883b0fed3d0e346844b098a145c07784749e8311142324f3f88863c8a79ec6ab099a3cee38086cb8d121b2a412c8250ce13ce63ab87d790621f5a3f3c7e7107e1d4a79bc6a70dd917b634485ed0d521b2279ac7ed0ffa1e82799c7d31e6320fc3f34f2f907e20aa796c6890c0a1b1a795c1cd0ac93ca627786710fd620c44124f2789123c963e987df907e1f7a3c6c8310f193c8e35284b1021a122a790c6751ddd3c7e28a837f08053c762858f1b87c6100a78cc6c31e2f154478ac82f10621fe22ccc68b0b313c4e37a86c89e230cac18c42cb8d1e0b2a787c14b017203fa785cf0b1e1b3c342eb85dd17213c365ca85d9171d3c2e5c58b890bb62e1a784c6fb0dad3c1e3dd8f0590321d02781c2ad059507860f081e30d0d3c0635386ab0a893bfe20f86608d9f1c043674efd8d521b322aac5210aa93bee05c81009df314442054ef789be1b3a77ac6890d9d3bce34486a70d95128e41b87c8893b128c33e849c873f0e7c24e4ef18cee3bbe28c86d69ddb079412b480590762012775c6771dd3144436b4ee7844e0bc2772c5c51db13b8e4158ee1907e20f276fc0c902e93b7676e8baf09562f4276ec4af096a2e7a76dc44f08a2008a76cc1e504513b5e28f844709d9) (ReplayFast.packedGroup 6 0x1f2a85ec2011e0542ce1009056a1631c1436b43118df60c42854c0f908f142962bc85770045427625a846508c603341ae81a3081606e42108556a03705bc44b44f5889a13f2188c311116a427445785070a6e13d43f787a300d201ac85290a9203618e427f831d0dd60c3433d8897062a1852852c311116a4274457850721614276852889b213a42ca852d09d118e0c4445a85112149427684e83110a7a22d284ec4f50fd60c4445a90bd0a22143c44d88a1088a18e4375867b0d221ac435388a7119212ac84e50bd8c721bac33986d6a17713cc45744f5a17a42ec18888b509ea19cc82c50bd862222d47e786d689eb01a4036851d0a6e14ec45788a7088e13d285dc311116a3f3c85850b98c3e226a85ac0d9031142ce30f88c6a163429446350a98cee1b5a852c61d2149428e30f909f87c6226a7e7c06900da141c28790b0862301a403690a31f9e1e843f690b321463f3c3d087ed216a21b4033875b00d2061c0dc90a911760c441958897213e21d485bc29b068142d6034806d0a2e143485850b3918e187c44d850b0a2a42c6457909711410c4618886390dd93f3e1888fcf215f1bbc856c41f0dd942a6851831100d201b4311861d1136231c28585150c7222bc45086ed212e1fbc3d18fcea1470c44034806d00d6428c44b90a91176188c30e889b118e18e437586ed0a3a0c7418687a10fda13c44578f0907c642ae33a8612a1531a2c78450a78f361d4a84fc31100d201b403586270c42226c46385750c72184c375909f0dd9428e85190a591761a2c36b50a38c3a189446388750c72094c36b86750c2942861298614a13f147418e83e3061a22bc3d087ed09e1426e2ba859a9f9f01a4035831d061a3f3a83dc253062d405e151830e9f9f0cac44b4ea5852e0cf227bc6e906310c4635888a70d4e232425786b30ce619fc034831109ee22bc28f8fd90fd21fdc7e7855289ef2244036909b112e3c4418b86d709ee05c476c812920f6405c16b8ea4a13b20bc3eb86c308c617541ae83610b3222ea84dc2a70dae01a4033806b0a1a21b418787a10eb63f3c0c343118d62229c35388c90d662244339867f00d201b4033806b063a0cac44b82a706221e843f682f91dae0bdc42f88af110a0b2c16686d7008e08040fc80e101da142c044825702e636ba84cc7070dad425e22284f2a12b0c54198509380a61ef47d48f7d1f16002c10d509180da3db2847c50b0a053736052809901463732846c34921170e2c844d00100b9421e02884851f423c1c08b508581460172841c57b0c25420628981a2a0ff40047ce507d8072020a83dd0171c6141e6060901ca0ef14fc22984fca0eb03040b950738ca216a4318507185aa043a2b1c4e10abb158c369855ca0df06a402c506d83660b6c087506b88a6141c29984fca0d302ec0c68172a0cf1b042f1506582e605dc06484fc8f03096c0eb8780a0c7160c80f50618a2e1b5a1a9c35506a61a1a82fc7bf0711417638d805ea0b720343f584eca0b319043754181834a060282bc2ab05954156382833ea0a71ac437c853b0ddd414601383f91f3a413e7ed8074a09b1c943e8842ca0970ce436b50498aea1662823c099004e3e72755c5150dad0c1e18381af02cd3aa6754854f1d55411619a86d6a087040408480bd05954106260844b1ebd40fe2a78428a07b0d141c4503b817204a281cc033058a03720c0c0270302016281bc0130715087e168821ea06b0b9c16f8686a06709dc2d586530c6140c62ba8618a05f0b5c7c98741043d40b63cb8770a0570b5c7c9430985460c22814c3f900e91c3e782870ea04f121408b502581ca07e40114ecf8a9e3b3a811c785052507860f08212a04310fc3345011887619a23c0c2750f02092a802c01d01860b341094ff386ea3c842cc4f899f1209027d3c7e30ce13e6e0d2817f005201627c4c3c120093de609f8f9c9eef3e047ce477b8ef601721a8c351069e1a1a77bc1b11ed93bce7ce8f811f2520fe37a8ef290771be4358853b0dd520e637e8ef4866f0cdc36b48379efa1c8c02e483182563faa179c1230d720bb2175c2eb0cfe0bca414cfa70715209e3608300904b3ed402e4061809e0182410c0691f11207e0338f9a903b014c7bc471580aa1c5240dc279052520660368f7680e7019c03945ed8e0a17b2409c1a7202120460338ff2901f1a2477b405d809e017202fc04f00bd059e03481668433014c10c407780ce01da125c06b049505a6034816882d701a40b5438b80aa0e2a1eac06d07a90e2602a8388871f01541c7438d80aa0e3210ec0530439088602982208437014c10d421f80a6087a08bc051022d0446028811082270144089411580a20452087c051021d0f4e03683d280eb019c03a43d780da0f5a3d2c6890f4920364188824901320c440447e190621f823aac83b0ea915c641485708e1b20a438647fd905220323f2c8290fc91e564148794864b20dc19247c1906e204a3d7c8370f811e8e3d787a28f231ebc3c8475d8f5e1d723a3c7af0e8d1fee3fe87fa8fdb1ff43f647e38ffa1f8a3edc7fd0fb51d6e3fe875a8f8f207c3e34807903e201a389c83f0e251eb63d6881c90031eb440847d18f5a1f423f9c7f310351fc63f9880e8f331fcc3cc47b390321fc23cbc8190f2d1d9640c87648e1320e4384476b90721eca38bc8390ed519c641386708e27)) (q (ReplayFast.packedGroup 6 0x232c34986031122129c36190ed10be133c26d88a71142148c221904900da019c1ae837508c6226c3ec87d30faa1f1c77087f71baa0fea448d0e5112143be2258476912322d40c18311119601a403390ed21de217c436806502c205740dc90eb110a0bdc4488187023a1d7445387ff0a4612bc2a950efa1da217c0e490e0a1cb43bc87241cb83964382876c18321d943be0c184e121dd43960c190e521df217c876c2fb110a43ae10482cea1d33bfc2ad50038e06400a873c8851e9e2242872c1cf21c1438e314851d0db943860c190df80ca058286ec44b08e9436e36185d50bba231c86cc70321af0a7480850d389a611ca62ac37f0b3d060e066806900ce060c45a8c55115e434c0c4886d0a261c1c0e686d70d1a1a2c45088bb218e188c30e84a71136231c21e8564a1ab1ae408e82eea1a71d4c0348c55115e01b4798909711421a340c188b51f9e4262868c70721471a3c36b4ddb84a60c6a62ac183116a141c066831111961a4c03480672146110433b844d08a6228445384ab08ca1f4c3ee87db1dc21e6c3ae883503121b0c4368c55112e376c36f86d70c9a1c0c46350a3830622d4283853509fa415445d868b21464336463909f8e061b5a82ac623213d397e2ba86129bb70c74283816f063219e484c4c5580d201ac186831d09f71c1c0e6833e8307033418888cb0d2601a4033806b09f6060c45084b5218e22bc62a8ddb0fee1fe43fa87550f3a1f544178ee108ca11a4361866f06ba17542c78189061e397c45d886d112e14742cc816f0dc21a0c18e83189bb7033427d8183114212d462a90c7115e154428e8ddb105a1d543ce87d508ca19bc72f501b8a163b0e1f184fc9cbf01a4033806b03120c3c43688970aab14342aa4ddb8622232c0c188a1096a13ec2a88523114e14742ab81b9019a315486388af0d261b0c2ea8ec310be397c234835d2036433445d905501e2376c44250cd86ba17542ee8361118e226c21d90cca0ab415407080bb023602f444284ff05ee1b4c44885a106821ae411582f0a0ab008c2bc8598a0370d741f584fd0a16226c1b088bb0aee1662761c1bd05f20bec4368891110a143435c82ab0d1e03dc16584fd0d0e0d648124e5f8fba1d740c188a1096a0c4446584fb0aa2148c453851d019a315403480671bb62214076818910d9376e17b88911ba71ae408e84cf093d315686388af0622232c220845308ca229c3ea85230eb1060e27d83111196060c226844b217622bc45387e90a4212bc3acc7f70aa1060e27d80cd00d201b4033818320aa21b40de885f01ea22140c487590ea61d743e38f310ffe374c253854b09e231526e9c3111196154417b851d0a46224445386b9023a131424f455582de13fa0c1c4fb019a01a403381830622232c03680670eb21d743e387ff0aae15542538c55915e14247af847311360d741fd44fb98aa228427d84a7095e229c2258f5f1136108c46386231176371e2fd8dbd8aea369e1bc859889f73154450831111961a4c27d86c3105a1d547618da68307060c6d3d05510d913ee62a88a10d1a0c44465806700d6376c72f88af21a21474291854d114e13ec284844d09fe13f4024846f069a02ec011901b1b9236f40f581ed03ca41a43438dc7062a1ae46e988911f0a0b6c6d3501b809206441ff808289f701a403680672036130427d50d198aa228482a886d1d861d4c3ae8ee10ffe375282ac0fb01de221417d885e9d87033403480670311397e18888cb00d201b429084f10fda1fa442287f71bab41542a944fb9d86375472f8473032213ec76f501b80d211b428485171cbe3b3605d81749bb7175462a88a1084201b4033835d20360f3c1e2803b1d9a11cc7af8517082a020c6ed4ecd8a8e0c44465806d089a112c45785450a421054766501b8622232c62a88a10982229c29184db10be406c17d88851eb603ec436501b86ba31544508311119601a403687f70fd2406c85d84730a12433e45790c98a4213c285dc06900da110422690baa0371fd477087f70eaa315445080cd0622232c034806709b6130442f88a705f6148c44280fb20aa060c4364c558842033425a90c7115e31543fb87d508d20d741fb8f1d1135315606684b5218e22bc18888cb0d2601a40338c550a9a406c4368f5b10be432423284690886229c86786c3105a1d540c450cf86ba10842ea90cd899e432e03283cea1930c4446586930fa61f6c770883520aa1b0a863c06900da425c862c44521831fac3eb8464a03712d4066831111961a4c034806b2036225c86286c3218220b2862c54d096a43144209054a18b01a403590c18f3a1f5423290bf8cde0c3a80dc50d0a9a06e425a80cd0622232c349816f033e010480d86c320aa21043ea846508d2110485f8502a0ab06e418888cb0d261b743708651063a415446350bf87ee427a80dc0cd0622232c349882d10561f54770846508d21b84220831d0a060c6405e82b900460f7c1fb889a98ab12d40668311119601a4033806b0aa614742908523115e229c2298c55105a1d543ce87d503121194436866f0a1a0c3c80d84fe98ab12d4066831111961a4c045800d000201a403386c3217e0624436850d09fe05bc0c8906918aa430445d85dd118e430e382829d0681430636b84210e0a231c211889b06ea102a85fc7570fae11a432b83f70b1e10ac1b387cb8ed6) (ReplayFast.packedGroup 6 0x2cc3985111850606dc7c5510f81e20b3a886c2670109442e34d86dea2130994883c1df04ad092e00f824b1db6040241ec83d105544161c98022a2070fcc1f78d88a0ff41fc1c441379b2204dc6bc4fcb9f9613ba844d0890719440601390ff87e601d287ec5c50451059e0d680b302cd43d605780b31af543ce063817a8e131c2438e473180a21cc2873c04b0045092e2be86b70d0d075e13a81d704b6092a871c5a90715436e0608128a1730c5412b4fcf867e316e0ca86d691970ca415983169193146403f81a2918f0fbc2a848bb89ca1b3a45ac1cf0a1e21d2457c4110ac9229e22184a908c921b6221886c9143148c7e1889b8aa622163fd884490db12a47e1846510bf1f5c42147ff84020b2a076c0ed0599138e07a82cc89ab143c84c43fb8a1e11ca188c6ad0bf2083e37e86c8821302ec0b941038212005c0814183830623241fd820f0dfe135418888b4841f0fec3ad8067041e21b4034818703721fb426a8311116a3f3c8018565118e10e485c44d58eb6019c107886d00d2061c0c481831192135486d88b486231d6c0348067041e21b40c480cd0fda0c44465806d110a43244508495115d1356107886d0306232426a84e31142035442f43fb98b62284422818311921ffc1fd88a70dfa231c30e861f1176226c870c575213f0dd42cc48a783063bd446443fb830623242ff860507f52216107886d00d2019c0c480cd01b2427c442867f05991ffe107886d030623240348067094e1ffc45a84e30992217c45380d50886062479c84648fff083c436818311920c44465806900ce1ffc0c4818701aa06e4380885f09a243ca3ffc20f10da060c46487ff21b706f487147ff8eba1ffc253818311920c4486d88ca98b7083c436818311920c44465806900ce316c25384d50986137445a88a710be148c0de8f5b030e41ae3aa87f698b7060c46490f50a2a226c311861f1176231c2ba85f91b4d083e10788b50a26060c46486ff21ce41aa107d0e721c222bc0c188c90622232c034806d21921fac3eb90fd1142111410788bb0bfe316c37e88c70aea16641ba90b898b7060c46485ff0f4a1b1c453867b095216641ae8462841f083c28c8c5aa1fb439c28b90f5a1ea083c45d50f5830623241bc85ff21db11cc3408598841f187410788c6a1cf4384457818311920c44465806900da129c38090e7116a148486487ed0fd221143fb8553037243b445084c321e7229c7e48fc2a1db0c444658521094e01b403490c90fd21fdc2a987eb0fc2060c4648445218e43b426688a6a1db129c0c188c90622232c34e848b025a438a873c1831192438445787010622232c034806d039a132426a88a711421a7429490970fda21147e486e0a1c7139442f50e183062324344850d2175436e2a984cd0a46229a867c44d1ebd42fe2268472a1771c0436b420f83062324344820ea13f060c79d88c8a0d7073443ac5650822157a107c6fd0dad072e35586ca8307060c0e588a1041e22ec28a8c5a8307060c0e588a110ea129c10788bb08f60dcc62dc623113521d643a882d041e22ec18888cb0d261b0c2ea85dd118e316c45a90558e0610fc31d866098b721d418888cb039622843fb818320d6217c26d90e10372125445787c78a42154a24ac509089a11d20e5c875105a083c45d831111961a4c311889b03961b0c82a84950b1e22d43e388a68397083c45d861d118e188c44d806900da019c25384b5097212ac45a885f114e144480181cb18b606e443688af030e1f9c84b4495841e22ec43a882d0622232c34986c320aa22d4835885f00ca1774463843b0baa21040c184cf21da05741e6851d0a42125480d88aea0d7060c17c82fb21cd1f1e43a882d0622232c34986c30a46110c3e38462a0ab083c45d8875105a0c44465869321b5318e0e787070ac9316e1f1906a90eb1fa410788bb0622232c034806d0c46226c43a8fcf0a16433c45a4875841e22ec31288750c46226c85f87e9030601b4033909f115e415485d88a10e0a1b5c3478c6318b6221403f80d910d942ee10788bb0fd2188c44d81832175427e18888cb00d201b484b90c9114222d4346909ea17742ec1b98478a17f083c1fdc8bb0c3a231a107c1830622232c1fd882d10561f543f48ee1041e22d47e790bf113643d445790f3114215d487183e30882114c30988a70956104c23190fb86ba3c72879d0bb21e543d6034806d212e13cc450844121e543362268478a17f0fec41687e9041e22d47e7868b0c3e4332107d0fb06ba083c44d861f118e42762ba88978bf6166232fc2ad0599083e87d835d00da0fec41687e900d2060c87a88a1212e22bc10788750c42231c2ba8f1d07c6166432f8612841f01b41fd882d0fd201a40c190f51142425c457850b106a1fec3ea879d0eaa01ac107886d00fe43f484e90bf112d083e034806703120364442820f059d43ee03683fb105a1fa4034818321ea228484b88af096a20ac77087d50622232c231844121f6438c44d50fd8a1601fc0b781a0a1c7142c349857507c613f48718612a1f7187c46386270bf621d487cc57521ef08142cd50f58622232c034806d21764324457850906f211e2879c37f08f143c635c84a4a1db0c4446586930d86175436e90e58c5222426eac6b905dd224638287d9853a198a3e3c7d30faa3b843fb8dd50aa10fee87288b50622))) (q (q (ReplayFast.packedGroup 6 0x154c78a86c29787148c5e1528f85ee2cb2946c1c911911d663f48758a51705ec0d0528985ea2c7a943c45500454a1608e805aa5071a2c8585281908a1b7293fc6fb0dd549f635a849a9eff3dfc2ca527b83da077c2cd527988ae008a93bc5db22f549d6340867b093549ce1ba9150a4e315cc2f585c8a4df18ac2ed8f68a4db0bbc0608174a4d70d748a852698cde1192933ced71e66229a92cd259088a12d486052238df60cac9115265863a058c18c5263a18a49628e4c2050b41179e2f391c8a4c30a5c1028272a4bf1a6c31586dca4bb036406b88e4a4b71fa48b25259888a459292bc0230576495622b8686a4a7111484b8f3308c549462948bcea49f02e4178524d88ae047c878524b81563fba924cf310fe91e363c687eaa48f182433452258e0a4892922c4b508d147fe8ff815ea1771a2485d524381b2229a920c7db106a45ba91fc50b0dad48f62858f08a47710e42b0523993ee03645df52378ae617a42cd510b8c56442a91ac29b23d148ce1ba859ea4630bdc591522f8b5a3b8a90cc4af243148b625386cca45706e419d5229852e09ca913c5f70b99489614d833c82b3133c0328158a447106437852218d4e1bba90fc0bb020d4876257894ca4370c7c7de8fd50dbd486631585231dc5485e25a84a91575409625a84b712213f062898fc0a00b081c812481f8172401204ec09d103d41be0a1906ea32b114c6e94fff81563ffa888c053222142260529088a10f06d48434f7980523de28bcc1b1232945ae285916aa2531a348bc5029813e40a2838c443225141460d99070a0431c0c8104f9b813e414209dc13b1f354856053881a8a6306dc2984fa180aa3e82869c50f21a546f628c91bca16f1c1485b481380a2204a407c6ff101d1bb637d86eca28f1bfc8a3517f8dee45fa79bc6f51e6d484e0218212a423053c0e8520f8b6a1c52906c6090791482e034806b202d48262118550a2e307348b852078cfe3c42902c2b305d9480e06b912aa0ff130423946ed865a1bb202dc4cf0939000602d8001001a41fa845d08b043948061568318a3ff049c81d81608e2b422c38a51fd808e041a5a7c5dd0bb62d3a8fdc50f08e947e635086970d3a30aa67fc14119fd47de4c1894706c2255a8fac0d910d901ce0138072a3e7153c21651f183aa0a0c10c51ef889a13fa8f6c57f00453b8e3498ee30db947ae494891305ee264a8f4c7050ccd0f4e1a383ef07a5479e18d8330a3cb050c0508f9ca3c700dc2c88366a3c316041f08612a3bf077411451dd84a609b28edc1c90df60cfa251c65d0945379e02280809a0f341c09a8de6a3b312b425884b3176146662da9198a3af14640d151d58a2a11e28e9c44508c513e627c8174a3a306d424281108ba306cc2e851cf84d202028e6c59923971a0423c51c98ae616628e3c1d5043120461f688109f4b09f47d251c58caa3da28e1cd6707ea33f28cfc16f233d3fd6340867b094117461418ff48b9b174433d85cc9ee3009c7b851c18d261b728dfc3e30c2546f603f840aa3770d241e95113835a444a8dcc2c50b29422e009800521153c4e3538f12a36f03348dac1b902ad46ce18e886ca363142c85151af8d56456a8d6c44308c53f8e7f18290a357182c36751a98272342a8d3c13319fd3406685812f1a01378e0a1813f026a378a3a0c2210e82045a8d2c8450ff615428d1c6ad22b53c9628686d68e2f15cc2e745e1888617847928f228bc3035c45341f583aa1edc3de87171efa1fc40fa821d05ee17823b9c1350ee51c5638a821aa3431a0434281eea33f0acc18c519d8a1a068a8cdc1d523330a1410d4825904a1f3282cc6f720b1465e322857b0b913e1e0d48f868ddb1acc376519589d605aa8c9c051036a1cd28c8c1b3015e04bc838435986b21a1a8c7c14b02454636024838308de0f328c5c50b07b641da8c4c4c7230f10d42ad5053865a414a7e0c19f1f8242024e7d1872312237406b89cea313034c06c8952a30f242c4d680d5154d4616474807111a9460e49185d912413ca615381651e5146063f38186a2ff18f48bec6af0dd545ee34a86c2a2f3112c8bbc6b90d0d45d61e5840f079d45ce26c8f5ea2e3144c2b051258d660cb4892516f8d261b0a8b6c19f033a0104042516b87c610228a8c57322a145a635c849aa2cf1b4c1ee8406a2cb1484276516380fe09ba8b0c36d06fa008a807c017201d457e0228088a2bb1aa48adc7010d911b2e38084dd0d9536963808da4a2b3019412351578fa645563ef848aa2a7035489551518bd216628a7c29d0e0a19a2753c195209538e630286c89b4b13943654d9f9c7236941f78d9e9c730fcc1fa8e389c6b38d416b8ea6a29b1c0419f514b877611ca8a4c7010c161b220e5c4cd0395451e26481ca8e1f1c3c4095145839e0d028a1c4390ac9450677086dea27f19c43ed8462a27b1f6c338513b8a32101a89cc36108c544de26d8474a26b01942fb84cf07360f2a899c683059544c6032815ea25f143c25f90dca25b12dc7a0512b888612b423251298d4a043425680d509163c9423251278f221f72892c6fb0ddd448e14b9018a24308dc1a0511f8a4213ba7edc0271f3a3f6c40847198e32119288ec80d10853cee14b834089a31aac2688f3a8cd719ac336848883d707ac0f68686a2371fa488cc7f70aa5445e1a485b5071d44562da838ca227) (ReplayFast.packedGroup 6 0x4fd45f84eb388aa0d6a74fc6b926d53a6e8fc93e49b9f403412b4dc99b923acc6e7825f1d3d372674d825b04c2372274dcdc304ba3a6a8bbd3f908a645da814c04b0b3100c601890289a0f341c09f812f1a2d50360608120a8170d340115409815e0442a03c29b04e5501634282cca78f048c17853bba3f24f1a889c48522250bce7a882ab05e60baa97ac45701952ea69dd92f51751500e1789401818a1a1a92ac6b924a944ce899859aa7ff039401153fd855e0ac401153f9856a4fe29fdc11b02ad4fe615b8022a7ef063c0c88160a7eb148c5e453f38d72115c15b8686a7e3145c76d802301ce11d29f7c07f22754fb634282eca68f4d1c3615377a6ee25ac294895e92eb25d428f89688003015400040bd817a02fc34353eb856e0bb29f4c51908114f9e28684fca7cb1a545f153e38aea4f8612993df8c2a4f7620c8618a7b7144c84c53d98966255a9ebcbbf131e12b45f253d585ea263a9e9c12109414f46349869717cd4f3e86d819ca79b17642ee8adaa79705bc28153c98cfa3d7a9e3c69b17c12f1e2228443178d4f169cd82caa00713848015143898e450a9e1ca7103e62b827fdc707039a144c7fd53c18d3a4e9436e5311888e4c427e5c69d0a52111c7e586dca77f137c36353bd8a7a1bc2803c439200d4bde22292f6a77711142238ba0a7670bdc5644bcd92ee12cc5e65231a4622b22984c4af27654bc6978930914fd4bc617b92f0a56f4adc55353b996320bdc56053b78a462c329dac4bb12a54ece25d8960a76312bc5cd53af85ea261289bc0ef226d47b62be91eca0270dcc80953ad8afe08942e753ab82de0c62932c52924c94ea6259897ea74f0dbc23c53a59f8e122a337c66f09dd23be47782f9142d4e8e3e88768a4cb20b441587e91dc2499427753a181523fba9cfc2f9121d435e38290d6947f12bc25a8a3ea2ab455441548c78ff2231a9cec4c121b94e6e0fc820700454e6635b82270afa0e542e7539785ee2cea9cac2a10d3e20329c9c0cd21bf133c86f4f578d723d5a9c8c7051ddd4e3e17b8ab4a71b01941e5538b8dee18f48bf84110cc14e2625c84ab12bd4c46352810d26214e1e35282a10ce14e162239311a62213ba9c1c5d50f494e0634e84470a523f2c370407b80f6475a9bfc95705ea2c0a9bec2f512e94dee15086a51019226e44d86e08beb17d445d4f2d8d5613347964e398dfa38e29bcc5210a462f1a80ac52120294dde290852312b94886286816f266a155279bc6f51e6e107c910537586e64caa988d31109154d969b2934ea6e719a411b83c89eb33d6424f51578886455a9b8c6a509154dbe9888ed6a6db11541c9835a825b04b42a940ed855a03b295ec7f710824af27b3c2ad1ecd4dae22a8686a6d3148422282ad096a4d9c3f58843223e3d4c0b1831d24014d9e3eb8465019a0b329b2c7eb0fae474a9b1c3b904854af634e852325794d86291925ea6bf111c28f8f228b3b0df42ce535d86ea100a9adc4210a3a1542896c0d722591f6632087d8a6b30e6c1e647b1864a1ec41b3529f87364a7a9abc1c921854d5635b839b0b9d4d4e3589336a6a306e4861534f888a13ba9a6c0850341447e222911ea697082c2d04f858c06427a1cfcf85073d3c6e2088f1a85730ae418b53498a4617829a3c6930d321a5459b47599fb2147c3ac5345a68a2b1c28f8abca68b148c2908ab0a687243c17c8a82a683436c0ab533f86320ae615c82bb0045481e9039336a67b1bec195833ea5274a4c204533b8416167299cc67d266f1bec19586eea66b105c281531f85ee4c7a83fc44b0a2e41fa999c44b20fd47ae17d91eaa6630bec4a5532f89b246aa996c523095e46948e0532b8a2e03bc26d847a8bd71adc11385730bd6172a994c2f716394c9e17b8b20a64b148c2578ee2a64708b42e6532185ee2ca298fc2fb123d4c760b184f2a63717cc8ae5319894e3bf298bc76d07914c562918f5aa6270ca419f53118fc21faa95fc6f5257d4c3e3018598831b06340ba530d824212925e1c52117854c2e294852117a54c2617d8920a60f1a34982c51521614836032920ca60714a45e653018d060c5a97fc2f515ed4bf62bc81fb0b352e4e349869517254bee35a8686a5f3011c23c5265a4ca3d4a107c605041d4bde2238a3e9e2f3c5c8b752f588862f22979c36124a54a6e94d86c2a5e30be448552ef81ae119295ec6dd257a1542976c33306314bae1949205844e4812974c0a91f0d4b9e03283cca5cb01c40c552e3896a2c8a970c0d512254b7e33986750b914b7620c8660a5b71fc43de52d989ca46aa96bc5230db94b5635682eca5a70a843518712a5a30ca4967c705053a0cf27a3c6fd1e8d4b362fe8668a5971adc17846c98d5a1b22934d269058d4b2614e91e8a58f10f42b052c585ee287a71cc6ad1c714b0e1cd849a9e8f10ec7a352c18876198295fc6a70dd54af621086290cc14aee3028f12a573010c04452b785ee2bfa1acc1cf0abd0d5e1ab8358a56b1bf42fc8660a56712ac25a8bcca5630acc1948318a40b1adc90252af8bf6166a956c04301054aae206855aa553089c2e752a7840a09b2952c24720fa09ca951c40d0832199a77ac6fd0c0a3bd2950cc0b09522f6a94fc6b50b914a7634283188ef31a2c3bc529b905a1fa476b529992260be45435297910a3d6a94ac2fb130d4a4e206840aa523)) (q (ReplayFast.packedGroup 6 0x103430954f1883e53be20b8612a9db53b406684a700ca05840e794cd29965354544c68b0d1a2a244ec94d7096a18745cd54ed87520e8c06684a700ca05840e794cb0daa1a2c1cb8a89082a100ca6f54eba002017a1ffc3ff070553a606c8a9ca9cf1a2c344868f15ae03644f7540983665022a6bc6890d1e535aa64c68b0d1e532455a54df8c3a187c5b754db839e430aa6bcabb0d121a345d080d913c141662a19058a997129c03286092995533e36886610ce619dc77f841d09352eb6a6794d7094e17545a48bad276a537c25394c4a76b1b5436891898a7246225d6c5d5094e1a2c5d684b9276a43a4a6d89810bb6260a9dac4b9096a53942ec8976975b1754253868b0d1a534c8748bad0bb24ed45d54bad975a12ec4aa49d58d121a343478aad12b2034c4ea54e5896a12e44bc54df8d161a2434694df0d121a3ca6e9025159d538e4ea80d71365536ea6985dd0bb2536aa70c4b5097225eaa6fcbb7177e175c5de54dd8d161a24a6080d7131e175c4c254db89722622a6cc121003a08a25a4c6750ce619dc1cd8b490b91535e25385d5299e535603294d0a9a71a2c34694d30bb617745d954d38d161a345da85d9177553463398677072e126c20883cca99f129c06686890d1a1a3c3608abb1742035c06c896713c20194a66c1c902c1532e36884370cc210741e654c981b2276aa63c9610bba2592874c6d50da210fc87454c58ce61b4433b8397086e3bfc24d54c381ae263aa60c6890d1e262c06b8adc973b0e5c5a4c41f09352536346868f120a236406c894c93bb1a3434789dd156e03645ce4a898d121a3476e8be493b31a3434789d9156603645cc49c58d1a1a3c54489c501b22d224bad37712ea25fa7b7c0ab1edd4afe2bd86148deb18e437a92bf0cc13cde1958f36a0c31a3483054bf817a008aa5ec68d05e2500c8948122a9771bec1968ea4a9731bec14b94b786560cf2a5ac109211d52ce32185c8a96314541bf8472a4ab495401154afa24a107c37654ad883e105c84154ab809e014402a8d109a1706b40d28d0aa953112c35c811d0941529e34685090dad4afe20892bea94b14848e04f198d2e147c78c53a58d3a4e9437054a388861a747e1852309524e92a50c4d708f5527e283851302e9527628b945e807300e4042549ba25e143c25f804908e53c9e8d684431e4d526608e815ca92f145c23c54958daa06729f6c67d27d9524e2d6946ea923089c120548f8a2a11eaa46c23128f5522e6c48d811b1652260ea834510513ca62b48f289a2f04cc0a181451a2d521e0598110a90b0c5483241eb83d6095a709c1a91c25520e1a4838aa4570c7491551fb89a647eaa40c07111f551fe489832d11fd51f6153830aa34f04f40dc8de3234d51ee171833a8b2f165c37f4f6f84f63dbc7ff42bd8042007c15e83509fa7069c0998fd3021d51e613a8292a8ef242448285231225099e7e8826703dd51d60608122a8e700ec08254718556011c16648018b56466c3ba88010bbd07d62d681f5071551be849838b103b0034009881c8c631884318546d87c6423aa35c0b902494aae29a92ab09f920ee0e7853b10761572a34c11d02bd3f8e0518fe300b9519e28f8552a8cb0bec4ff54638096402c10946ff8096084a264c6ff099144ce10491328afb4ff401180e105990e762be839d0b9d490622184ab2482119207ac0f509b611da99ac681223b4cd427f502da23a1b8217fc2d323e240b417f5461844e1adc985841d0b95515611382ea93cf51544f3945313d13d8e3048f6293cf18744f382050c42267aa2fcedb08e551762fb8246a8b718a47b45459a54618ec30954578bee090aa2ad44113ce514c30e89e8a8a718247b2c7051ec951461049056a89f0a7438285fd1ec5513698d91a31db20902a25c1c90675502e025940aa8931fdc42085510ca21b729dfc6ff277d3cd679a84eea67f4cfc0608022a88f065c36b4fe9809e3fa2a22c0ab052210ac3e88786a3c70fbc8f1544386920e220f6c25703da184a813c1b5204d5106301909aa1f3180c87c543f8aea1852a1ec5750c06369aa1dc6390c2947be28491eea53b15ec850455582de4a7227bc67f0cfa05bc27b8554889302bc224848aa8730754414543787a2184aa1ac1651fb144de28b9136816f02dc0578464a8670a8c185522f8b6a48ba717c2d505a638baa0fc4db283d50c6341867b05e150be15187128e131c2402e542d8c16468aa15c4430e331c6436154298e0a0a6c3315427810609caa12c7d52359508e2728f4ca84342841299300a83f0de485f515186f245427ffc27b1ffd132635584c8a7d301fc9f453cb8a1a4f2a9ccc5f72731435e30490d6a027145480951718e0e45c285fc509217d463e05c918e849700841254f8d80a23e3245ac707116947c616991f0903709e439a8785103520a62da8829233150762a888850dc1132626486c6a837111c0b284ee9077104c41d54198b324bf48b0541785620b3279cc44501aa119479c8f54a82b019408e84cf02b94cee15b82b50ae64e648b0933b27f120f641e916ea82714847a454118c2a3bb42e95255a7f24952a07c11905e14fd633e867f019541de2869076a6834d040cd53e585d608ac2cd86830cf60bba9ddc22303dd4dae34993ba8b87170c3435081839a4202233c44508cd4c2e35b85cea01b01240824bf1a616) (q (ReplayFast.packedGroup 6 0x174e368833d065a0c7416282c30ba60bfc46b8f6f0c7e43a633a867320730e6c9544f6f85fe1a2c33a867313062644431886112f60e5c66785d925522622667ccc919ca3da441e8ccd8a4e3dba46bc68b0baa17dc31f898313222624349916f0ad220b4402882308be165231fc68b0c3a261c93789808ba71a2c346895311ae0bfe368924681bb050433986790ba618fc06e82c505fe133c6668333199e40e417690e90d160a741158227130632942ed8980a1d343a414e822b044e32948a1c5d9131143a62ee822b194940e617b868b12420a747c0c61d1249333e06e8ccd0d1205042e9863f05fe133c346895901b61a2c4c282c50cea19cc1998ccf124e0a7414b898f072e3e0459b85cf0242537400b881f19493e061158231194a327c64e8c390bae4222667c3330d12133c263897d0ce619e4a5782ed05de264c247822b0daa1a2433b8c9919461b6c2908ca712e6106427e4ccd858a19cc33c86890d1a04fc06b82fb05ea2c1419982ed046208ac61c4b499872327c63780a502273de40578f8102250bfe1628ca1046e534206ec63f0ba6050417f80dd19d62d24a678c758d161a3c39cd3cd15a6176c56a40dd85fe174c31f80dd099e31d4666868b0ce619e43478333053a0bbc39c4ccd8cea19cc33b839b0b9232ae20f84a498eb133c347849106664b3c63a8cab279a1774113934299571a2c3478ad525e2176c1138ad298eb1a2c33a86730cf21a3c2e782ed0e734f3497840dd8ba618fc67284cf098e037462783b9046e08c41d78cd1194a32cc66c834507121ef47be91f119550376014813f014a3de438e87210e721e5c0e8833302fa0bf466780dd05a20b54056812118f50bfe0a085d30c7e1a24347829d15c231d466686890d1e133c488813f189e0ccc11b8231199e329417f8cb2999b1a24345868f15ae1b5433a86730cee175c56e84cf073624442e785c9025e04fc1138231083e3134619940d083213fc61a8c4709d62b1263ac6890d161a3c56b86730cee33ac67086510bae33b456e841f2585310606a89a48c7f1a243478c4115761a3455081410ce619e431f8905027e035417c89a914f60ccc0e682ed0462139c625463f9882174c095863f029e055463a8ce518f6313c01480a51f3a1c6c39d940919570ccc6674c758d1e1a2455d868b156a177414e8ab88c7f1a3c3448abb0d162ad40a086d119d617742ec8ab9156e18fc3304c418d121a346208ba10ddf035c3774c418ba6050434586890d1a0bec620894d039a0a7427394c719d5310616281410d1a26ec19986730cf20bbc176814f04563282377c68912ce0724a6b45d38666174c37781411882053c63a82c50472328263acccd0ce619e43478c7514f608cc1764c7585a608cc6574c418ce619e434782ef18ea310453d4c758cf219cc17786ef0d121a344dd8b13188308cc59b49bb85ee2be406c81c913751bbe33986790d121a3c19986ef05de3104482896705ee246a620c12f027e08f461946ef824e048c339823327d5174e65582330ce619e40a0823d047231d419982ed052e1b4433b93b5075a0edc0e8817d21d2105c20c86ef094a503409080ad0ba600a409f805f0e361c743da87392072324c64e9115194d174e33c83190ce60bb462085d3186943a60e886730cf20bb406686d50cea19dc20190e929ee1292874c6d5281a048400b934c98eb33846578c4b194204fc63a4cab846608e411e81410256133c6708caf1896328463ac0a51fc21c6c7c791f10666333259bcb3719560b5c63a502598720f0c6504b3785aa0b4c63845d398a20a1c33a867318760b4c8128743232230cc2478491189a31142e986db0b6a2cda812c2d30f563df413f91c7187a442461c4bad814a028c6614a89815e044a22ec1d50439050622e81411512409406b94c5096a129c36a86d1175a461c4af4bad894e19cc33b88d3872e126a22ec141175a2a24469902501ae531425a84a70d16540422e895f12c243a47bfc61d12c9117625a80d708ba11842538f7f22861874a7c84a729ca43a44c451438d1653e44c04f7f8d163dfc4bb868b228643a44c14f7f8d263dfa8a1c6d50d161b4430e861f039a450c4a15501aa020504544902501ae531425a84a70d1625fc4c390e90c3a2642a80ca890282409406b94c52a0612d4345950112ca541630e8960aa0712d4253854321d2257aa80c68b0a7625dc30e897aa98b1a2c344898512ce53b425394c4a9ff2614a76c61d131d4096253868b0d121a3c81294ed15ae2b3c87494fd8c3a2b82a76c68f0d12409425c94ed120905060a094ff29fa2a2434586d10d1a254c30490110c4624eaa7fca890d1a05044ab868d0d1618744a954fd82822a2414e868b0d1a235c4a954fb839a157a4e5c2531195234e0a08a890d1a1a3c34589cf094e1a244698903204a242430e90e9121d234e5448bad1396234c06c868d0d1e1a2c4e784a70c3a255ca62c609298943a630490e891af18744ab48d38d1a1a3c34589cf094e1a2446b88e311a6118422e94f911be1a547bfc569058a0b0c7bf54f98bee2d22a76d3b51211272e346868f129a535c25c89cb01a62a82a65c61d177d2a262538065019a53340b094ed039e532c339867729f2105c24d8a88a9f3019425394ed29960334a668161039e19d433986771512126ca7bc41f0c2553d633a94f38826) (ReplayFast.packedGroup 6 0x19cc33c868d0d1e08dc11c822b189e0a5c09d8961139e4bc40d1949505da0bc41948043010a074e8c58f74827719d433985dd0bb23f141354113822602c417b82c50002074c11c828a822700a402b80b105ee0b1400081411906328464f813b0142479463e81130e4251d4247876519460a662a681ab03890a2e01486730cf2323c652813b23ca08ac640871b19661cec7c787c3151232e463d826503be503485c82ec83a702c417b80010d161a3434785d503a6273c4a685d30bba1764874826ba18626220e9c02900ae02c417b82c5000203340be949503a608ac6418b4920de50341718c9883a7000406686d5034605f42ea802900ae02c417b81410d161a3c121826b242600740e981df00be1c6c39d8f8f15120a2c6428caf18e201647ee81ab19610a2e3e18219190e025402c40b18002033436a868b0d121a3c0588911130a0b144d481a3031e0a641458c9e85330004058868f0d122444162818f0d12259c0a080cd0d1e1a2448889a90daa068c34589850c4a23ec14c88c904d6196c65084c713750a2e135862511f5063e00080dd8da20d02058c0010da204bc09f813d18da30dc05882c52242320a058c141191a30dc066868b0da21a24346868f15762b5c55680d5136652541e183b9281a323c64490e90b220d84a608c83153a175c11b901115c100060a086890d1a1a3c06e800101621bbc43c88890cb60d945568911025e04fc06a89b3031e33841e18c48831f1a2434781cd159e109c211863f0d121a3c54e86d50cee0eb41e183b7187e30cc6228c43237a102c2478345141e063c626828b186a13fc4108ac486cb050400080b110f2222432d868b0d120d9467083c3189204fc4eac61d13090d9600088891352073406e814101621bbc43c865b0d1218fc1d683c3076e0d944ea83dd1375275609f8c3f138b195420c8c5086cb000443c88890cb61b543448403137604fc6218c4706ca31124ddc97d0846252231fc6730cee331432a863e93531a244ea80d701b2238a444c87900021a2434689a911122efc06c81c913ed222637784cf028203743778ce1198a19544448cec93531a24345868f11af53f456b4889883e1074088487981ba0bfa377c0dd0cea1b44a2c868900021a2c5ed86598c3a2f92058c0010d121a3434780b117421bbc55d40b18da2037433480b10cb2199e26794d48cb3199c00080dd0d161a24346868f0cb619646618c3f005204fc488898512b2175ca6e9089073632fa333c00101ba05043338ce11986133c32c865a8ccf019400080dd0282196c32e86511996331400080dd0daa0ebc1dc8cbf0832100c6608cbd06cb1a243478035068a0e243db876b07de2a744a480d706c9196e344868d0d1e2b84a618bbe8163000406e814119d6332467284cf098e196c1d783b919b233441a2838903a21edc3de817d0e961c9c3c2803118be063c6408fff016233cc20f8cef036210640b484eb19bd196e36886690d161a24627813f29fd044e61c811318dd174e346868f0ba60bec6208a788ba71a34347828d91fe246406c88d482ab0f7430941118ce619dc7e6400181ba19cc33c86d10d1a174c0e4828d099e053c00085d50cd202bc4dd8ee713ba534c2ec94c8815f1a2c3478ab50bba2ae2000c5d3051a05540a7812b01ba00046648ce518f6313c05580af1ef21c6c391873b0f0a04447ff81b519e6107c677400181ba0bfc2e981cf03920a3426789d902aa053c09586d1067a0c740dc81410ce619e434683ad076e17dc4ee917b105a20d43ce87fb0cb60b144dd832905e2271411783092866325c64f8c9d18de30e413a81ad0156000232dc31d0daa19cc368868f157249bc2a98557157a147421186eb11ae2a42146c5d301ba05046708cc5051a02ac339867700ca312c7bc87230f0a3ffc31fcb9d19d90a362e980dd0da20cf40a08cc519c202ac1468141198a338434782ff0cb62ae2146c141019a1a3417b89bb00ca0ca41968c4b02ba3de47fe871b0e4632bc7c7878504ee1f0c10c828d196e074c12c82568ba703740a0868b0c7e199c17b85d312c20bfc7bf45d38d161a3c2e98a8725e1199e31f80dd02821a3c482866711fe174e9da85d28ccf0b44444463f8282037431f8cc519c21b4419e831d0d161a3c097813f05f60be463b8c4b0cce2ad453d82ff065a2ae455e85dd2389199e33986d10cee199c24d83b1073619a463a8cea8ccf331467086d10d1e107c24b8ced0cce335432a8fff15061e0c1718fa9222a32ba31fc0dd02821a24346868f0c7e139c2ac9171129a0bec55080d5135118fe345868f0c7e4bc443c888905ee2a1e17f8f8091131a3c34592f105fe220e30e890e90f3131c368833d063a19cc347813f05f60be443d887914fa0bfc54185dd11062a1c443c5430c8e1baa441c883199d18fe26386d1067a0c7419685d3027e0bec263868f05fe18fc5668ae3110e222466690e918ea333a666c5d507863da441e8c49199a30fa31fc4c70daa1a2c346868f0c7e2b645578ad10bba3dbc1db83c31886312461f83610caa2a7c46b8c509edf1b543478cc919ca313c211865507722a7c67988d78832100a31fc4c70d1e49bc44190e90c7e2b2a441c5d507863da46248655187d18fe17f868f21d231d40c18883199d174e368833d05a20c7433a86730d1e174ca3f82ff121e49bc48685f72071))))) (q (q (q (ReplayFast.packedGroup 6 0x1efc1d58d8b068a378a400cd7f0276200200ac3b11b1600546c38e23194208d46c08c811b2e08ec6bf83bb05a6471c6c48775068a1efc7028388802b179411e823b1b0235fc0ea80151b0a09dc8e387750f7e32046cb8e05207a0eec6c445e5845a08c411a8d7f1b0a36542f28d8b1fb6104c6c787cb8f9634046474fdb9b2e35342d486531b1e10441df840d1b2636446c686c108fe510c96d85e299ab104c6cb865319a917962078d8f083a365c328841b1b260ccc6c280ab1f5a1b042a4842d0f9a1ff42f2822d074a04ea7d6c3af1b211d062d685ab1b1600de20e8d96802b35fc1688d8100a60b5c6bc9079203a05341208d7b015a049c1dd8fad00d211f46c48d8b006e0d1482f80148013002400587409fab19549254fcd9af20b8c6c34fb3818650027c0c3a11b2104c60958131024235e2773c47d090a3b9a7bfc1b5036206ac6bc8d7b1afa41e42928cf4999b0b441718ccd1af13de61c590011fd53dbe1a890e69bc70e2c2d68de282a3069c0d28d791af6054424794748f9302a402a806d047a361465087c90f9a3e2c0d581a7034a364c6bc8d7b01823dbc8f98f759b2205447ee4f6f8caa38be20f8d9693770b8c6c047c999423ea4a21847d0ede1f240d481a7034a361c6bc8d7b21b60b441718d81238e08ec6bf47c99942015403680a91eda1f241e180a91b2226ec81f4ca184ee38ba4ddc3bb2205149602a8d85015600ac02e871b0f6a3e3c2928d8104ee075465082191b2e0b4420f84191b2636348489443036a06c423e8d7921b635ea292cd85015600ac02e87250fa21c6c3da85250b461c7c6cb841f0832364c6c6806d288611f4242847f1af236440a794d928ea0b8c6bd8d87035e26ea292c0ab1f46363420c8d970caa14942164eff80564232773c1291af138d620c8d8c801f003c10c4e2f846a3602640cc8107760d146c44e23847a3612702c41f1b2611fc1e18d908f970d146a681f51b0a02ac32e84191b1a25343e591e29bfb029402e4ccf999e0e2a0facd011b220ee46c48345046e35fc09d803703ea378e1188d809a9b34046c883b91b120d146cb8c8d0ca2361411b8cd49a0334041a48d8d083234041a48d8d1b2e16a46a6838d08fe32226a6c6510b523532680cd011b2e16a487186511a9b1ef43f890669a0334041c4847f1a67107c6c94d019f521f343de8f7d083e364c2a48ceb1b0a08dc6bf82311b0247c4676c3331b0d33ae055865d085933861e18d94991f36441dc8d888a4b3fc47d1838d191e36342928c8899ab16a409d90e3199f4b6c2ef4ccd82663e4a665c06d198b10346c64cb799661e0c7ff4cb38b6a3ea43b78caf8716004c8cc4ca18156326e142920e812f01b404b4c8f869236341a28d89000e003413d80ab00aa1cdc3e88c8901561954216827b0a9236441dc8fe919e932367ff85a904f6195405587830efe1e1c7d487c10fa2438c1c68633085a0d242918d8d1913105c6c9471f9b0a09ec32a80ab0e3e36548118c878f7a1c8c7fb90e28e3f09ec055920f1b0219541178d7f00561c7c02e4c81846a08ec6c094391afd31f62078d8e98f7029432a904d1fd531de1658f4f008e0402638c8f718db189c4a14c558c4a28f63118a3c9883188c4764c35897212ec5d54b9d899e44c25cdcb9b1a6604d47114b9b828e46a25a5c0a11f652d268c1892695231f0c4ad4a89a7f23752543c6b9093d277628c840293b3440c6fe49d193a238141fa8d8e93a30fe41f78d8c937709e47f44825814a20944a649b580960e0a1ffc0991fb50116022868b0d1a0ffa4d4c049020d0ffe1a683fe929b0fbc21548df8d161a3400c900a8e571cac2154889814a3f847c18c9a90f338bc71a482191be274406b89ae8f87497497089b48e1329f450e81f316451bbe22290c109d91b7e06381728cb7217c8e946599bc6469c680463f9a9a3b646a245d380ca063a2c8c3750b4115e606c818a884f110c255846486cb111406a84648517013c384426b8dee4b020e9c67f0d0617220c7c227048904fe22384ee827b16b46b2413b9afe16446c441138d5e15eca5940b181c6046c262815c815f14541bf91cb18a901661ed853509f900ce2bc81ff18a9000606680010066016486f868b0d1a2e6c861861d173d01660008033015e02c417b93930d16430c02c8b0d0c3a2c4202cc18f052e00cc00080af01b24e4c02c899d0c4a532202cc6d100020cfc1968329031e0a5c01990c3063a050405782c5016203649c980db02560334345949502c6044c09d8c8300b2327a09dc68b0cea08e4a30861d17ba49bc5eb411397b2189452840598d16016435f86510bba2f745a586df1faa50ca02cc68b194a08f461c8059035620f430e8bdc816300cc000868b0d124e4c5ed90c30cb102be0198065000200cc066868b0d1e05842678ab52186187455c40338002050436880b1022604bc09f813d05f632346368c3701ba0f0c11b8c8f190600cc09d848f1dfe02ba09dc23719060f0c64786d50da21a24346856109ce12441dc8c8b191216441a281f504623212089c0010da20d0434781130d16242c00090c31105044e0588001028219d433982c5022604ec8128ca118723294118829703a617742ec826b075e173a0e9c231019a1b5434586730cf21a343478961139e4bc40d1949505da0bc419481d3007104ee06686d50d16) (ReplayFast.packedGroup 6 0x13ac3a787b302d214b40be8547037e48446be43d3a22e2034298427f9b2e03046bd8069006e06bc11e8d8100a61cdc3e287350fe609fc6c985c10b6a16ac6c58d95082a0ea46c683a31b1e13ac1e98d888b831b6c01b863484ff08f46c08053018235ec0348037035e3e2c7d487351efa106c6c585b505a6088681b8220847b08f411385c11b1608f41718d87023e0ba40608d7b018a09fc1a28d8f081a104c2088d8d0a0a365c6c986f309d61b6c5e58bff08fe16a46c883bd1b2909fe2e08d8b00aa03046bd823d05c6361c0d780c3018a314c174868705a201a401b87331b2e1cd43d5827f0c1a360a399c055035e01a401b87350f56170c6c781af006e10447ef8d928b87121c67a871f04661c442d48d948b8303046bd823d05c6361c0d780c505d20b440348037083a10546cb8d8d081e106c6c78d930a0a1bcc1a284eb0db622cc399423d818a030c00e8c53045208f46c582798b82171c343423d98a60314061801d045216fc6cb85a3018235ec01b8385014e33d413c823d0362364c20b84111b1a363c640871e84f30d146c7840d082236346c9834909d60e2c3db872d07ad08f662985bf014e33d42d180690e21029e6cb8055070a01a400a823d046a35f46c28d95034a029c39a80b58f0a04ea01bc0371b2e00743a880b50c8a08a205ac2b705a200dc6cb8751012a023c0568c530b86361413a82791b06361c30682e305ca1a1c6bc80c91af6338467a8015046a08b46be8d95026602d2670c13519c1170e1158231046635fc67a8d950bca1f3c6c74037806e362c3a8808f003a18a4143827b1b0e36142e18d8d069232041718d79046208cc67a8d95026a16a47bc4c819b1608a411585a3047a35fc77f8cf48b8709ec6c28629006e362c3a8801d0b8608a4115823d046635fc67a8d950f9e1dc63b88d8e8b870a046c1861104f636141438d870ea2023c62982d1056e0b8c17286871af203246bd822b046235fc67a802b026a3bca01bc037021f10546c640378ea2025404780ad0b860b4401b8d8705c632046bc841d1b2e0a0413d8d831b0a44246bf823119ea04d40158f77021d00de143803699030c142e182d10ea2025405682e31af2320467a80151afa04cc087873d0e96107420d8d971b260a048bc8d83062a35ea640cc7d012a170c3a882e31af20b440568135021e3c14390865f07a200dc00b801d0c520a0472f8d8304a63e741098c808b870f443a8801d045243f48414117822e3c1ca2145bf8b7e170a3a8cd811fee363c13e8d8304ee36141418d87050a365c04780ad18a6107c6c98ff90ea20cc419982d1056e35f4306854d28060b9c7e98d788ea30a146cb84191b1a10746c58349083e364c13e8d830506361c0568305062a35ec27591790ea21f141eb4ff9850a191c6cb4ff7850a3fb62098d969fbb1bac33d86129fb7051c6c84f838832365a6e6c549068a051c7c187250fa210546e647ad83563fb2293c5ab050a086c3ba87d10f5a149a4ddc05100a626ec6bc4ce199c2043a2f2c2330bca36527cec3451f3938d60158e23845635fa702c2871f15378e2da838a9b9b0d1421089d1085135361a28d811b1607548cc87750fa200546be948b23e619441dd8d949a031dd47c787bf0e360e2c003805e847b08f411885cc994336543b88d7e904f209c1198d80904f16d47174799882e36321a2c0a501520d123a1c3a91b1518ce05380a3068b35f400a8cf4827709ec31940b59afe3e4c3a18799104e36441d783bf0772362c6c78d8902760d1405a8ca099c33c143908fea99ab08bc6bf4ca18cba333a640c02b1afd20363d987ba901704d46bc4801846a08c46ca8d8504f6194c0539023232518ce32982928a4f0a1420d840f082a18cc6c98d8f1b1a029404b852708590e362d494eb07191f3e047840f082610346c58d971b1a16a41188cf504563bfc6bf47cb8b5a422a3b8c02b1bfa1c943e887230fe202942f28d970ca216a421586230bbd17960158dfd0e4a1f4405284191b1a195c7fc4299814a0a62292c421046a08cc1178cf51b9a35fc015841d1b1637f439087650a4a107c6be8d930533050c14c458b868e0f5227cc2331b09121e11882351b0a32346ca40b5816a365c2d48ce0816b121c6c08801090e360400a8d7d016a1f3c20f82351b2636542a68cea890f00546be84870b6a16b46cb8d950f9238d2243c1d5043a02d43b84115a906363205ac0151afa02a409981a71e0a1d9408a810f1f2607042428487090602b400880b521ea05f46c984f9031236343ab87c9101a36542d3858b0cae333a0fac2d51af1005640581f50bca362c00a8d95045a35fc3e58d8f046236146c4834519a922762088d928bcb07d42f28801846236122f2c01503ea107440585e51b0e36546cb865304f20a246c4841b081e10546c98d8f0cca363420289d1036e01b444e8fd483eb32046c881f5075e362a0facc811b220ee46c488011b0200546ca85ad068a0e2c7d487cd082610646c78d8d03ea3614055865d129932064008c81191f104c6c74c81900200546ca8d01083a362a400c80110170ee46c880151b2a0ed41d28d8f1a02362a400c0151b2a36046cb85ab1902323c6c88801046e361436085e310161f048194c8f802a36541df83af1b1e35346c54c819b1200546ca8d810b5619443298d8f1b0a08dc6bf919b0eea)) (q (ReplayFast.packedGroup 6 0x8861718fdf1b0d086e0508d7d0c6636141a28d8f011e104c2078411018e365c6c58d930f7a16a47be8219071a0014015821b1afe08ac6c04219801211f423f8123029e36420b5c3451b1e22744058d79068a363c2078d8b018e1eec3df8f050e4a4744001805e818f0d146c784131b2e103c6c5840d21c60d246c640a7868a363c04784130822103c2068d971b26362c6c686db0b520d2487187bd0fe618d2028c777014e01446c140a789f2079403682890c66029c1178ed905c626ec6bc8f6d035a35ec13990b8814f1ed42d185bd2906362a028c4f903ae335201bc1ab212100260048d93014e05ac6c5823d1af2031c6c080091b2600dc02881a71afa005420f8cf5241e365a028c23d1af2031c6c082d70012364c0288e2e83eb08641e18cf480a3031c6c0816b1b1608f46bc8051006e16d40fa8f8b1f521dbc11040c78012364c71780c704f233d40b58d8b0e3e08ac1198ca084f305ac2438d8a83eb00246c980c980da1e62063c00904fd029e1a284111b1d00260538d7b0192031c0b58d8b047a35e400e8c53090a00246c0827905a208a42df8d9703ea18cc6c2822b046608c46bf8d9519ea00ac09a838c83eb029c6bd851d03ea09e4168801d001236041148c530192031c2df838f1b0601ac6cb85a3047a35e40da816b1b16014401b87370b861efc6c78fa119890e3e84a86fb22f909e60048d8103ea08f46bc81b502d6362c24280a71af603240638037015a007462990270e8a1efc13c8f9100d601b40068d831b1a0e3c2d182290c220b94343427982d609e46c541f5801236040b58d8b1b0e07d41e98279868a18cc6c78d850826365c13c85a9090308cc6ca43d39b0e05ac6c580ad047a35e40fa90270e8a1efc0048d81036a12140538d7b018e00dc00e8f91001a0e3c2d185c10452365c1778dd50d661b6c45540098de605ac6c583d31b2e16d411e8d79036a121401b80ad04f200247c843d38902361411e8d79036a05ac6c58485006e02b41e985c11f2214c416d85c799da35f2298c3d3047a35e40da816b1b16121401b80ad0b8d120611e8d79036a05ac6c58485006e02b4319853119ea00546be84811b2e17042e3c1330e611706035806d1b06183c6c644818c6608f46bc81b502d6362c24280370b6a1202298c633047a35e401b81b50ee51206849881d071d029e0538d9707a6029c6cb823d1af206b4034816b1b16014401b8419083e1cdc6c68d930f7e0d242428388814f05ac6c580a71b0216d411e8d7909020b5c13c4481847a35e40538d8105ae05ac6c5823d1af206b401b806900a21cdc3df87351efa029c6c085b5044109e60b58d8b047a35e405683451b1e10442068d93210e3632053c16b1b1608f46bc80ad003a029c13c83450c66363c6c28413082208a42068d971b260b441198d8d1b2a16a4843427984f2365c034823d1af206b401b8051014e3ee4782816b1b1602b400e822905a2170c813827f913a363a13cc069047a35e40d6803700a2029c7dc8f0502d6362c056801d04520b4413f40a782c614c411e8d79035a01a40b58d8b00a200dc2408279014e08bc67a8f6d1afe1c6c09a8fe08903323c2408d8502c614c411e8d79035a01a40b58d8b00a200dc2e187351b2e1e142dd8d950cba0a4a240c1630a6208f46bc81ad00d205ac6c580370902363c11585c3046235fc6cb85e519e912060b184810a6201a40b58d8b047a35e401b84110826364c13c911307820ccc32c453182d608f431983d31b0a08cc13c448189023654298863309f114c611e8d791b0e07d40b58d8b035a00dc03480ad1f221214a568d928903361c11e816b02c6175413c83d31af206b40348d8b00a200dc0568fb91e0a07d413fd0271a6509e69fa81d30b921a04065416b890205ac0fa8d8682d708f46bc805118a614c42e08d8104f235ec0d6803700d21d3c397874b0b8a171c24082d1015a1ccc182827f02d51d3e1a28c7c8e670cc420d927e84f3031c06482788de708f416b8d788b8308f46bc82d7090114c624082d1047a35e400e822905ae3602240c23d1af2014401b80ad08361054207841d1b2636346c78d97036a01b41a287371f221f442408d9107420eb46c48d950ca225321ebc3a31b29086610c805c868f421410cc005043107d611e81f484ff106c20a8d9309d6363211ec34704fe361c11e80c1018a0d141e98d8f0822103428283d719ea028c0508d850a5b0ccc6be43d79af60d146c7840d1b1a10446c984eb081e365c00a819b07ae0f042e643d7802a35f46c083451b1e103c6c585b513ca06fc21a8bec868f08f46c080c11af600dc1a381b1034a364c6be841f083600546cb8d8b241e33d21a3c23d1b02014c0608d7b00d200dc39a8f8b0e6e3df47d487c50a5a365c1a384151b1616d46574347818235ec0348037047a360402987370f8a14b46c68d9700d200dc02987370f8a3e2c7da8fa9068e13ac6c9841b1b1616d4a41434787ae0d241a38d8b1b120e941d08cf51fb63faa296c41d083e10646c58d930a5a363213fc23d1b02014c0608d7b00d200dc0d7827f07a6107420f84190e6e362c6c98d8d0f8a14b6275881887a70d14647427f818235ec0d7823d1b0200dc0568d9704fe0d146c7840f082210346c58d931b1a16d436d84eb07a611fc6c8852d102e18d2296c3451b1e10446c9840d1b1a) (ReplayFast.packedGroup 6 0x10746c98d97035606d46be8d79016a000c3dc8d910a9231ea001c097004a362c20d8d93036a000c6bc40b5812e00946c5841b1b2606d46bc801519ea00240958147024612446c8400380a2363c0128d8b0006360402e8633002a33d424884971b22364c2a48415026e36343e6842904f2440a04bc0251b1601740018d8104ee005467a8633009e025c0878f8a812f005467a805d000636040288d8f1f6a025c6c480251b160e8409b4097805a37f2028c025081e362a012c0031b0200946c7805100ba09dc00a8cf50c661c52028c5b51fd900961c2805d03ea000e0018d8f081a363402880251b1501460018c7c804b000c6c7889d00da000c6c7805d0c66005467a80251b2a104c6cb827b00a23fa40158cd480a3005467a800905c206dc0da8d871af20144090871b1061009602e8633002a33d42098d97016a321a001c05d0c660a2400a8cf5009e025c6ca865d019200946c58c8d1b2e09d420f84190452364c6c682d105c201b40018d7905c6206c6c34003890a045ca218003018d03266ca80c90732362a064c05d191a19146cb4097812e362c02e8289002a33d438f85251b2d025e02e8633002a33d4117841b1afe364c015841d1b2e195409883ad1b21017602e8d8f1b0a032404b40a7805637f202ecd85012e01741d48d94812f01740538d8b1b2a005467a8239046635fc6c0802b012e365c8cd87751f1e1efc38d91e51afa37f46c78411081a364c6c68fa1222e08646bc4097802a33d401580090826107c6c78d93068a422477382d1012d029e08a80a71b15045663e80c980ba04546ca40a780ba029c6c080c91b1e005467a8d95047235fc01588271bfa364c38d87211f1e1d948f882990b8d04c62a4904d1bf9045620d8d93074636241d68d91002a373467a40c99b2a104c6cb85b50e85029e240805d802a33d402e80a71b0208ac6bf80c91b1616a46cb84130ee1032600a811519e9029e3a0805c812f1174015883680bb01746cb80a7012e3602053c0a700ba365c00a8cf500120e646c581311b1e103420887cf1b1a364c1a490e30f7e1c9409d822b1afe00ac064805f02d604ac090413b802a33d41a490e30f761ea403682d105c21c44110816a82630d140648e22818f1efc3928dfc814f005467a80c71b0208ac6bf80a70192362c08ac40f04fe363a053c01519ea05ac10d812b29b20b8c0538d868193005467a802b211a36342068770818f01746cb8097850a005467a80c70e2a362c207841b082a363c6c98d8d0ca2025c29381b1036e07646bd8d871b060c5488481d51afd031e00a8cf5001205ac063821b0f7a04ac7be821f0241017600a8cf50826363c20c8d8d083a362c7d187bf0e4a1ef47be8fa900da107c6c983450192360402e80151c6a33d2064c01519ea002488887cb1fd6361c16881310a59005600a83451b1e0eac6c580c91b0a08dc6bf82311b0205146ca8015068a363c2098d970b56466c3ba87bf081a045200ac0c91b0a08dc6bf82311b0207540a28d95002a35f4004813b012a3fdc142828304fa363c6cb8d871b06107420c841f0e82362c6c68d93069215341c587bb0f7a1ecc7be821d05a23b9c297852b0db213ac84a8d7a827705146ca80c91b0a08c46c080151afa04ec6cb841d083e362c6c985ad035651ba09dc1451b2a03246c282311b02014c11b8d7f002a35f42d5919b0ede04ec7c581ab1b2610440a8841b1b1e35346c8413b9b2a36042d5862900da060c6c684150b9903260648d8f0756362c0648d8f00aa18cc0a28d95002a35f466584131b2e194c13d82930efe3db40d5889c819300546be80c91b0208d46bc81a7026604ec1a38d8a827705146ca865d0c6600546be8389038a1d8c3b3873f0f0a51e490a82950276360c6c382591b2e079477290b9199a35ea1c4c0151afa153c7d64347802a35f411a8d790266069c31981451b2a32346cb83470a9a34ca1a3c1c5274633aa11ac0151afa03246c081451b2a1974004823500ca04841718d87068e4852064c1451b2a197413b80c91af208d414983478f0e1f4467542938c660a4a064c2770c6605146ca80151afa069c06494931b150326064810f002a35f40d381451b2a18cc13b80530945043e036810e819300546be854d1b26032400a8d7d034e09dc02981451b2a19743198f72828b00546be83b10782362c6c787c91b1a05146be81ab191105160a283b11b1508d600a8d7d001215342a78f751b2505161e180151afa1f246c683451b22153c0a28235038a36043b18cb31f0507d66c58d8104ee01541a28009196e365c20c841f1b1a364c0368349068e51bc39a8f6d1f1616b47be871b1f5236541c48ee708fe0b440fa8d90868f00240d581b51afa35e400a821919ea510c3de87bf1efa1c947dd8fea84eb0a246cb84191b1a107c6c9806d00aa0d140ee81e51afe360c13a83470e6a1df40eb434785c23dfa012cd850cba18cc01281dd03ca35fc3c08d82804b10546c6806d0836364c20e8d970c66002411482e1004a33d400a8d7d100252346bc42e1836a06dc7e64025809e01b413d8fd51fd2440c012834b004509fe20d8d93068a08ac6bf802b083a10546cb8d8d04663654328805d104a1c946c487d1085a15247c041e783ce0b84114413784ee18cc0048fb50ede3fac1a3812b026e0b44090427999d60f5a11ec5750b3d))) (q (q (ReplayFast.packedGroup 6 0x149c71a8da29cb71b4c1a04e3587f238fa717c0bf23f9389637c84130ab5388e20d83c68d9318043644e199dba30545f284a9177d384e76c823e9c2330245ec8523184537f63118c209a3f0bec56a4d0b8c46260a684cd0b1a3e069c68441af835e06b40d381b31ca106be6fe81a5035e386a6fece131c21379e6f38e29034a38626f3c1ad034e396a6eac25304dd374610082ce9b9f12ac9ec4dcd80d23bda01bc0a9006e3f9a6e5c3130dbd371604c920e9b4f2b442948ab29b2f4c0c60645838b02160c5434d959e3a4d6c80d4d938d1a3aaa6c8c32b062d363e01d94be8337037c0cd4d8d85c608a26c5c453093d3626534861d14e1361e13c88e101b2243a6c2cd851b0e249c255891a9b0f12b425c8b129b0b246457c84b31609360e76886531d7136066158c2d0bae30926bfca23141e0bd447d4015802a066a6bec4071bce100a6bdcd7b1716189c5344d7b8c4a188c51d4d798c1240826acc2510b064eea6abc065078d353622880fe98a711446294d3586e61792699c4db02d5346626d90ce9a2f1a6c29086e09a0f449c7a04cff837a12dc79c4cf58f3e1e843eb875b0fda3d040c2854b269d323e647882c99db133ca344ceb896a3d025cec11d173933862f8938a99ab096c4d54aaf8a4214ba548c3d10c2d275e30f861d17191f0e3e18a9113ae034c5574ccd823e032a665cb470c462d42662c61d0c3e2d1265bc165088a3cd4a3e452f82ca14ba657c0d90ddd32860fb82030045096e12d894f01b2241a1fdc44b07f5323e3ea8f40991b06e40c24c899912538c06a80d3155932264ac88e301b2244213ac275131d321e30e8a9a990315d463ec60121ed31ee2cf83a30b35314e03e80fe9833250c30e8946980741f411f4bd3a24e0b1a5e5cad5251e30825e2d28f15a9030e0618128973705cc2814b99888e14a42444b79863e3f0a5a5c31f1e912aa65f88c04950f038c079802289471ad4251438f856e0e3a4f2c69d25ad27362fb90e89377069c5a548d38a0e4aaa2c5c3ef0b151eee26d87ba8efb1c1c3be48b58e0a529a459c515274d016628380588b2f15d498741e383c6165a457c29b04d922ae26294a8873b1ad41ce489d8db24daa412c6bd1049170637c85c089eb142427a483783260102418c44b2935209e15b940289af135c45a481f802e207a412c6931d3520862889006903b142c78d47d98dee1f6240dc0471e95206607f8103009242fa3b7c1ad290d0ba61748352801f1cfc3b7800f20d9205e07c80e723d92036288843926b9202e2f991a28f6315a42b787b090031ac446947f38df642ba3e7c31f24dd1f2e28e9290871350a420983888f931ac482c47c5852e0cea3ddc0f306f611da3dcc5ff235d1ece305880e8f571c1c28988ae871b180c1c647a986d611ca3ccd1550d851e1e2898f2a8f03180c8e4477f840a180c2c8477d8a2653ea1cfc39f07f51dde30490548eeb1c0c28892c68ee71a7422184890fc64a023b8c297254d1d9e76c83168ea30364234418581b206123a7c2f716651d36033804f01323dc2183d0510e9a0c1a078c57d01e23d3a0d5c1ab035220f23a2c5410c8e1d0e3a186d31fb91d0e28084fd267241923a0c5410e6f191c93f47358c86420a399c5750e630dd444b472f8a2a11ca1cfc55b073e157a38fc4a101724f4a38ac2a3058d1c4689e88a68de708a411f44ed9eaa41aca3343f1888e0fc41fb84ed1e6646b2376c03902ad09f6196827c8db714847ad466f86520acc86a4531865614c499b46598df652da31ac2a7104518ce098868128d904ee254813a8bcb11341f194b508f1171e2ba8131047a45ac2e1c043239d1706357853d0b7f1924375459d950e45a408f91048a631bec856452f9ea614b6420879d0fd219bc185452b9ab20fcc6ab45279b3e38da292c8210a4a035406c890c8a4b25540698aa889f318e437644ef817e4a1a1face8d07ea36ea020c041010513ae369829d2599128e2678fe489232dec3138a5c890f154c92484ec8903148488d84ee88ff2fc460c445d80ca5172216c02104ad0f5e2d4848884e3094c13843d3a93e3eda1d4c4cf27190e3e19492b101820bba1c6d41925fa42948b0934a87131c1414d8668868f0e048ea43458ae617a42ce43278da6102a170d47120ad0a4e1cd8289844e489a01ec047007a057213fc39b0e2d09f61558fbf20ad006e00f801b01fd09e613c80d501ae26c213cc9d301a62aaa12dc25b139a034c551425b81aa035c4d54221a3b2088425c84bb173101460288dd11b8a096c6e5427593ee034c5704221a3b208845e9423588723be2110d1d9096e2e8210fcd1b0ca2347210ecb790c462fd210dc51f17cd08665e2852317d907d65f79379180507560ea897d12b212a44b341d583aa4e244a841d5896a48720e2c1c51c4a04d469a41c5828604cc68c41b793220bec57141b58e02468c96a8233067906c668b8b9a831b112ca58416b86e6523a0a8c67b1b4d051e2239264828b09548b090488277110c89c4139a79e055a09bc2530c3104c61f18618822f1b4c0408408822b373c32f810f81760632064c6830cf60bb2063c205246d02d66838139028e33fa04bc3b927e10176169832680a3014475a825f1d410146130825d1d3900961ee9082802b46740bd400983ba3dba001c01519ea002402e80251b1601446c780970836) (ReplayFast.packedGroup 6 0x33b45eb4015844e1adc0e485d500ca063c121829709da1a0434186750afe0bc40f09213023203ac00a46bf81ce11e22c1c0f12562058c194919f0566176ca5792eb183e2b4c5f985210d26176c36082fb289226043f490d51fb22f5a078c0f10b0630242ed92eb180d160e2c189ed01e20acc35f8ad50d1e42cc781865f14ce081c0fc8627171252bc9588c2302c602ec800906323c20da41f082210c52045c5ec8fcb23622fd235fc2b30baa0bec4c18329119652bc86a920518462f647088c1b04a6095453390270c4e2e248f086bf176a2a1c69946bf8d7e1b0406c8443114e1f4c77087df07ae47022c1c0f10bb6188497589cb14c90c8e1558f4f249e4002078c0f10bb63f1435f86c10baa52bc19189eb13e21adc2bd82271156172c98589db0c520e1429189e5108621143f087fb1732122490489e30882271c20d901a86473f1407894af0bb61c442c183230af634d656990b318eb188453243238bb6175419188ab18ea2b4c9f982ab225231da455c22726a90c8e36085d506461adc11393990b96401c3148ab515b2242c291929713c9160e2ea80650b06402c808868f05560b847a783231f220882388c5db0baa0afc17d85831302261c35b857b044e172c98586290736258432b932c8b07160c340857b0646133c08e8dd308363fd22c1c0650baa13b41919415099e0e5ca6888ab07524fcc4d444ed8baa5182191c5db183e2f5c0dfc6570c9a4cb2078c9ed295e160c56a8f4f019a415c17082ab0d1e3f145a886c10d7a0b4485981f91fee299c0df822109de160483180f1017603a44c18bb519fe2fd4a3686271e1506fe56a8c2313da2d447088bd9037e260c0de8f5b09da1fe43138bf51fb62e245da85151a6906fe56a88bd117e04ac27182fd176a1e547ed886d0ff2210c191855313ca06fc702458398463f145a886bf0d820bec151898300ca408c81285670d06160c5da871117b2133ca3490d503720c7444d45838d02136c2c187bb02ba0464831471188860364388502580ca17548128245048640ce88493dea04b408c0328b51054617541119025052e091c0f8820320661ae4267811d282a13bc7ac503380ca17545ec90270c2610545e98bb509b610341e64bd3888603645e98464a04f0194611862923821074209884125ce0f243ea84db06ba3b445da50259dda4f7a811cc230a3a1484708919517e9404611181f90485402e34785d50d6e15ec1139399104e4e6c1214fc58baa30242ed8c07044e1adc2bd8fc4a00f1a3c4139001a736415a7ffcca129213fe6a48882719413fde34786b70af64e6405e939a9b2b0d746ca4fed8cbe0ab416581f9040e1a3c2bd84ef25f53fa605d810091230f8408b452d863e504c29081650a5918de31b8890873f112c287839e87f712fc1fd439fa25e12fc1cf4635888a18d27f3c5331b151c0e381843d0a2215927f2c07f0a32067a7a4c31f1dc21e6c7a4851d28fa058c8f74fbd82fe3ef27f0c2970f571c1c8a2477d839a1eac3be4fb78a323eda7efc645232e10548414537a30213ca0b8c53702e204527eec5151e113c6e35785309c4b38943754f19814a423267dc517092a11d4228928a8fff1bec19990ae8a5714ac8e183ef07f233ea2dfc6b10a8616fa3a2cd73026a392a320c51f25210fae37d8641277900f61958f19007a1ac43f9403d86560ab4a578f1b24020b2c86d933d0cbe00f40ef80e1021e008c1f587448a6f074499e41718a6e05c208ac32b24023c6c156933d0ffe04527edc44309564d9a7ead0650a013f4e8de840d27d13f362c3858f227d3efe18e94329f770a6c31c843323d13ede03f93e903420f4498e4fb38af650427d6c519217518d631a858d23a51bde29e917084fb1acc13e46618c721bdc33084111fb9044e08984150e693eae3fd92088113022474d4f9181c2418a18ad46d20360f8c18a8f909f47094c98081369f4302248af8043047915562aa93ca9f3b3e7418a946c9f3b0f8c7c8c41f0c2d04c628583e3026252142804f83a0c61a1a7c0c0e127893dfe0fc939b0b02128a1e9c3e90e8905c699b8673240e05c41e94f7d8c8645f20b9c50b07c6406c2808ef108b605ca7bbc32d23b5066e0b6819a9eeb0dbc3974f7381ee4ffa7b8c0b9024533e67d981228a5714ac67c4e279a36050c7134f558b9a1aea0c0c1330301371609a81331a6d0a161428dc49e9714448684f358e0e3eaa799c42123d13cae79894349e33197c0a9933c85530aa441141c7895e3c620e1c69f063e226a046c1c7011a070a78dc2ad1b213c1e28490cc9e0b01b40348e169be712146f94eff80fe09ca77bc3750b2d3bce15693aa9dcf03eca0294969dcb143c2ad4edfa37e1a0480d47b18ada1ec2768c4ab23593ae62268ede9c6b095c30a44e389c61a1475c8e349d7b07ac30c46eda1b61bb271ac7bb0afa0dac71a4eb9855e138a75ac37f0a2a4732363c5ff06f2136436386d321d93aae06a8426948328fc52584ab14813a8600f8f4f200a415a6d3c6510cba3af255fd3451b4e2afa74fc6d10daa156a74ecbf70a42302a74dc0710005153693f8330806f153401b476b98162f6c5db886d18491cf60b2938086cf1cf43b5836688f33b6c23c42219d3e49520eac22103a911de54384769c6b3b6c07a44a38d0e116622d845888ab128c22a927888b3116401145279b3e)) (q (ReplayFast.packedGroup 6 0x136c03285d502c2057c07980e303c2175411181e700460dac17483ca83c3091414b81bb8c4a29b2091c18305a2110c06c8123114e2d5c3e987dd25623b843ef875d02c652bc0c481851852026c0dd852323ea27947e6848b050e0a947c640c9895e1a5c2ec85dd118a060c7a893cd295e276c6148bbb0a46110c0918b5706524ac48cf816317f64d949c0938509023f2c3ac8361036602a41438fee802b03c42ee81e30d6e089c9cc82932732089c07885dd03c61adc276801501921a349cc822701e217740f181e10d6e175434b94af064614bc0de82fb15c6148c44d8625063a28349f582971ffd14be35b82270baa189447c857b052e3fe2064d399044e078c35b80f10bba0324149c323052503269cc822701e217740f186b7019213b64b2832305f62ae2064d399044e03c42ee81e303c21adc2ea92eb295e0c8c2768ae301922aaa276c5dd09da0bec4ab44ed8d2e177422182fb024624d21c7c2b3065249b495841e3a7321adc11385a50baa01941218ca1273613b40f18399051206de20983c882470a8c7e640c98886148c25786b70191005635b80f10bba089c9cc801502460c8c0db88e105f626c20dbc6b7044e4e6419192eb0bba078414981b70d1a145c1c794bd05e20bb440b9475066e06721c7c5170d0a4fe41bd90a885272b3417d897a836f1a4c35b85dd0baa06dc5558ab90886148c064c2930d060324178831d0216528a149c6930d6e4c2c2e583850c5212247e391c0836f177417d893512ca255c15184431f99048e00a80f10bba048ca5789f8824703c42ee8123295e06da0f0c1e117a212cc4bd41e1897612bc4b24015844e1adc07885dd0b4a00544f489df295e27e427686810d0647b406482f10f760c7408594a313a503c607881e10d720a4c263858313da414c61187110a5e143c2259333273a20c41b593f911ba03fc00e838e8a5f260c4f690531846131c35c82fb15aa0aac82b82e11e9e31dc0fc84ef071f167408f838f0a3a14cc1778b510a5e2fd22c1c1e10b0603c2149c1e101e2176c31782931036260443a850f26664e741b5873d11bb03a480048758bb6414c60f8981098e05f435c82fb15a60aac82b82e11e9e31dc0fc84ef003e047c1c7859d1fce2a245a7851d17e614be18e852e8e23131c03281cf28d118be2ed81e101e20a4c4f58583898e1df229dc53b0b050a4e0f080f1098e0e6c2ea88ab04970a4c20f927483c318bc388862f17b2206c4c184b30496306c0f089ed01e221d45fa88dd0fa63aac5da82fb15aa415c1708f4f01d207e476d900106d6434a46ec5290d2e3b843ef91c10b522e6243ac9830a0e0bec8688ad490371be4078435380ca17542d282431ede008c1a983ca8e2352bc611424b8c5e1c440f089831a3e1adc34782ab05c23d3c12582270645206607480228e2352bc31780f10e0e073c9898b5117b207844f68c23039e1c1c270871117ea14a47e4852e8e7b0bec569462f8bb618bc07886f913020bec69a46f98baa073c270843525ce106c2b1462fa95e1adc078862f044e4e6437c832311951c4628388748c5f0784078881b25d6089c35b9399064618bc46e89cd0e222b0439e8a8c8e234bac38884b312da24c439ec16510311c4697589e3063a1c4417d873d12d9278e975869728aa042c17d896d126214a40b293848c5f1adc113939906461a5c283862f0206273c4e688dd13c60c7421a8c6512162a9c75587d30c9a4502632cc7518c933b617d895298eb12cc255895298cb4bac2ea82fb1262254c1518bd303e2195ca488c652089278e11386b728aa0bb4064867919f123764d682fb11b9273694a8ad890371be407848198c9a3f2a37cc6b7044e16940e785d5273213b427080650d0219d4121881b02c11bbe1b58a868c5f141c34684d3092a206405d93350179169615b940e83c352bc0f045838df238920f0c1e101e2160c5ec8c230e0e07341ce8983067e1df418e84d3086a2ed48b882fb0a3a2b547a982ab1fb6210a2c1c5db0e0e07341a0829718e90f5e68f8982873b13843be41e181e210d41cc9171083e0a2200ad2eb02460052078cfc501e207842c18f51130612ec7a78ea120ae033407b900501f62ed41ce94af18460f5c5a8832926d23bcc5fa43d7a1660c141eb8bf50a421bbc1e89063085a18621ebc6b905561a3c7bf439d83c2160c078839d1e9e03ec5da80cd18361a547a8898309760aac5ec88a71fb6110c3e988430fbe52bc6118e1107ae27921cec0f10b06048e35b8f51055617547a78ea120ae089c80282f1073a048a2c1c1e115aa160c60d89cd03c203c42d284b5095e2ed47a18bd88b4b01940f080f1295e0724611902313b62ed42d28ced17b116960e4812b117a22fc0be84430b4a2d4419492b1233e058c5fa848127021d647e580a90c5e3e1a4edc06501de136ca6645a585461a5422189db0216055c06688a70fa63b84a1785a52381276e9e0848b0b4a3e9a2c1c1e115aa03c42c189cd85f6260a2c1d2eb0029078607881e10bb63d3c8599057200a4e6463a41e183c2176c2c18ad305f626022c1c5830aff1754113839d0d6e2734455839b05261a0c2bf841f08264934011806304863dbc1e4458383c2160c465c96105f62ad22c1d4af0b0606fc56c471185f624c22c1d4af05f606fc4c341e18b0603c4a5781c90bb6005460f8065037e) (q (ReplayFast.packedGroup 6 0x13841ba880d087208d420a876d078d361e22392d295433d4455084af154931de217840297573b3418d45918bf616425ccc903096a24225b6cb6308462eaa583c0c7040a09b476c860304812c0657e8b01160e345c57d42799b0e09e44ab48ab8cfe2db41c993fc849f3b6c12791a0868f1a141a343c18c0644ca156c2ad1f0105c61e08d96807b00f40b847878bee22aa29dc6b10a7517a634e8b9884ff17a413f45778e0e1e1a01ec0ed007905462ff815086e31c0475242df8aee0dc2061c2df018522ce22788b2812f0aac63b403f807e025a183c0b3060d179628585e480bb0a0c02e483b899620ea5a7c5f726750496a359417024901261a88049070518f62f8829d0c7a2d3a7fccff921a518f631e917f08221992797cf2f061d03f607e939b059d0d1e15780fd068e4ff22bed3fd0af93ffe3428451089e4f127fcc37b06d603f476d91fa9f9310341e24da7840a0a5c1234d839b4e360a7c8c4e11f2104e609c85191f913ede1ae8fb69fef03bc28b819c9fbf107c9864fdb92ae109c4b24fcd85f6245a5e6d309179904e60e481389f93072404293408afb15f400e93c49853308c2ec8c289f8f13840e7806523fd3f1659982f92286260a7c0cf810cbd3e460e791fe9eff081c8874f65852e080422e4dcf89c2318a1a2c20b0689208638381cf10412c2e6e78b9f0972259257ccaf916162bf257cc4b5095e2be27b0cb25096a2c0a3a7c4db2195115622a80150e9e17649474b33802a2cb42ec8b329ea703642134f51896a12ac5594f0d86a62832779ca210c4e2bd222ad3cd15a90ea62ee92f086ef1ad41cd85d507524eb41b483770046046c22a4ee7959a12d45554ebd8d2e1a64586478186f21e0275cc1610172057a755c2a115cd3a8626090ee9c4b3b6c3d480ff00460dac23c47a989b611d426d87a9150d374e5e1852e9b972b2425a8aa69b873b641364b0b89562c2a6cbc3ab264534d600c81f7284d0a4e959829294db1a545364219843214849284d1f85ee2b6267cc2fb128931d621d851506e6404c2058c35882a4c5a388cc350e2131960328c0f853a2fee12391df04892fae6e5810905992f5607d8ee7059a0dec1b593fc973703dc10381f903752db634282b127a52d5e59484b5160d03de16582cf01ee4ff25a7c331259d06ee9fe8f73059902c603285d50d6a112c1cd80b10f760ea49d681ba82f33d840bc427f8d6a09fa544c1f300e2370a536c6970d322c3a40cc81904d928de59582f715a511ee23d849493f327e417b939e93f32a0c17d89248ddb145c7a180ef0392068c376819c93bf2fe428f8bdc93a703f41664989863a1fca413c10300051dce8e98ac28e2f036400145eb85f22cb21b8c3710b3102f605e8100802b52bc00a434b8086011c0d14015802a175482483790695168686985a1089e14ce22889e2869f0de403284db22e90d2e00a85d5213608242ba90f7069e14cc2ed834b0bd514ce00a85d50a6517ae3108a0a8a67412484d82090aea43dc299834f141a0dd41a9c62715350d3e1a7834b002a1754824857521ee176c1ba86210c3e28da1a5c0150baa15d4824868b0d6e089c38b834b104e277a1a7c2fb002a1754824857521ee14cc1a78a4506ea189c5b3434f869e00542ea90490a660dd42ba90f721360d4c47c8627128d0d4e2ba8707039e4c4c88389d2869f00542ea90490aea43dc299834f14e60dd43138b96869f00542ea90490aea43dc1a985eb0a660d3c76e835d27a20dd43b991ad0fa63b844c4852313ca16a4793498994c2189c5c0477394a2189c5b845eb8a660054536862713110d4e00a85d52092426c10592fd0aea0d3c299868b0d6e089c2f587170c520e141d0834b27f2128c1a9897112ca255c4c8852909561dca4f5c2971e690d3e1a7801493d353845d784bb12ad0d3e35c868b0baa15d484d904911ba43dc97e89e328163dbc1a782b31d79278e10581fb0045277e2ea923725fa082c01149d3a7ba50fa4e6c1cf02c126261ba8b8e903710bc40d83c891bb1a2c2ba93f2918b12d42558b6c90eb133c7ac481b882a101240cd2ad04dd205e96e84048eb317541c4418d898a0632377c4db092a1bbc85f473d8886148c9d2886d1136033408591b48cd7208c3f085a70cd51c464bb84b512a51be61b593f08cc7141c36b462f95be161e17d898c8b07005c042457f839e400a00ac0150a6717547b2452f9b2e2faa276d18f05d512060f6861688f711342848b9b0176140a1e7c97505f62afa01dc37b079e00ec23d4381a84a2102191c35d23590ba627e86d50d0d0a960a782f085274ec45d541e7a01e0f2207ec0fd1031078e28a844f1db62a1c1c0847a82f31b4c33141238246240c2598aa0824712ac25c890481e303c45ea84bb12d103c625793a8802b05e407885d90bba005409185d5099e0e5c942841125cd0786111824483770dac01141798afe005607885dd0bb200540bc86f90247048c2ec85dd037505e635b85d51fbd032605d8178802b03c42ec85dd002a048c07885d90bba005406481bb85f62622064c0f10bb2177400a8c0f17be0324091d3cd216606ea064c0f10bba176435e80c913e604ac25786970246534c5dd84db03c2078c5ab92b11d723d7c3118f0c83c706e425786970d7a03c42ee85d9054652bc61485230aa61fdc311858710463c2c2208f5e83c3) (ReplayFast.packedGroup 6 0x81c8f6835b04120804158c3e107fd043e087833a836306040e982c903623bec15883971fea1296a78849c856307140e9818104023fb40fc82090562400c3b683bf03a20d048b383fe856306040d881d30412133425381c5040e040405d9201063a08041648efb1fda07e427780cd0baa0eb4216946d11564d1c41687d5094a14bc30e82b1177114be93786210c3a2992252c4a5184614163128a72894b3da441e86290a3a129433d861307a223cc31285eb1305103e6fe8b948797189c5c842b19e822fe20d8c1d303f206c410cc6d31fcd07f610483fe838b06046ef41b181d203f41b593328303074c16481f9041208043478237047208ac0c080e5200a07f409081b1072207148d583cb079a3dbc2098f54838b074c5ea8239046e0334104868f09ce1af4380931b22b619f49108f0105623a9c7e7831d11de08640e2852f0672175c4b04339931a258c43689548563074c0be8239046e1a3c15f8ea70e8a0c0c4ba87951c9a35d474c8763137506c61c981b107fd07f60e9820703f2060407291091c4d079e3698339033d06c61b4842f079106060e9822b047208dc0fc82090402081c7e881fd2736274c40f80bf0176079c46882b124020ccc20784150732106c28281810d9e0e8420283fe8303139c0ea81b1030225d47248b48856335cc0e9910911a2079c0fe939b017602fc100820903f2081c4e980cd083a0ac420a841b0a090ac60ea82b091a30e5c0f3442d83a6082410083ff87fe188430f861d14690ffe1ff8a670c4e2e221ffc6230c4a28e2158ca9111a1079e0e981fd041207e410389d3047208dc0f383cb079a10bc1c141e783a607f49cd80bf03f2081c4e98239046e082415884e70e020ffc0e88545067e0cc42088f9d03cd0ffe0e981f9040e07f44e982b109ce129c9cd80bb017e0804104881f1fa208e411b842d24020c7419983ff07d214124b0c98712c221b44a9452f92ee175c4bc42198a5e08642eb8bc313bd086610c8bff0a3e2f8a297ca630bae14ba531c219182523be0fa81c512ca26444ab886d12f50ffe8ad86912176146c1f683ff11de188432b861d14d6297c5e1941c91df07d40e285cd930623e21ffc74512ea260c6ba83ff1bc110b60e9823903f2081c0fe89d30562139c8ad867b20650ac625381d303fa4e6c05d80bf0402082440f822b047208dc26682b1085a19ec47783b3231a40cc900831d06660f7430986291156298c2e68fc494c73da43a2898311f923be0e98239046e53cc1e4442d83a608e41158201041207f49cd881f017e0ac40fc820713a6133425380bb046e03340f8868f094a147421692572402159c18e8411079214fc1ae847f115736243108625184111fe23f8fc50bb6177460f8bb3180e4da45f945cd8c4218742ed8a6488ff4d1c41e882d100a1f542ca8469177110b620f910906ab105c30b42b18d6a32ac2e641fd83a608e411b82c9040e1a3c00f81011ffe0dac0fe91ab07960e4c15841fd83a6081c00f8101098213647ff868f059207f4158c39506aa1aec34341fd803e04041b58239046e0f24206858106b5074e16790571e0607f40e986fb0682377c0ca90a283a707f434782cf059619fc34182af20ae29246c781d3056209041368ead1db10ec65f8847f1552147c5f442b183a607f416782cb20ae292403186851e060f0c1dd82b12452064c198833a85633f9c82186d308e5074e0fe81d304820b2c82b8a49055e08a434782cf059619fc34182af1d5a363a0e9ce4b17aa0b2c33f914903a6415c0fe868f059e1a0c1578a491b1e018c3428f030baa17dc1dd83b106b60f9421683d1019a0f840ea84e7010a37244778a6283a70b2c33f905703fa1a3c1678683055e29246c7806305620e4c45583c3048208a433f86851fbe074a725c1fd20ae3c0c6ef424d9d5e3adc7258e67049a3b0253ac4151f9129a612b93de94930b2c82b82af03fa091c11f85f7045123be53688ef0e32110c97b8a4891a3234474b88f30c3a296452f8a6b1486496453448f394e62984522926314b523464c188e911a223ac47a88f30a5a23f24c1c6210c4a260a531ca7514c629749318a469d2f188431289ed18122d445da8cff17e907f614b81fc9bf710441e3420d8d0619fc323927f082e186a0fecf0305960abc0ddc2570d064f7a07bc0f703fa08340dd455d8a7215720bcc70502f1377e0e8834106761bec1984d73866207448a649d993de2fdc5a98f39176d27464e889d91bf506066b98e4b1d2e377c0c08e66a0230f9c1ad4ed392ea3b4a087c10f2401402e88386189ed73f447b549d3a7fa274a803c2571c4d351e1f0857c827b04f469f85a91a8d3ab632283e72105392672482d71d593fa61f386129c4f371480f93dc9b8b418c30a45ab8e020d0209ec5ab02791d166e28e2685570aac3a242e19e9e0b847f492b0855704941558efaa00708a41224fe783a20d021a3cbdb17ee14a4612421b8a2a3ffc397847506de03a41a393c483eb086c0fa4fb79e8a4c520facbd1182e14a40fa421ba6f2086c0fa4efb85960b340238efa96871ae4265811d1fcd168630183790b412cfe59f851f16853b3603284391d993e064f6816517e93d4627788749d9b0f1c20a84028c6b4b8c57f42118c4629da057c7d50c6900ce057837f0066084423c4b619e82474c0668fb696bb2d842578b5c9b2f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87630e821c89ef18e421b923489df13bc58986a1166913be35186a517c113b62548b72894b17ec3ec44a38baa41221fec3fd1476187c538449f893e23e430f88ec893f189c3108946855b081c156445988b20f7c84793e70322104489d427d8c7209f224ac69d0d362f5a23fc379047911b65ed8bb7114e302a216cbb7096e302a207cf07076e12521fec6270c422e521f3c36927d10f0601184ef0172127a1cacb3f16810d5e604862317010d5637294ee86a30da4011422d98aa08b219bc67d22950bce34b869517ad0b862b485b8859f19147cf42cb8c4a2882164cb2d0bb62caa158c61d040e189425a8a44855f0abc30e862514550abe514862116a10ab6604862114bd0aae35786430bee083213ec60904d5080610085cc849b188c3128a32845b2e343138a6a843714743148ede841b15ec30a8eed0b95082658593d6840f189430e8a608403260c30e88f683fb187431289a283f319f433d835a83a700f420741bb80563c6208bc1170c46189451641818c3a188c5ca4179a0fa384a092c9d71845045e521862716c504561148242820305e46c040bf8c4a31b201ec61f0c3a2e2a010cc190c3e342a00fc0210df609f4010801f017e00f2076c06510763e4205fc4350ded00f6010801f007a02fc0fc80ed0cf6080411686fb0a7a03ee32386f081db1fcc29e8116817f02fc010803d003e170434782cf059619fc34182af1b1e1bcc14b8257041902fe05f802081c318243ec401f8042007c7bf857d017f16043238fe8803f008434781d303f2080400f8b9b017e19fc08a82cc817f14c412b81ba803f03842ea81d3040e08240fc818100421bec7ae868f007a03b433f867b0d5e0b3405f84e70202007c07d900322ea44241c1861907fa1b5a07dc2371bbd02fe0e982010042081c076803d03f2274c37d80fb017d03860e9820103f2008434781fd0cfe0b340708b9b022b049427b8114824b1bec7e780fb8dce095c07d40e183a6080401086fb040e07f433f82cd007a1abc33d81f9030204947ae80e103aa139c08080bb043608b63738e3484370cf412b91df04720932070c1d30402008437d82090d1e03846c983fe83fb074c10081f9004214c412b80ed173606ee32380fb87ce11fa076c02103a614c43f98beb040207e412b82090d1e0384076802103a608040fc853104ae081c104868f01c2274c2c080fa8303060401041b18d62221a0c0c6b10fe614c42a181178c8e1532076c0ed0c66045c310861d11ee28a45218a5914be33fc4d04117822e3a5c4c1411791f2268c5158a4514c233fc52d40ed8d1e038421640218d1e03840104097970212d45b340218042025c156865f1e0603b485e8f7f03020da46a38116830300847b390bd07fd05e661485db0bba307a087cfd717f10086347802101c31824382829d02f21b5a010c09700423d3c070905703f23dfc011802120ae07e4859825700421604a2890b301f707141ff4021812e008403286090c7a303a010c0210402025c7bf857d07ce0e52010c09700ca008414b8f65017b370c11f4021812e3dfc2be85810042095c0e283c107fd025e04b8777017a374404b90eb01f5039619e822b05d502f604b80bd0402039207dcf4b07fd03967a581fc817b025c34782cb0d0a19fc34182af1ff24f6c05e8063149102fe0e8833e812f074c0fc8201012e0b3432f81ba812f514c07d81d3012e039405f8329233e043c11582f281fb08e411784ed067503a61e2823b078d02fe0e981f9040e025c0728201200d025e07d81d3059208040fc80e905c23bec12b80970da6086c1158fe6812f074c10080fb01d20b840fc82c91df6025c05d80bf01fa095ca1681d509ce082488e81810362086e178867b27bd06c62a281d3045e08b41558ed281d303a410d842c81d303a407d81d308de11b40d8842c838b0f8430c41b1840e080434786d71122400207ec0fb03a60b2410081f901fa3bec04b825708ae06c420f835483630e5c8784181802a22aa07ec1d30412080482083fe81f703ec86187050d1e316c0e840fb83a6081c0fc80fd01f6060422c92208303074c10081f901fa3dcc07d81b1059207140c082090d1e043c19b82b10b550cde35d835106ae0ffc21789dc81f7071407e81d303f23dcc0d8818105921a3c07d91ab0d7610b41b4833106ae0cda23fc5810c350e562c0900a866f146419d8193081103ee0e280fd01f6060434784e70e0216ac19e82b1832a0cda0e2c0fd03a608040c081f91ee616040728121036208a41c98209094a16041c981c505623aca0e2c3b9076e09120d8c0fd03a63ab480240fd8302074c16481f9040e1a3c0d880fd020202fc05d83950e8a1aec0e284a31bbe0c6c30882190a0507160d8839503a60b240c0820701fa040405d87450d760824100868f038a0c6c05e861111561a3c35d80bd0ace040405d82c906361834087831d03aa139c00f80cd03e2207c1ae838308fe10bc0fa89751b060be49a3882d10561f5477084691601207e1ff8117822e10bc7b584048e8b1c047f3468787320f121cac0fd0362074c1038101003e08241ca85eb8c8a420a1cad31b09ce17dc53a83dd070503f60c081d303f23ffc07480fd06d60e5410c8472872b06c41ca84d90d7603a40e981f901fa3ffc164868f0b021a1a297c1d106750e5607481d303f203f41ca8fff06d6) (ReplayFast.packedGroup 6 0x2c4092801f0966510431e8c130c3e09b48ee825119960bec01084db043a1bbc7088bd90a8a3e040bb84af1cc90e565f18051896601441ca8125116a12cca2080b1168e4b3c0f2831d098a374c41e4051853a5104058801f0c12319404392f104824b4477680510b0f282417d88f6843b019410e83a9852e02f210ecb9d282a20dc91440b181620ea414b85f7254902c6092821d07520a5c0588587095e17c4032823f0c4618741368b7114863b622f8c0b10b0e12ec10e94410041161e259821d0c4618745c04041808248a21d4cbe3043b02c425384b303ca08721cac4a703cb501c83e88af053a42dc912838916a208fc41b85f103ca36340ae421d8162510410e84bb18ca02fa10ec623043a0a742598c5b15e9087600f89468163087400a85dd0bb202c41ca939718ca18dc2c34395803e2b8c31b8ade816308742ec85dd002a02c41ca88f318ca18dc67c4395803e2a6c31b8a98816308742ec85dd002a17540929441198a02c417b839518ca2704510808709b62a221cac015003e0ea431b8b48816317546628015024a007c2599441072a0ea439c8acd1362283426d80b1180601c40438ab9044a148c37785451bb90e56662801f0e0a0a7431b86690482091c0438a0b1db20efc6e4421d8e8a08741ca862326622e542598b85052e0494a0388b521860e245198b7d037220dc2f886a5172619045ba4395843a5104116421d872a45bc416879d0e8a0494a2086230c3a0ffc4e4829723ba09b45cd8249202e0c240b18165063a087480c844d22390e5614e870522de20b43ce8745024a12cc3118a9f115e501c45a824920fa2d1c75290c314660e2411f831d106e34d435285f1107a0c2411492d107292d1e2598b5095eb0bec4a04a9f853a510462d8af48c6f17c431b4745824a007c2598a9f003e45bc41a8b970c461fec54a88b515264d443e34125a88231b45a3812518e21d12662c297254931c600a8bf1803e0bdc5e287558c3e2bc23a2c01f17e104965a38a91003e12cca208125094e0a4c6e5806505ee18d4a4c9469106e48a4655457998da0ffa092cc71168e12cc636944107fe18f4914829723ba01bc1368745049215e48b781248af320b441a87550f3a1f543fd8309063a0cec0dc8557198a2d8c2bc89c6998b187c1fb89ed0ea22ed25a3cc6d152251045a385d500ca091c14b83fe968f12cc6368b47012f188c30e8096995731b45f14c87844e300a5a3cc71096631b4a2083ff052e51041ff9441172a188c30e835723ba45bc5b389c9168e20b406c878b0faa49142c9871498e3510400f8c6d18252a7e3118a9e98db2a44632c29d18b718248ac4a9198b62a44a208c2898b72a44259944105f62d4405f4a91a882007c609801f0966510462d8b511521316e259801f16a2251a620c2f70b55304e5cb8bf096931af417b82fb16912fa606c9240896712cca208fe117d20ffa1f3c1cf20ae01942708eb902c226a421a83e698070194a2b4be9a9b612ce3bb8c1320ae1c1ca208be929760a5c7528c19063a0ca460184b318530bec01044b3972e2b645698ab515aa242c259926e98071c1c7528297098e14e41cb849d1ffa300c9144c1b810e000a125c39b04961e1a418caf515210f06269850f0d720fec41890dd06d603fc00e8539078130662fb949095eb0bec05f49ff853a17c4a4849478c4a188c4ff43a9875227e229dc94705ea2bd2091c4a70a76048a609cbe91fc2007c3bb944125e22ffe30e89f897e32b5430f8a9697d70be417d84b314f52fa63bb8be3a8820ffa091c6bd02460bdc6c246c785f20bec25c8a78801f0b6c00741c58b020712227c44f1ee905460a886c68e7b1a7439e47ad81521eb21a7c603069d2f8606c8cf484b705f412d400f8506003a01fc36b007d2f5e05f86230c4a51925eac60918c92f0e33e93e6973718746654b978c46321a5cac6230c3a2e5a5c7c27100f24f84341906302da376a5a8c1d1216d135634684d496833e8c20c9420967f0c743149420942b3b8431e861f19962cb47a48b2d142a2fd2580c943138e207c5b74aa98e0a4182548ca090c4e2a5a2b1d0b107fd132e21a85390ac50d6638384cb06b102fe63880bf188129d60858734823f1ae408f84571eb1298e314943694c32f048d68be694bf07241a04a59889a3c1c834911c820f041c0b04a3b853a1bda2c1c17b0b0628ea524c1cd0a2645b2521c44b098a1ae408e8f58947707347e042eb8652095499f82ea8c5f45bc8bd862e94730724a344a358c4e187c5394a339f3209ca516c297160d28ae34593da94531bec83049df93be3bca3b9c7731555285618f94129347268c78649df8c42187c50a447789b611da4e9c61f0c4228ca4d1c61f0c4227fa4d0c63b23d1260e14b817892c32aac7a08ac292ab0bdc54548f385ee2bd2477d32115a123b635e91eb253123461f191bf0a1604dc20f8fd491230f8c8df84131af9221e38386629077188c3128a14903f12c498a47f396d201c4523479984ae50fa3a2ccc519951cd634b87988def17ec81046e58c8650fa352c4c521dd1a8e20b922287cf388c2b143df87be0f9a2a6c6a50a9918f61ab861f16fd0fc61f885508c6718e48f44611971e188c60d460d861e425c12483d12061173637d85cb8e6a105c7be44ed89da2e0a2e0d2a1176d16ae311857d8c3a2bd22a6cfa726bd)) (q (ReplayFast.packedGroup 6 0x5e42c2812304d627e40b9822d1e360aaa0b9c0650df602f414b81f70b96400a091c179015e177409181730eb227e405e84db1a6607dc2278a8682e7048c0bc80af0d8217742ea8c7513f220841b9904109b634642a281f50b1e3b12091c179015e17642ee85d50b0a298c3ac89f900ca02f414b882103e207dc1228123045215ec9f0412393f21b0409182f70c822b8c56d8acd151e17ac2968ac282471a945738a8316062ccc151837717a62c42057c01f015e0fac17b82b902f2048c34685151e1205e40b989c711dd048e05783eb05ee05e415c812321ae2a42091c511024502be0bc80af14160fac17b82b913fe0f4a0b9c43311d902be0bc80af0d1a1454784817307d60bdc15c83d38c3a2b8a0b9c0af0d1a05e428a8f0907d60bdc15c86250e8502be3e483eb0d320f4c361882d0df60bdc34c81790c3a2aac54780af158615040b943d387d60bdc3e481791f760f4c34c86250d8628044fe8a05015e20b23e4c3eb05ee0ae430e862515c61d0e4d78a1087d70ae40bc83eb0e8626843e485310d621f2c57c4a138c3a2cea4d0c74302f22684505c5310cf62706323815493430fac15c8b290c3a189459d8a250c6e268478a934688f70f8c23d47cb894e4f223e4cb2916ae12bc8208b148e871f243a1868d1fba05e23e4c3eb0e861f2c37d81790c4a1f2430e8b1d05962c945738b0313822a0c0b288f79d4a2f847df47c99f7628745098a1713f6265c50d80d919d61f243e98f2b14311f2e1e98743857218743128b3b135e2892091c821024623b21f5c179104205e415c88ed07d62ffa219c82102f10ae600f82b905ee23dc0bc84330a2a1a343a1861d0c4a28cc3e590b1108627e456689b1158620bc296916f151e129c5054a33a60e28323e5d0b10f95282e6998f5f0d0a282c0f142b991ee05e421985150d1a187415c90b1164a12bc8208b10857310cc0bc8a33260e0ae41654a33a2de20d43fd861d11ee1d0c0bc84330a2a1a348588b2505962c744e08ae70f8e0a5c9158aae91ef10cc47b817893430a6c85b81b90c763ccc2ab4433803e05e4519843321ae2a640bc8a330866435c5444433934205e400f843314b20ae614b825323ba071410182b907ba0c74a2d861688674b3c18e8f690c5210cc9644a33934205e400f89bf0ea229624d0c01f134227fc5198a8915330bdc548c61d1dcd2a2630e8f60946727fc3a189a1003e45bc52c882b1dc228cc17b861d0f9528ce8b7882d0fd21d0c30e8ae7164a2c7458189c11443059488f49af866248924d0c6d9003e05e43a88a590e0e0cc47524751853a10f44d0474382f21d0c4a1801f0ea20bdc510475182f21d0c18a82ca8e8705e427a817913fe1d0c17b89af003e18745478ee714651d0e0bc89af09ea007c4ff861d150627043a18b031ec203648b7882d0f161f5416385930ea1298e4ff8a5994b20bdc3194a5993fe0b2e30e82ca92871c144a14a33863e086e7b4821b10791d3e1b9874e944318743128315141928562b492d28bd70f8c2f5426b8c7209aa505c255175527fe86b817893af058ca3648f786e623da4e3c4af20822af24dfc511213219d49f049af8e0e3bac02c4943a47e19d431d91be8c6718743128a0c87d710f44a1863306660faa4a1c53d0ee923de3838eeb21a523ce9159290817b019414b80bc915f10f428883db1af920dea528a6322c90c561f181371f461a0418a44f587c60dcc40e84f48f9726c45618acd0a5a5294a098b3f151d15f64d88ac315562b3425a8ceb0a42447c0bf855282f3161400f87cb0c4605e417b857c82f31f2c311863717aa05e23e5c6230f9618dc60947cb94ee0be44808bd5172d1e1e31b8bd48e8b33845ea474385463aaa377c609071106c637d81b08dd73ae48fe46a5937e18dc4e04641935e18dc4d845ef87a245922dfc7cb0dd515e61118f5689670364647916e88bb15ec3c340bd88ba02f21d4c5691b0d092e2f78388824b0144125944119c20494a5d83fe824b0494253805104960ea4548412580a2092ca20812509661bec00f8cab052e0d040dc86490b7e15e48be8ebd0a3a4a4491845798baa044a125d44100a2092ca5d84f907fd092ea208a91049615e22f8c73905ee02c229dc2fb1285115617b8af887531abc032845d0ffe47fc37d85be872b0bdc48a43578c3a0d5a092c0510b9a0492164c62302f30bdc7e64125824a0144a5d82c902f2092c311861d0a750b2600f944102f2304a125c065075105e6028812529760a5c4578179280d08b62ee8454824b510409283fe843b15041f48742824b319400f944117ad02c600a82c880a301442ea8cc528820ffc0288015288202c400f8c6525e101462599441016204940288c0d13e2087425d898728822e34632861f18450876a20801f15b208b44eb82971846477431b826d116a2d5460f824917f20a8c8bd81651e5d014605884b3288201445bf8395052e092c25d84af12862dbc22e821c84970494058944100a20e5414b89c7003e2a5c8b7882d04da48a48ee879d04922d141849017063a059480c833b16ee3e6452c40518966510405880510c820a5c2f8845d049517c62f88641052e01442599441016204948b7882b2452477483e8a15044e08fa320d4410be20ffa125c4a7003e2f3412592f08be30144a2080b1003e0a744ff8c5b25e101460288395052e) (ReplayFast.packedGroup 6 0x161410382af14a250d452d42238c4a187462a805914e5057634680090b0a142427a856281e3267c4cc8869133a219c078411d8d72047429f8d8a82471adc11382ce81fb150c89240f1a2de20d43fd882b1dc21a4c7e1852306424a44974855081cf0e744ed81c92186002400a80f10d2618743128633056229148b7882d01ce164c2c682e681e307248618f770012187428240e7900a1f5423184690cda46e2065c2b50af1025e2178f1c80b318240914021a7ba3712004c01f012e0a5c79a80090042135408187071d4a0ca411180e7024a090413985111dd6016421883dd05c60b7403e81770806032c1a840e7812e0a5c79a8009002a008426a81030e0e088ca5d8389040603c463586d703261444073403f8a2e4e6401f864081e3187413c4097852e03f40788eff012d03c614b80fd024a09cc03e800900420e2400a824701e2040c30e89e904f237bc7058593077237fa078c51502d60dcc1df80f081fb03f415c809681fb0a5c004809701fa040c0ae81d106760d0419486d30443080c8c58177044232849fc82c988ae3332110c3d906d231da0aec009020600841c480150d7a0754273861d04f2382a07ec09701f31454217837301e1025e0048021071203f2004cfe100420a5c2e98297004245640ae80090d720474a0a82ab1c5e21d2004c021052e45640ae8065048a025c07c82bd0392512c03f86d111920b9416e881b01be002207cd4bb104a00841c48297002a187476e86c3105a20ac41a87d50fd23b843fd82c904422ae4571857d085e43ec768409780420e2414b815d297603e404b944a82bb019407f81e302b9088e11181f704810cde35b82270b4a4e646508c8681ff4dd407f41ef883a0f1a0e2c22f0389033e067817a838b0a5c38294590cf61694831404d8a2a07141b783e104d21022010c609009a00840f782ab80ca133c51c4021809a182401081ef8572007c07e4021809a00843048065052e52ec79a944b03920ca404b807f05563bfc464807b09763ae40fb80cf88b2008a04bc31d00ca161430e8623172a025c1ab8b710e7a2d9a026c0210bee182400f801503de52ec067804d05fa187413c89e90c5e20b441a878b0faa1fec19b8aab159a258423484531b290cde30e89e905f625ec4ab92450b2649a217ec707098e144421c85390ab5013617e822f00990bf6a0a811d052e019435c9229047e01f41118f50819f52ec01085f70c12007c00a8825019e187413c8b0b0d8620b43ea8fdb05f62ae42138aaa819f17dca5d8825052e07bc0108609003e0054168812b1042187476e86c3105a20ac41a87d50fd23b843fd82c904420bf455c8acd15c626c42be821b0f26110c21385230e761cd4067905084431f5430e82210ad20b9c2c982c508d10b9e3ea878b100a165493482c308be208a164cbc1173e2ebc2918fc32456154a110cbdf13e63d4c5dd41ef8042182400f8125045e03e402680fc8327131c9da8539072e167493a8685044103f62c28c29172d03e6a5d801f002a039e30e8623172a2e5c5b389c917d22dc2026c6b9003e50542d291fc804300841648021009a135430480ff052e03e425383ad076e0f0c26080fd047e088c28b8edb08f2039c0119063202103f611781f72976145c00f80150c823b6c23c80fd1ee250c41ad83e5063a0f3c41e8b9481f3008414b851701f21ae483f844b273a0eec1d1836b01ce12846509229047e064ca3d40f980420a5c07f804d0a2e03e40f78223049e0cdc11f40f9804201340fb81ee809b01e4101806306f603e4026424f803a0ad411193c683df1be4a4e40ff80ca4cac26d913706f60dac340868508a24fc4650822303de08fc127910d0d0d008601081e30a2a0dcc00f82e7245201f407f816b9ebe35340b542e78a2a0dcc0fb82031db61cbc07fc3bd01e30f742014021803e04940fb8203004214247128509089a103c05d911c8043049411d8203052e135400f815d00421ae4260844b043211cc9ce83a3201203fa010c6090bee1354092823b02ba52ec00f80150b0a20941e780f1094e1b0c41a87fb0c3a188c1ab80211eb62722078d4bb024a08ec2fb88250c120574117820303ee07c400a82e728be0d741c880f1063a4fb407e8474872316142ca85690c3a1842173c297043103c640188071dc220cc37080f10d850576092820303ee136c52180c384ce030c76d87a881870a5c346901908d611c40ae80c305ce04647c14267840607dc76d84770b020e4480841e38a2a0dcc03284db1a6611cc22780e30d021a140f18ca1044608fc1339292846b134c287801f06e63d7c0b582351d9a314a343c4db01de33ea322c57b0c8a4a7a012c645004919060fb82030d7e32822ecc01f0421163e1f083690b024db2164c3731fa508461648211015e0ae453142c98592298c05781c9216e2e5c05781c914c60b2485b8c408593298c057826b83920b2428c807f033e0a5c13587c48593072428c807f0df64cf4778858309750846164821105f2188c480419d82da037c0ce45838a823b0a25dc51923ae067c06f817a88670f7420989dc87d71bec79089c087a717dc34342bd852e297a15cc3dd085e4fba155c3b7077a46f2135d09522c501ee075807a845b3e2411f41f5973212e425d8aa482ab18ec0aa41798b0629220b9c6e90579048e21d874e815f007c05785dd0baa))) (q (q (ReplayFast.packedGroup 6 0x189c70888bf117a2f64257883d1dc64a4478b828703564e8215aca6714d6293490c8a64841b0abc00a942d001207f45e686930d8620ac770822d15aa2ad49b089e515a618a435b85f725d60832157d453055d0ace5708621141d047e521811e8563165ca2088dd06da278a08ec11d05da278c0629034855f0a3ca16859706ea0ff2147d42d1155027618e809c851315d49ef4285850a0bec4d686db15810a164b689810f8e48ac68b41fd83fa2b6213cc6c3105a1fa413c8dd3055d09e65ee89f116aa50d45fc427582c63232138c0d9218a2882136c6970d2a2f3a116c8ab05f60802110c53b171507f64c382fb18490656291807c826328bc16f85752136063c22d89e280fb1544442925e80f327c456c80d9177101064538f45103d00be2c0816d20c6328403c8270801300243bb802e801300bc38380090b0a50b402081cd1e7622aa020d42d0082007c004807d0c3a09d203ec009005e50b403e87071d4a0ca479d81b9063a007ca7e8297026218745ad4131824618744fb412382461c540f8827304da01bc124818b214e0c22091c7890f1e1e6c3ad830903160924037826e80fb50b4173402fa8a60024a168181005e50b4098402f805e002403e942d2316060204ed46d20ea1b7c177407d824601040178009285a06040e8801f0d720e3c081858f05ca0a5c0fe8f3b06761b4c0bb842f07ba459c110822d00fa0b8c16e92f5004500be017809d0a1a06540f0c705053a42c433a9458832b0654a168278832b50b404e813180120a3a04ed453001250b40c08041024650b400484e7003e322408181d5013a319c017850b02620654822841f082237dca56881d1c1a381c32a835d03c2309a0cad42d0b0a0aac19d413187c6142c80d85010cfa1a04342947502620bba04ec04103a100be0918041285a00242c282b1005e430c0c090c3051100be15894af0a8a50b40ea84e7076233a40be82b30e0a0a7496886d70c76511c75d81951daa377413d8285058600bc12c809c85670ac4a168585030250b414442b1a85a139c0ea801f0b0a040c64482850a8a52ec27c88aa850b44941d88e0884470c047ca8f92836b0acc19481b4824750b4091401b803622ca04bc6b70a2a007c12783730446389404b8478824701040048285056a435c27a8321063a0cb40919041056221143fd861d182a263c6168be5103e27da158c3b105621874616432185ca0a5c29742c38c764a8c24042b58012514c0c042b1913a1b82142c009050907f615a81fc85570a5c4554285850a1a3428b90b1051f1614144c2b911550a163468517216206020a3c4c7028d099e29a83db1fa9093600f84bf0efa0f02111c5f7044e1adc00b806306f64f1c121868525f1025e15b80b9023901060208097039e007c1ce806509c20f9c3758160840f2b842eb8adc812f50b404b94bb09f20b9a04bc5850082007c04b829d18ca435c3048389086e518c906841d0cc9025e020811f0b0a06dca168009040e025c30e8c14812f007c004812b05a20c04a1682e7052e096403287970e421e543c1861d030230b45f28e19184e07844e585230e7a0d741b18b5b0642025c02f828f0a8a353a103c0092995047e032801f05565054267811f13520e5c6fd9284836f019400f86b7066e321c2fb8399275a0a2437f81b680f7072403d41e5870227920f0c56900122efc60a8ae10b0a38645f284430d4246b43e987db285e2d6c15988ab0ce2081c83d82c3236630b20e2cacf242e2ab2020c4d7008103ce6958db51cda39e41428e808083276c15880f300821c140f090b70712054c6c981c503c907860798585053a007c0328c650c12078410940418562276c12681e304460dac1338040849b0934173c00905cb161445542cf8da60cfa158d4531a66093413cc0090301048e2bd8122849b13747a6422381c603cc5438ca127f23562103c2b3065e41ea0fec1f71ab1063e80d841f237d05762fb818e828f1c1c22988d280b314d421a91708013007c00480590c66435c4a34059801201642c282fb017e435c100411d844e4b2a08bd477121248244804059803e0162073c8c516b9016602c81cf0012161407384a7023a1444078d0c307fd039e02c800901ce135c00a815d03fa045c078814683fb189430e94af18aa03c4539415d80b252bc00480e709ae00542838b4302ba45bc41687d50afe081a0aec6250c3a31544578a72823b073c383855f0822318a078c1cf087a1dd420f92c88197049437589cc80b300242c2862500b203c41588a41282a319406580fd808e084a078c05901ce002400a80f101fa04740a390d7022f188c3128585128e045c51884b31335051e312861d03fa18cc52d84b3148903f607e86250c3a051a08ec4cf023903c602c86250c3a039c0958009002a03c4a57814722de09e441692d10faa081a078c0590c46189430e80e70256002400a815d028e45bc41687d5040e4b4407890d7145e16144a38f53022d081e312861d03fa18cc5288f53148905763598740828f28f486b8a7280b3188c31280091486051c0ae820700b20932103c4af00b228ba0aec6250c3a081c2578a50828f002452186250c3a039c095801502ba52bc111916f04f20acc9688a51028e296a13cd16f105a1fa431280f104f20a741678a571496289c294941a859f1a4c80a82af91e620f213cc6250c3a) (ReplayFast.packedGroup 6 0x2344448415d9bb61a0c09b404d854605940ae8be107a20c3c1249030806707fc28a804d150e00ca0b8c29b1e69057606c81650e2a1e3484b412d86ea08f48188e5f085e10cc2e18404823f110c34d8523095227940f293c11082210c42287d50fc21fec45384890aa600d4409838706cd04662548523088627949e08841108a1f543fd812d2255043e0f9801f15090406416882b0fd23b8441b40a7814e1c6c3e0907281ff0c4c87940e59ba6043a067c0691c09032e14b82051dfd030e00e8097802e084a004c01f001101fe21a855c80a34c94257864f1e2d00fe28590ba802b025c3e3400980a21bbc028801513d600fc00a805121f2002403f812503ee080c0c9407f85fa00fa004c03f002a01447f0824d228e322414b8707067a0ca41a081b9063a002456b89ef02462d4a00ac05121f200fc08f807f002a30a4609401580a20a5ca57803f0572002435e81fd0d26088400a904108ba0adc4e787110e3218bc220882d105620d43ea8ee10ff611a46ca8284813b06f44b6407f807e0ac403f40979e8a3d0203fc07f285a074a03fc03f023e014401f807f057241040048c0b130a27bc0de842d1396462c4ec407f9f5a0a5c380834109a2074203dc5fd071100fe01f86ef00a100fe028807b007e01943018da680f700fc0288fe100f600fc095800905a2030c04b807f18122f6445f8b89184238645da94af002a4f4436184431c22308c992883d105a3c5c9488735050e1f5421281ab016e3e3203fc097018601ec01f8051066e01fc00494af0c3e2e3203fd4df001218f4004849500ca027414b807e813b0a4c2548bb680ff148c004807f28960c74a0e873d16d901fe00480cb00fe2ecc00a809c818700fc02880ff012e01ec01f8051018604940e940c389b601940fb82030185025ea11803e80f700fc0288fe100a200fc03d8096819701fc31580152649025e01f805103c6002419b9423295e0a5c04b8bd915aa27b46108bb51846036400a9240812f00240658bdb17ba2094149809681970024065829300fe3092065d1f90012032c6128bb900f20404a1540cba3f2002404b807e813b110c0db852314e9025e00480150d8620ac77089cb012e234410d86810cf6027203fcc0b15ae27bc5db8c1d01b24d8442f88a680f7146403f82970392512c03d92291192067c19481f701be033a04bcdd304f2032a01fc05121f200fc3d98051001252bc14b81fd1e6a039426a89cf012e074a072c0090f661c1c7528329052e0d040dc8f350a2208d413389cf012e2f6c4c28bb7095a276201fc05121f200fa02cc7010d9100fe02c8051001250b4a5782b9044200fc08c8bcd01ca2f6a01fc2970d6e4e640ae8c19049e328401f900f09ce0f4c20981708233002408c81fd02f200547858bdb183a108c0ca4221959225dc17d8c0a82f304640fe8147119645bc16e8523106a3eac11041478c3e2e2a08cc3d71841039625384b11e9a261202cc051295e0164a1680e5040a180c66240e5801207f40e98009002a0f5c5e6916f106a1fec31e861f1601016602894af00120164a1681d50efe273c0fe809718162f6c4f789851f6e11b204bc009002a232c92082b680b3014414b94af00121dfca1681fd012e016400a83d7179a18bc41588351dc21fec27a8bcd079e0a14065d25f180d01666058bdb13de26146108c1d103e22149b040518232014413684d7039e0e7441084e100ca032a028d4af023209b4028829d00b21bdc004883080b3435c028c1190e0e0ad402881cd00b24c4c0bc4051823203940a3805081cb0ad408c83ff00a21ae4126838f02060e340bb828e80a309b415a805102320ffc0fd870701ca15d453442b582320ad434593db056a0464301820c856b09b400482b507ad0ade6768aa6856b00243108586855f144c077837f29410a3e15b82c8847708ec2cf426d84da0a746bc811884db04641478a2b0c0650b410683fc845b01c460d40e5a5620ca4a3a80e4841b10e44068375186a3be2098c5fb0e0a10ec1ba8591072e4dca08ec62115c10466a29811d023e046411682ae823b046410682af285a08b41a7811d026238643108a40826309b400a86c3105a1f5415a8bd102622eba15acef713a508b611682fb055b2b343108a06845b23d4310897a841b0ab408cd4af28a604620dbc6930a4649048db929082630c8c2cb4119836e0ac408c813115c618845084131855e06dc08c813114aa18845f3413185f604744128015095e1b0c41687d5026226441a78a6106ba165a098ca35023a209400a84af0d8620b43ea82fb02620d3c2cb835d06ea46b45b541318c4223f208cc2af036e047408c81311572188450141318d2600542578523107a3b8c948831d0c5206e42cb9441287e0cec1be836d04560bac884411d8d161adc9cc8b4f044e15cc08e944082330abc17d81b70262046431086271dee2dc208cc6930c0600542578523107a3b8c9488f170c42189c18e8287037206ac054838d06764f9408c886310c23fba098c603002a083452888f1149e0d3c3158a3f1dc6405430f8130841b1a4c00a84af0a4620f477192911e2e0c740dc833b0c06193c1c693e5023223e20dbd453055e50b40db811f0012161c116862115a906de1578015001208340db82c305690b7656a8ad9156a486456942c380120b0c3108c228587002400a82f30c42)) (q (ReplayFast.packedGroup 6 0x180c07f83351dde0122047c01100ba0d2402a80650836003c20f8d71014e1d8c04784cf25ce08e41198d3b2872350a047c12b02fa02342a38065001201b420b81c9052e02140ab8d15034e023c0e08335013602540c88cfc814f3ea465990e31a8608cc6b74095834e01946b88417039204ac0be8297012a33f40cf809b0a1a07042a2875f267a42440f682811a95025662481990dad023e6b8812b02fa476c6a98545050e15547c381ed0136352c67e83070322348a02ec0650836003c6af80650012004400781c9025605f414b80a900ba150c99e841f010a106c2a08157295634446b280df034e05ec0e08d210ec61d7c39f909120560a0469f8eed1a910176054806500120044007812b02fa0a5c20d805d038202340d3854f1a223584247808480bb106c054806513b600240e4812b003e1d8c3f2805d010a123c23e8ffb1ac24b9c2a784bd0c0608449d9863480bb1d7c20d841f1aca04ac0be815f2956344427084cf034e09e42a290911a4205bc14383311aa1004600784170022019420d8d5c802301740078417025605f40048065099e359c6b4841f0a9e35b404680110ec5017614b800900ca02140078417025605f400480651ace344c05481a703821d8c008841f1ad900463fe801f1966350411980a71ad5003e09581c9082e01747f587210eca05f4008808d038206940d4871d0e4e1c6c3da800f00ae0a5c004808508fa1264267907721be124c24b811b083e4b9c0758233011e510c04a8ebf1cc2334c07f8f82812b015c0be91010a9e37649fb8e62811f3aa40478c9b1d9e3b2a047cec70a9e3b22008c12b0392105c02e800f00ae0a5c0088009010a133c24b841f25ce3a1c7488233193639c2008c12b0392105c02e8feb0e361ed400780570022107c0e482970012021420d847d28863a2a008c17d0256072420b805d1fd61c74393801122021c6c7c787b5001e015c14b8095001202142678497078e4b9c0478c8b1f2e100411c8233208a39a473791f11cf102560958feb0e361ed402b8297288611f40048085825240ec00b8138802304ac0e4801080bb02840528e8d0023106c20f8e891d2a0d2400887bf0e4a017c002802b105239ac1158e72801f015c20b81c9052e055c075800f014202640528e8d1b7602141f6841b083e3a2474a834900221edc39683d48023378c8718e7304663a4a007c1c900ae057c0ab8417025605f400f8feb0e361c7439187b50e4e1fc4008800f0322107c02e841b012a3a346dc8e8700123e6c74183b71d1e029e2d486510bc608442ef4095811e009c88080751d120fd41a48e8521c60edc749408f9b6e0d2464d90e31b6208cc6df400f8022003c0958feb0e3a1c9c38d8749082e07240be8297012a107c05380cf0166023a067ce57220236b2059c05d0e92013c0d6816721220c1414081ed1cee44046d940a78392067c28685130a321b5402b815701de03ac06f815f025605f400f8e8d1b72395470f80091f36059c267838d1d060c142a2817307050256008800f02563fac39287d10e361d2439d81c900ae057c253815701d6105c28e817d052e02141f6841b012a3a3472a8e1f1d0e10a40d680b30ede05a42418486812b0a5c02b81c902ae03ac04283ed033204ac7f5871b0f5e02546459044812b0d241ea401182563fac39087650e3a1c9c38d87af0f6a072402b815f094e055c07584170a3a05f414b81c11376069404a8e17083e106c6f380111c2a0214a41944307da16cc9c291ba812b04ac7f587210eca05f40e0809513761c74393871b0f6a072402b815f02ae105c0c8841f0836004471f8e431b4638ec7cd8c9b1c6e38b41db822b1c82029c7154011802236ac6d083491936438c6cd82331b51004601380751b3e0fcc7238e3d0692438c1db8e44801f04ac7f587210eca1c74393871b0f6a015c0e48157082e05f420d841f001e06bc0c88011137606a46ce8e31220238ca008c05d002206cc70f808f9c4244046cc401180ae39ec73c80f30692438c1198e7e801f072420f841b02563fac39087650e3a1c9c38d87af00ae055c20b817d0382003c0c8805d002239ec73c8e7d1b6a0d241f983d480bb3a446e0802721fe3a52008c04f050e1d348488db8801f04ac7f587210eca05f40e081c9067e107c20d87010e4a1f447da805702be129c0ab80eb01be013c20b851d052e0a740f3800f010a033c1f689dd046601740088f051c0a38a202ece7d1d0239fc328842a80233fac390876503821e5c38d873b0f6a007c004905105aa0e341db801101660c041428e591ca6176c7f8400f8346023c05081f3014a0a3c16d800f1cae3a243d3805d044648bc81741a39fd61c6c3908fb50e761d940e082b10506174470f81a31c390ac670d902b1ca1033e06780a1014a39ca067c04f1fd61c847da8765038239b472780cf1ce90a3e05080a51c410a1659c8211165909e63b0874b0ec61cfc059876f02d211f4136c4e90a89099e209841f0ac1093e21a8397098e0f32126ce5f082a49c211ac68b0df63bba110c4470a52416a10dc60122b5084e303838883ff270c51192e515ed07f62768b6883e702940508e7c834701540368f8a8177068c0cf80bb28e504be4e8812f0a4d078e00485d881cb0ec42ec80e51ba62f720e8c4eb250506de0ef801f042506ae257929a8327187459741798a16) (q (ReplayFast.packedGroup 6 0x29c00484ef003e004c54280390176034c0bd8d8502062c4c582844322a61f4c3ef87dd0eba01bc05a87470e0e169c2d6942f15d21c4c14f82c100ae058ca0681850372469c09983410462379202bc0a70b5a02ec00f8009150a034c589831b1db237ac02b810a825b4cf413a8f1080af1c1c02b8237068206e42ac8df30291042e05d801f00122a1406980a7181e2fec6818b39052e050c2eb812c816b002470585a70b5a1c4c6f882c123be37b2037c01f00122a140698b1309de123408581350266062c037819f082a069405a83a5075604bc0d141a5874e0ebc1d0852b0347101457b419f80de380c68283bf077238046fc83f91df22bda0bdc80f003e002400985a10eee2cbc30e8284825b07fc1068b2e822737a42d68de48027203c00482f905ea00e405d801f157604340898aad1912040c8a984ad20e21f7428e8747025a303c00f803900122b840098d7f02f606361168a9c8027007c0048da7024e004c6f4417b841a05ce30e8ad6825b007c17c82f501761c1c0048057029206e479d8d7f0eda000c0388a9d0a2248ea089c01f05f20bd440785a10eee235a05dc0bb05ea0be400f89b2817700244e182fb003e269202ec0d501a629e201cc435001213ec8b880390a7a0cc201cd1710836105c0e685130e0e099c383801f13d600e48558eee807315dc26981cd0a2629240b6803907923e5c02e9080807300e405d40cf811e2cbc9d78ad6806705ec0968ac30d1600cc55581730fae044c9ed89b1019e243c25c8364819f044c00480ed019d044e0b987d7105e05ec0d180cf031a044c56d812d00663b9c3b9819f22f505ce0d18a8f02f6002454182a7031a033c0968ac300662aac0b98165136208d44d141738fd61e7c30641138c861abc08940cf95c6068c5478033155604b4561817b00122a0c18f8173159a3b9c067417380662aac0968ac3031a2b8c0d18a8f00122a0c18f817302f628ac4d88165196e4e044d1851d157214441ac40cf8aea1a4c08080cf033e1b0a0d1c17b27c628340bd868b03461c1c7748352834700cc773817b00122a0c34c81a3105a1b0c25183751345068e0048a830d3200cc7738acd02f615d40968ac315561f543b9835d0b32128c11e82390d8619640808ae2825b05ec0969441040a268a0cfc35d0945063687c817a825b0f8c096817a82031114080403382f600cc0c68125040a00cc4d1418d81de2b54019800902e628b43764033806605ee0778ad480670dfc0198acd033e171c561817b0319067e4ed8172806700cc157817280670dfc11e81730066365a0c6cab9031a05ca0bdc69706fe128c0e381ab08420f4478f4173801227e20b3c5f922b619ec39841138ae61b947d9910718f500960b981670c3a192c012817b033e002475e8b0d08860694598801f14fe068c38c85d5022602c20d2c01f0c3a29fc0d192410c9a195c7f0932d1645068e06680d9251a26f20cfc0250c3a002457f419987a204da0bdc821052500960bd81730d32059c35e861d0c96007c7f082932766347c37d8f3b03720bdc4e080250c8e19ec00985be82f705cc0b3861d003e3f849d9861d00a24e3a0b9c6210c3a007c50480092589059e00f816682d311145b041678c3a023a0a6c3870ada16da009c7390025028e05181d700561dea062c14d203a049c062927c82af007c552815700122bf417a92d912a1055e5d8800915fa0bdc0ab415f981e0efc3344157803e2a9200bc0170576376c040411b88321e6204cd0470132413a07fcaa1038901d604f872b00e903ce63586d681df002410840eb8e0217fc7f940b3a4722b82053c0ef014e2d6407580f327c63072053c0a721f203aa053cc1d01e602cc0538009166a0bd49ab898a814f27d400f8add01fe03ac0048b351fc2029a07fc11b177a03fc5fe816501d6002459a8c110a5a30ac00f86fb11ee2b7208dc0ff17fa03ac0048b3509aa30442968c2b0df6364c5c884f70c3e309a07fcc1d01fe250c3118b9081ff3074079c61d184d03be0598009166a0bd45ea898a81d703ac60e8a6f079615d453786210e62309a075c62514dd033e32d94128167007c56e40a785ea262a04dced927bd02560f881b90eba1e441638009054228b40ff40518a4606fc028408f80124bc2046c523234a2792042c94b1322108c4bf405d88de403202ac90b121a175c4874049895a12a44844013840e2b5a002c5b51a024664009800529d60e2a008c0091795003e20884170392003c008800900ca106c6988d2f1a5a0d2420f8d39009234dc11c82331a4e50e469440498ca2438c2d48ccf0f7a1764018c7f10bc5004620f81c90012019402e801100621d8c7d4944308fa47fca418765011e02a41a48055083601b40078297010a01240468fb9034e34748718d1a811b00242d18fa900ca023465990e3050218fa046c0090b46105c6bb813d1db208a40f4861a80931d8c3b0872d0ebe02a402a806d04660edc02481a71eda02342c58d5a811b1d8c7d494830ed21f44659862d129a34f2024cd1d19663432018c08f0152004402e834900ca002400781c9025605f414b808d1ef6153c0d481a7034a0124267808502ae342468e819119ee0fcc0188fa91966438c68682331a3500c639487cd0062343c21583b7043d0126032841b13b6105c0e491ff02be05841e392e7189634946aa90770932) (ReplayFast.packedGroup 6 0x45e0908055122101f6481890500921b64a3b89091202045c21187f700fa1f54486813b235a49ac48540558b0a240c48486d9121e3cf448294770d3a0124221931b285a243402a88ff0ad218ac9b093c11082210c411880905b20b820a4c121235624420a1c90b02423cb448841359222176487c890a82431614097411d8c3e2402087cef7120101c63f9807129d1042e814859a820b2524a4088e2816b043c597403b8256002400f810b1afe02d456b81050c0604ac86b803a816b002400f80b50217007c87c8ad70dde53f205ac12b016900ee01c82f505f2007c570861d15ae007c01c82f905ea2b8430f803b0efe0aca082c6270075000e01c8003020a042c17a82f9003e2b3a085c00912fa4c7c00f8908820b1b3c26c803902160bd4001915b0d56257c789897f0d9e129c348915d12f20a844a88443023a0b54082812112ea04d488586e321ca25ea09ac8410cd6210a082c0390216047416b915b0d563c4c8ae801f020a048601c810b05ea000c00486cf22b619ec33e915d0e02063c4a0861f022625ea082c03905ea000c00489750a8a3ac41148019003a07740828ea3058a383a08ec03902160bd4001915b0d56257c4a884430d9e129c33d867d22ba25e4789897f023a25ec31593c112ea187c0c78940821700248ae87010d9e044c0018f13003e00e4484915d1596456c35586cf01d3129c26c8ad1159a18ac559810d0e021a240ab844327822afc79289e722a61f4c77086212216048450340398006002401c80e9026a042c593413580120bec00f8a7c8217456c33d8003001203a40858389164a187463e8b2282430c741b8410b800600240748a1d02161894591410b81d2000c00486270c422bbc0b38b2481d3007c01c810b024204b409a915b0d561c04004861d02860e240748b108287002416590d7107503a630e8009071216ac5418d9301d22c0a09ac6cf22b61aac0048b0d026a29fc07484d915fd04d6004915b0d562c348ae8b2b0d9e129c33f8701059a13640668aff114e04643ea862b257a2cb2096c10b025a04ce00f812e825b042c0048b2f0012189430e8a2307122ce2090c121003e04cc3ec812c8267042c0048121003e04bc59c810b0012048400f8193025f00242ec92f0825b00244768b3c8243042c0048f131662284c08ec00922ba1b3c3808113853a057a085c01f0226042c8ad86cf0cf60ecc2cc410b8072002408e90e102165104102862713f50476004803905f628b46bf90e10c4e042a089d0e1229e002451689de8217002453b82fb15ed03a625b85230d3a480c06287d502664462062d157240500e601c8009018a36f449040c5801203a201cc0090006247c48c8039124e3c4c8d789291236031449080e98c4a18744748389124903162918443095203142a887f70faa118c069c35d209103162c284a9018a07941ae83f70bce047c49140c5884218a432792b5124900e600f803881770a743348009094618dc03fc3b517f500e600485d9124200e44fc90f921ae23a431389168073188430f88e90efe245a001c80f00fe00e4001894921b2263c4ea8003007201fc4a490d90efe263c04ac62111f501fe001880f007201fc1c4808f8c3e263a03fc0390006189c40788fa8073007c01c8009015e000c047807f05ee02540928917040a4ae48c285a111aa040c38b8918812b01fc001800900720bdc057808f21b21dfc492862111d101fe01c8009015e023c001807f0107435c3bf890f0c42239a03fc00300720024057808f024a01be480820500af189c473403b80124bfc54e40139912209a001c0130992007c01c80bb0012131c00180af05f60be404785a11476093c081805d0d8e27e401d8e0b0bb609fc5404003802614e400984c9003e015c17a8003087e10e4570861f1539000e01c801f002613243838009073e040c644805705ea093c03184c70176156c2888a9d0106000c0388a0f052e2c1c1cb83c5093a403c090405780261324004801f0e0e015c9678ea5167218846bf40578026131c02b833300fd015e00984c9003e0024127803b007202ec54280d30e0e0d041208a85098e10d41cb8539231203a4772849d0a0e14441ae8b0502422c7c8078467012a1f7201dc4c70e0e00241188341072e14e424e80c529b1004e00f80570026203c03782f50076283c12580c711ad00ee0378057101e0bd401c80bb04b200ec6448103031a435c08e403b8072143c08584d3087200ec0b5410b901e01bc17a80570c4e2a72037c4d500dd02d63128d7e80df002402b880f002601bc59786251446092c044c61d167101be01c81030012015c4078a850176034c00980c71afe0d14939808915ed015e0098039101e02ec00480af05f60be402b801f14fe040c02e80c7246e49cc4fd8a7725723a6a02bc01f05f20bec01c8009015e168453f401380720024009801f00ae02bc17d8a7f00de168453c406f803e004c004805705f629ec5408039015e29fc5f5880f0176454c3ed883524ee28ec4fc4057803e004c01c880f0176002405384ef150a2c4c069817b1b0a040c582844322a61f4c3ee8ee10fbe1d740378057016a044c14f82a302162ba2089c44317a61c4c0f8856921362cba085c009162613bc053812d167a0c6c18c8ed9063a049c6fa81130b6a121437140b581a600240b1940d030a04cc6f44057901e))))) (q (q (q (ReplayFast.packedGroup 6 0xec301812e819f007c07183790046002434680f5019e17640bc90b10c3a05ac9ea828482f3038c36980f50012033c2ec837920820a5c7b181d2819f038c1bc8023003e03d400480ce82d718740a140f581c6008c260800908961aac0e586d3273a1c7c1d186cc81c74ccc14b907f00460fec10c402380464ccc2608ea102d6038c369844b01ea1eec7a18009017a3cec6508f0f072607e4250416b881a10546ab4023804605ac7a1904100121b4c79d8f99066637540d8833082d705e4167802386d6112c3dd939d01c6418c0b5802282f30dac22587bb1e8641043468f9922464e7482580e304de09cc0ef802282d709449ef4169832e396a098c61f0c462cb202ec28d00ba26e406b89a4823f007c57140b18aa60c740dc914c813b29fc06c89bc81332ccc2ee80b080af287c2ec8a22807f187c02b81310132148c08f809d007e05a43fb8841103e2d2c30e898128462caa04ec0990bd6047c2f986a90af604c404e8165286a3f2c3f586290fc217241c2922d0bd102762f993190be6148c34e91a30c3a2c6418f85f5013a226a0b4c05702621fa430e943517e5047e04c805700a2029c09885230bd6047c4208b4b0c3a059e0048b2e823f01443f4861d286a2fda02bc131013201440be83050c564d8430e8841108a1e743ea87e90ff650d440f811f02ce2edc5fb805708f5059e0b38ba312da45cc33e86ca82cf05f427a817912a619ec6d241319dee02660b3813102fa148c23e809902d605a45a5416b8c3a2e1c4058af082d3211430e87fb170e17d458041678262148c04c816702a22d942ff88bb00b225148388af282cf04c40b3815102d23f0c42287fb103e17d449d416982a20c7c02c8aea826301440988099014e059c8a88b6882cf148c34e84a902ce1fdc42085510c9e1b720b3c7d524d646b2098c0510079026631593610c3a210442188450f3a1f543f4882f0ff650d404c881f023e04c45bd89491716507c5b441318c5618749b088410f3a1f5442287fb023e207c09880572355047e29184a90886047c2328fbd0aa504c65b1813112750536354824c81331a7425781bf0d8500d60b480990d5224cc01a8935029a05ec498414d830a05a404c86a90d8a24cc01a89350ad243940b480990d5a24540b3816b030a1aac05d8939125a007c02a82a10d22279442088230886015c495409981324c6c0b4409982d224cc01a820f126900d60c2816b0176059c49c8169006a148c266892c806b059c49c862b0d360614253816b017605340b48851109e497c4208843108a1f543f088090ff6187c02b84cd125624b44538553088646b404c8449006a4f043d888230b72076c16c870e830b46ac0b4416b8f6605a20b3c1670c1605a20a6c169029a05ac0a8893082d705342ea816902d624d42eb893300ae3bf20b5c5d502d2053402b883882cf3c4c0b4414d82d624c449585d502d2007c02a8167126a1bf437a8e3912722454150869f029a24b43d98185017505360a68168830b175422184a9257a1f5441185892359059e0b589310bae059c0b4416b82f605ac49a417b80fe05a20b5c169190218844754169926e007c02a80090729059e98d893280ff0c442fc90490c6e0a7403f81d0829b1bf49c140998d420532013c0270131027e04f910082bf142c2c1414994da13ba0a1c03315c104ee33d8354826b00245e24117a05a21042c6942481d3047456780e921f2045a08ec0e9023a084c56641318bfe22ea090c31d16810476074861d21f22b22087c7d50fd205a2074c10f159e1c0408e81211596182c96c942d039646ac789805501d229f2090c10f26362b3a08ec10f159e181c77a84e50005043e1568117021e427208bc1e31591043e08783751529043e3138a0682171134783916b0bca0644a3640d3863e4e0205dc01f1516034c5a692d90175034e0048ae5003e255205dc92f00120bd4572402d804e00b46eb40b78df63cea05ad289158902a605a8a2281074dbc9af40578106015c26c84db016e015c26c84db01521e044c240a989b6136402b80830d1a02a205bc8fb0c4a371c4c240a98c464c144a4408380ae136426d898f287a275203ec2c700120a84493406f803e0bdc02a405789b650f4099405580aa0124041890a80ab01544858049809204847ae891080ab01bca20404980ae243c02489110242242c77b811c80934cbc024890100ae187c487404987da01f44898055009202a448585ff101d02a602b888280ab02dc48580a90d56015c489860b277e015205bc7b901530fb403ec9110242043c485405780fa244c02b80a902861ecc02440a98dfa28ec2fc87a50091015e03e8913122204844858a3b00ae012203ec07d122204846e3890a80fb054426c81491215015e79689110242242c2fd8a3b00ae36f40fa40579e5a2444090890b0bf6015c6de890280af1c1479689110242242c2fd807d0262240451d89090d1615d4824810102160db44839177026a015a03ec5fb017645ba024c90312121b6448294770092110c03e81170dfa1814069890b0152118c3ea92bc8153181437e864b08861a74425884906be0d8c1b089011e8e4af431487d513ca02349e088a7108a02dc3fd8553015210ac3e6873f0e1a204c2b582a881a7241495e87d501a646b208bc9051222048448585fb01a643940f2407d822e242c487808300f9) (ReplayFast.packedGroup 6 0x35e00f8ac3012b0024994408f8106025406b808f21f252ec2ec809081af02540418f5d21f2032e30e8bf6812b020c0478f5d012a02ea064c1fb0aea046c80540bb8c42297204ac2f70012024e3108a1a81230bdc58c408f803e187430f8ac10b2e0dd4549408b85ea2c5a02ec25b00ba0bd446d4089929e0bd457d4083810630148d5801f158e00245908083180a13949be40838106007c563408380124c9a03ec07d04be098465a407d992a097464b406f9a8a358c2da8d7680db04b4037801280d7187c610406982ae2d7c2118ba6809b00ec009401b8d3e486a009c013011625f2009c01f00aa01ac01a801303e201b400d8c890e2a1e3c3ed88e312b201a44c29453131e0134453897312ce187c8c589488037020c03688e300d600d403489850d16007c02a837f0a2a171c4b9816500361e24798879b202e092481884d51e120f444be90c91325006e00f806d003601a44c2837f002607c402a807d019a14cc8ea401380d2261423f808900d226142ba923300da01a44c2801f020a3e84009408b81121c1c0368069130a1a2c00f87790dae04147d0850f0025022603490f9130901b6a29898f00d22614036894901960252041c94900db514c047406ba8a6263c034898527c60252034d45329d9019e32386ba8017002c00485d928a6007c35e80671102050c87c862110e1019e00580090bb2514c00582f71126223c87c862110e5003683181368017002c3d9811f00d621dc006808310de002c383806900da019c36b88870a1e22c445190970fce42d2006c68b001901ae00584d5114602243d0806b113226fc089406b8106002c383806900ce01ac182920b061a0c3c445831d054e1a3c44a888720ae3d3c064833d1fa209946d74089810621bc005870700d201b4033875b0fda42d484b888b11621a3c3314083801628ac46180830c3a2332041c08302e2002a041c877001628ac006c6251185002e034806d00ce038c0448083116205ac43280bb1146425c3f7875d01ea2264005801f0656222c85a91db10dd002e07180890106047c036806901c6022404188b10176228c84b87ed108a233c06b816b10ca03d444c808b115219bc44a869f0dba18a4a09831d0fd611149ca80912842003400588770c4a024c2b888148127024c318409181c60224041806900da22c405d88a3212e233c3f6884501ae497ca2988cc81170224071808301ea226406b806d00d222c405d88a3212e1fa43fb87ef0eba1fac3f0844502d6022c006809100ce12a47e5869d24ce519c2f49385019a197c44590b503821d8c7d4873f0716204c2d7939481eb01b403480e30112020c45880bb1146425c3f787a32416047a06bc06d00d2038c0448083116202ec45190970fde1e8c28e851f0a4222a44679353003e2264905888a8177038c044808302d62194458806900da019c271888b0176233c514886f01ae061c29b8753088e3cc43cd88a909e2482c358851d266e226206bc08901c6020c458816b10ca02ec4678a290d1a01a4036806b0372035c2798ed709e21104454851d0a96131435880cf26a605dc0f58e5c81af038c04480830176233c0b5886509c6222c3f787a324164cf444c40bb81c60224041816b10ca138c44588b100d201b403390c90a421fbc3f6875d0f4621149058899017621bc0c480cd0012225434f94130dba0c74314942110ee189431086271186233444f85fd1d6902ee0718089010605ac43284e3111622c4034806d21921fbc3d1920b11321fb442285211e862aa445488cd1f96188492f862910ee4a740c14083803e46ac96c80bb010600ec26c8854810746ac25390c701ae015406a886b01063eb443e4083a356129c036806925e62204266805910fe020c43d40d780da01a484b87ef0f461fac3eb91ab094e494c1ae87ed218e11143808689225a03649058851108e06d4777884d10a64bcc30f885d10c6133444b88570ace4e1a05dd2d900762162044c0e3116e22b479e88a5088e01a4036801f09e604743f787a3241602ec79b88b92356129c0da801f111a047404488a5098613440ab885b01ae431a044d1ab094e01a429493110111038e08591ab02d602240b5801f23561c0434480e31e4a03d2071d1ab0e02529c0bc80e3235601a403380d9216a1d5c3eb88a709ca133442b4179a356139402a416b803e00ea085c10b1186187446689430c46227a085c10b10de143494188cd02d6032c30f889e82d7042c437850d2506233431088768217042c08fc01f1115042e08588770c42189c46690d7113d042e08f810b1145047e0348067216a1d4c3cd920b11320c54089c89f0c464f8c461410b916a233430f889f062a042c1bf861d118503d6272884681c7139442a408989ca216a01dc00901120bd417c803b01c61bf42f6860702263bd2071c08905ea0be401d80e30c0243e410d867b213e268a071c08905ea0be401d8f5d01120bd407a8ad505f200ec8d580e3023e05ac55c852309b22aac8388c130c660ae44d8416b81120bd417c8f3d007503d604482f505f200ec8d5931b0c3a2b4c07a8ad902d6133455a416b8c56038c04482f505f200ec08c84d9154d03d604482f505f23d7401d40e381120bd417c803b0f6603a2044c0890256182c01c4089825600e430180e305f604ac0048b2f0072182404440e3825600e4305812b0072)) (q (ReplayFast.packedGroup 6 0x30c3048239001247fc1db83ad077a017c64f8c391926320c64e8889000a1c846538765083e0a64651405f852e039402f8c3b18863114a448c5080bf04ac015805f0e363e3c050809b190a322c0028c90814332b4068919b19cd026e050802b0256017c39087650532026c6788cb11936335a072c6d50832100c34583fe8187019407840a985261702035c1b901e2003c076868b0ce61a24346868f06661ffc0e781c90012030c072860900ca08cc11c829718722cdc054806b05090396004868d001e1754076868b0d121a3c2fb823304720a5c0a48b3701ca02a438480af15f24a449db8b3081cb03c40958c9918de324c0d985d105061d340528c57193e10bc04340c38012073c07686d50d121a343478677029e463c86d911d0a8a03946748c6901fe0b1411c8ca2801f1a24347800f00d9026e33a94f081330b549b8400f852e019407686d500123f1c07d8099001e104420d84171afa0f2446f809a813303b400480651f8e03ec14b829d0ce61cdc04c409b8d161a3c37f8114813300247e380650d1619d433986790d1a19dc04c80e505d20f6c1f28415081a4b9c1e488df136a08a49b140998d120024345868f19de026c1218cb1018604a463c82d7050a02640c9409b8cea026a07dc0ed0daa19d433986770b460e642e792df0456104c20f8649083213f40728c4d19ae328c67181bb19b90396345868901c903c6347803b0d161a24097801281db1a2c34780f1025e03c4076829704721b543398677099e0e5c24d800f0822105c6be812481e31a2c14e8689055503b6344868f0cce01b206dc68f01dd0356622841d18a103466568ce70b6a334a020c0d5008101be2908445205901ae01283fe80cf1a9c04b80670d66007c01d80ed0025019e04b806700d619cc91e406b8d4e1acc0358af700de187c59c406f8d4e1acc57b8623094a2cba035c6a702e60bd4009806f00d502de61089f727862f4a035c6a70df603c479d83fc80cf05cc35386af014e061435986b10d222ea4033806b17422c4c15080b7227e15a45ed84a521f22f943108a52816f2dcc1ae83610b2e2f6a035c0670d4e1ac45d481850d6601ac5828b27163e2bdc28f80b708c61f4c3ea8f310fee3b5c90483d1022e2ce205bc35d06c2165c597406b8db2020c35386af014e05cc3588ba900ce02dc035856905421534009818100df1acc0c1406b80ce1a9c33d806b176e2da430f8bbf02e24aba035c6d9010602dc0b980670d4e1ac45d486af014e061435986910cf6147c2f0801301f62e2c460810f0ade15b403586392876184c76c83d1082a499c06d80d100ca182408d905d00dd045e3048660821f2e2c28f82a126f644fc463905a81f71a9c0b980b70a3e0a843588ba90d5e029c0c286b30d22180c2cb92fd06ba08a489f8f27027616c42d38eb0816f05cc03386a70d622ea435780a7030a1a440ab8b83016e15a460586a700ce2e0c252861f182902de150913f06ba0d842cb8c0a80cf19ec7c280b70d4e1ac45d481730d5e029c35986910cf609f460a8b3917ca308460082a10ad2147c82d83d100ce184a05bc6a70cf602dc7c2861d176d02de35386b102e6061435980b716262f24150861d17b608d44f0811703e218840968a52816f192c35380b701f622aa05bc6a70c3a02dc3bf8c0a816f1b640418173030a19ec7c286a70d5e029c35986b1003e043ca3381b9016d043e3fb87f50faa043c921813c82e71a9c00f8187028605cc33d81890c0643da0c4c01f0d4e0acc0c3c6a7003e061c2528ad6830f007c35390d70c462a720c2c6b10d4e061470c8187031218742e041898cf61a9c0c281870312180c84f83fc83131a9c35886b303aa081405e41878d621a9c00f80ff0d6611520c2c6a70d621acc0ea81838d5e2f52073c0e703f903c62e680f082ef05ac00940f181e2182c078860301e2025c30481d2827b27bc4d989e10752270a078c0f100124bf411486fb0c8e397c09e82450666105c378413d81e2191ca1f909b0aea43dc11b8659027903c678987d903a6025e04b90f901e1041e75c810681e303c404b80c98192510209ac23b209103ee33d8f8481e3025c35186471cbd025e04b83eb01f604cc04b81c901e103ee04b801f016e072409740978012025c09980fb026a04940bb817597aa0ffa09ac6fb0b9604cc5ea8d930362007c2ec8025026903ee2ec80fb1f761bec00f81b1030604d207dc6fb0b961764099801f17aa061204bd4b901f6007c298867f0cf6364478889c104aa05d404b812481f7150407d83e917861d0207dc7410df603ec373821c830b2fc4609413182622bc20afc50b1e1219dc0af41839b26009209ed27b04ad01b601d806c80df04f4037417b803e05ec01d92d912c505ee0bd801f156d05ee053800905ee2c3a019c6331412188401941798d6a44d41cd85f7275a1bfa0bbc6430af6441c30a4171840a291c86b862716d104b6930877f1f3208f2005c00b0f59047e005828a823b002c888411b80160c9208bc0d91a0e0b1a089d2bf014d042e22983970a7e126a082cc2513de302c2968b5281eb0c7c153869f0886148c7e184a9022d035e01d8178811f00ec4a740838106023c06b80f51802007c41f84e5007625c207ac083011e035c95d808319c2007c004803b01c72f54009405d80ba335206bc0d7094a007c00485d92771) (ReplayFast.packedGroup 6 0x2bb200cc00f012a002e03d800a801f007c0028ac3158a02bc560807b0016007c03d8a050c4e2a4a002d1ab09b2137c96c84cd000a0224041801f00ba129c30591490d22003c008c03b12b9003e22184650fa61f7c007852310da122c16a8038801f279c007896a800b020c00f80051355003e020808a801717ec2c8843b06ea3ebc1938816800b46ac96c84d909be133402a8aa301d2010455840018186000400580050da2104c7d8400b8002001417f4007813a2bfa000c00b000a53d40008007047e09142fb80f103e200145d6812b1fd61c843cb86d1000a0cf418e87ab0d161a3c004800f03c628dc0f1868d012e0024345868f00220bdc0748aa715b212d493740118d1a025c345863524de2cc2007c0050da20cf418e87ab14be04ac34586890d1a19dc053830306020a8430e8043058e1e243c78ee10fb6442c2368c25099e150c400400ba9ea00040078005175a1a24347868b007600447f587230f0a189414a4001800e1a2c33986790d121a3c61d8001001630c40788019029630cc17880208033001406e400b81e20064013800a8033006462194f51896118400e8c4b18921a346268e9f0a92055a013c001000e30ec34586730cf21a2434782a5029e30cc010c2d70509007600c94f50cea0f1c20a94f680170064066800129ea31240038c3b00a6003c13b8c370016313400e8c4307de105c623401d800e0014122800129ea31240038c3b00a6003c13b8c370016313436a86d10d121a3400e8c45075a312c0ad8565092e386200ec00129ea31240038c3b00a6003c13b800b189a02ac21587cd1966107c62840018032310c0078007187609dc02994f5189219546288027188e0fbc0008c37006e107c6264001803a30c407894f5189200646218027188e0fbc36a8403001e195462880050d121a3400087ab08fa107c07380d5189a312c242814f1865007607894f50032003c624865518a2001406e815303dd0066a7a8c49001e1b5400e80190cba313c0108027080d0066007801900960074617802929ea3124345868d005607dc01683ed07e6403ca058c46805b0074a7a8c49001e0064617804b0052001c61d8277288900ae344868f0d1629c40778a6680531a2c12c825d036e30f2013d4f5189227140074021803203c4a7a8c490d1a0e8c1db8c4b003a30bc0078007187609dc002868b0d121a3c46f900f28c6502c12c8c4707e651143d580dd0caa039c628841f02210076078800718760064a7a804b003a00c41348c3d03b2003c62480ab0e15007600c804b04b2011200cc00700bd003e00780050da2297c078400f803a53d40028c3f000e32a45d6800f00321c6c39d868d0d1e08fc02391fd243e02e463f902b18e5007607894f5000a330c61f800719522eb4007802b004e3184345868d0d1e0024014804f012e02bc00e80790042027412285f705a60bdc9378ad2804f001462c80190e3a1c9c7da86d50d161a340be81a100e63e6c013809f04b232f41f68cc1069a237c20b89b5198e01f408e90b9197500a600286d114be0024345868d0d1e00a405792b6805300240028c610d121a340148b048057001463080f1005600b40274029801200a2027c0430d1a1a3c344861d0165010e34586890d1a539c5db4029800a30fc01494f5175a006438d804f000e32a4344800105ae091423e8c730bee04a486d80a7015a31fc10b82151b9a047c6638387083632fa016c0050da2297a015c0050da2297c346809700121a2c347802b015e01e2015d4f5000a30fc5d680190e363e3c0038ca90d161b44344868d0d1e0024000823f015e11f4021801100623a943d58269063a02a465a926f1f49008634586890d1a1a3c0a18bb501b227b200ec4ab02810066347802c800f00ac00380091db2001433a86f300320074010404581e200c600286d114be0202015c00903ba08bc00380052005001e01880070bee313a003c5f7000a53d45d6802b04b201ac0188ce500e233cc2e28cd90792168c347803b1fd61c6c38e87b50e4e520c7f88cdf0686001c022806118bd01c6347827b0caa0a443c18fb5005b00ec7f5402b844a01ac01894f50daa1a2c36886890d1a1a3c03b809b0b7a17146728cf304f619540158ca50dfe484c07e802d19a2317c20580f300223f8c1fc807501de01c2015c02b0caa09ec1318fe2813753d403b822500d600c42d1868b0d1e17dc66c92df07921bfc652802b210a1c6c3da948319be183c0518cb880ef01ac01894f50d161a243478c4f189216ec1178c511872195400880ef278501ae01880050bee3322018c39929ea17540028031187e330c1e48cbf014a168c347803b1ef23fac1a1800706921c746608727008a3164030c0050d161a343478225048e1bfc4da825907da01da018c5d50b4653d4002868b0d1a1a3c0358bad0062194c32e8ce70b8a334c1e48225048e1bfc01d825900c21c6c38e87b50e4e520c66d834d008a26d44088c5c806301ac2d1868b0d121a3c01d801100c203bc018872280d7089c344868f29ea312432e85a30d1601ac04d80db0021026e62594f5189202ac32e86890bc62ce43fe87830d121a3c0a182a10d1a2efc002868b0da203c42678a5f052a2f9412c80b680d71754a7a86d50d121a3425393590412373c70c405f800a08fa007c68f00750016007823300d603c4095800f01da))) (q (q (ReplayFast.packedGroup 6 0x4409280150406002401d801d05ee015403284cf000e033c08340158022007417b80311345004677b8011003a0bdc01880328023007417b803b00aa03e435e8031028643e4008873906ee0092008c01d05ee00ec02a882101d203e40f190f9002a12d404b801900621a64361803d0bd615ec008403d83c61af40a18ad30f9e49bc0908a8c806300ec00e82f700aa008e0048786803b002401181330f0e00840f180090046025c099806502fa2cb4018801d099e001c0b08eb9007a03e48fe8621017a287a01ec0090046078c09840318012078c01186bd026620847f08af10c4e015a011c00921f23bdca2789de804300240f18021004626f487c89970c4e3bdc4db4023804200240f1802302664d5c5968621143e00240f1813326ae2cb4135875480471af4301802300d9008601d86bd05ee0154010803126ae187c0a1403185ee00ec02a800903c61af49ab814300462a5c13586211411008e00480650392510487c820b071a037c9fd813880430bdc0f189ad00423bdc4d3402185ee078c4d690f90c4e2652000c0010009006e27e80048033007c56c4015803e2a9a003c1cf0392001c01180f9024a138c0bc8174800f007c0e480af2462007c0e480af012e06e400d863515fe2cc40038693003200545ea80050be22cb422992910c3e147480d8af08037025c34c82f7154e2b6425a801917aa17c456a92910a3a148430f8005152e114c80d40198bee1912006c39700b5002e02282bf001a013400680450086135c00680450086073c4f78bb700163f84029400b8016003602282bf0042302c00c8bdb00360014018800d176e03e46bd400d801a2d4c0228047184a12a4138806113dd00c600d80051816011c612801917b6148c0068b5300122cbc0698b79020a058c42281c91fee3f943fd8bb701520fc45c5401b80322f6c6058045001a2d4c0238c25009627bc01f8c21116a2edc8fa831f02cd00660048047001a2cbc00c8105000a114c01880a717aa00345a98047184a308401e862b13ae006a018c4cf0d6a042a00cc00d16a6011c6128b2f063e1a7c60580450546012c7a18005176e01bca0984450ace21043ce87e90612459412483d10c310036006804f12860122006c177003e00c41ce800500b200c47a18bb7088a07240238c250cde2cbc34f8c0b1d3a01040f0819d184222ac1298b8f00320d2c36e800d10820f4492d404180621b4c15e9357115500c656b80590cde2cbc0028047184a019c0208e9d00d2078428d806b00624b3a035c63b00bd01a65db8445008e302c56b82a1184a1a7c61088ab04a6006436e88410fd2208c8b285670331019e0e784cb00b3019c4f78059008e30945ed869d115635ec4a192cf0ea24c1c0028347063a302c05493810ed605fc44d406780b20186455802b1af5016600f8ad717b6011c0048b2f054201641a3806113d613544f78bb720e23f844c24061800a094c0238c250d3a302c02e86290c2e0f4485085670441017e12983dd0c2d017622389e51f9621040b187e90bde057202cc315009d014e00288ab1af610f43ba85110e0614742538caf07a235f2023c04700a622aa023d4b900b2302c7f0804680b3014c610805902be051a02cc01f15ae2d4c15180530df6001402c89ef02ca074c6c98bb700ce2f844c4830a80b3014c37d802903a5014e00f80090e8a0082027c04b009235ec14d82531031012e02580010e0a22aa026c39d0041012e025804d00420024135404d87be03da025c1d30e0a0002024c8ab062a074a023c01f0041011600f8ad680870afc010404181f2033c6bd40318e0a0ca459782a10656309434f831d1af6364c0188751176e0014605806f0ace055201bc511004d00060008f248063000491f402d80023c22015c001272100a60008eee804f000484c4021825e013200ecb31165a2c8c0288b0c80230404002400f8a160012005c001110d001600e8f3d01060074002800b02a217fc02c80eb23564b6425384df0022003c584801f05ea2ac2007c01d2356129c008807f001e000c08c80690119003e00e807f0c52003c5f7862b029a2fb2007c69d003a46ac2538523001e1f8c3f088450ff202c4370400f8a46007403f85850042009c315800f174e2f1c791402796363cfc5d240218c52053400e4011803a01fc4b5895d12e224fc2118195011a25bc314814c801700743d9801f0042007496c800b00760122005c01d25b20024005801d2356136496c802101060044013803b26ed009e34f801d2356129c013815712d604340624027803a1c040478001269200147778623127d008600e92d902d625b200ec01d000a00242ec801f0076008448e8b1926ae43e40498b1c8043007c17b8005007601540e480090bb22b04010944104163bdc1c68289033a066c8868168804343e4064401d803a2dec010862317ed0086010801d16f6187c03d8c008043124400ec001003a30049c88004803b187477b8bf6803318a43158112801f2c6403f8b1c801700ec48e400580120014005800f01960014007800b01761dfc06382050ee2260c930400f803243e400740198016007c04982f70c422812007c0af003e4ee2005c0050016003c60080af17e9003e0078019001602bc04840198c6e001400f80b501c5002e00280191802002c002807b092100660078019012a01ec17b8a1b0c4e) (ReplayFast.packedGroup 5 0x40da80190392049c0e681b92356129c3059149007219f433f800511360c7400d876710f1001628e8521009e001200ec69b0d3a05ea00dc41704da013c02883190d0a0152005c0110032072400b801f001600ec4ab400b800e00640e48017003e3cf4005803b12c9002e003800b003207240dc80172356129c00f801b06e200ec001831d1142264200dc00700024c6c005915b0cfe06d43808019039a00a40e4801700422fec1998319062e05b400e81450fd61f5c00d4021800e0064000800b22b619fc38081cd0052072400b91ab0772018c01e801b0fa63cc400e92ed000e00048ad867f036a1c0419e91e7036e513200ec16300a23f6409f8529182d006e0038443002a46ac253801125de47dc8d640018002002e3058006800300640e481b9002e007c01d8003007200d400391ab094e000485d800b0a32264430f894a8033001c00d801925b2005c00f803b093d006e00387011e7500667d680068003001c3808000802f001c96c860500560e24003807f02d602fa00ac007003e035a009c67b0b3100469978006801f1ecc003c00701f2003a003c007001f003c37790f90085003e022816b0046004a006c0991f85001e77b800700b2003400780e1002a00fc0208443006e00c4a5d802d0df652e401485cd0292007428f802100663ca4024400fa1ae003477b800700b20054020805b007e0044007802700a6003c012803f006203d4010805f026e1a0420f801a8023009401b803101ea008402e862900bd00360d88ef721ae0104008805921ae009400f80191dee0104004858f0062012c017829700be37548ee8ca100ae107c00b80c1001a004a025d0d71dee010415c8ef721ae010402c8009003a007c00c829700420c7c019804b0a5a048c007804d00a606e40de80550212004c83a815880b7002400e40598c3a001c87c8058805b003c0164011852e1eac008400580a2001202cc64b00823bdc022405785ea0072017c02f1bb61a0c9f0402f805e4f82008c7b30021001627f800480ab140c002405387c60012028c16f0009013e2868004809b114c00240478952079201ec5750269006600c81430c3a001c30f803d0efe011a00cc6ef0032189431380070e6600f2005c5210385001e003800a8027001c009404b800e02ca024c007014d011e00382b2808b001c1fe4043800e074a020c007115500fe0038be4807b001c54e4033800e27da018c007182900960038c2c8043001c5ad401d800e2ce200cc007141d00560038bbe802305dc003c01f0076007417b8055002a001c7f080e8800f005487c801d05ee1af40188143012e078c00c800700a22ad2003c02102fa)) (q (ReplayFast.packedGroup 3 0x3a941004013800e003c00691490cf64b640088001003e18ac9b0861d008e21041ae87d5261e273c453400f800e003496c801102d6187c30e893b1dee254a006c00728a64b64004801500224dfc003816b25b23cf4004800f000a000400a91ab094e2594492897b1322238492184430fa61f7c77085230019002e98d8006800b3d740034001800e3d740028007000200640e48f3d003e00ec4b44005800e00140008701003207340148011039206e400b91ab094e05ac4ad80851296155c31187f7130e1f542ff91ad22b60d740094001800200160058007003207340e4816b0c3a25dc2ff80028003001c79e931b003a) (q (ReplayFast.packedGroup 2 0x4b6479e800111b203648a4867b003e00440818c811f0a23c40438e9b12790016003800f0002007c00892d90012002c00280152356129c22180130f8624a44c688e5114e0a843e98bd303e22854a2089868027001c0069453229219ec96c8f3d00160014000801f00221c0430f80130a4a0ce44a2831d1f0a) (ReplayFast.packedGroup 0 0xf803b000e182c96c8003000e003496c8f3d000a54140038015001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31553 : (runProg 6 (evenMask 217) (s31553,get4 s31553 0) p31553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h54 h64 h69 h79 h84 h94 h96 h100 h103 h117
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31553 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3769,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z901 84),Z5198,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1968,Z5835,Z1968,Z1968⟩,⟨(R u84 Z2707 84),Z7153,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4291,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1145 7),Z5322,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,Z6286,Z2196,Z2196⟩,⟨(R u121 Z2961 121),Z7460,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z488,Z4788,Z488,Z488⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5468,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R Z2345 u125 125),Z6733,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z654,Z4889,Z654,Z654⟩,⟨Z1756,Z5735,Z1756,Z1756⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6888,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,Z5219,Z943,Z943⟩,⟨Z2030,Z5860,Z2030,Z2030⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7197,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4571,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),Z5373,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,Z6386,Z2239,Z2239⟩,⟨(R u57 Z3032 57),Z7520,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z4807,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1568,Z5487,Z1568,Z1568⟩,⟨Z2404,Z6772,Z2404,Z2404⟩,Z3355⟩,⟨⟨(R Z703 u94 94),Z4931,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1846 100),Z5759,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2612 u118 118),Z6910,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5270,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R u103 Z2859 103),Z7281,(R u103 Z2859 103),(R u103 Z2859 103)⟩⟩,⟨⟨(R u65 Z424 65),Z4685,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1290 28),Z5391,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u100 Z2270 100),Z6510,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u28 Z3091 28),Z7792,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u28 Z562 28),Z4852,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5534,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R u103 Z2441 103),Z6812,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3427⟩,⟨⟨(R Z779 u32 32),Z4963,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1863 100),Z5787,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2655,Z6945,Z2655,Z2655⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4037,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1088,Z5295,Z1088,Z1088⟩,⟨Z2151,Z6126,Z2151,Z2151⟩,⟨(R Z2925 u118 118),Z7378,(R Z2925 u118 118),(R Z2925 u118 118)⟩⟩,⟨⟨Z469,Z4748,Z469,Z469⟩,⟨Z1381,Z5415,Z1381,Z1381⟩,⟨(R u100 Z2286 100),Z6674,(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z598 u92 92),Z4870,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1729,Z5710,Z1729,Z1729⟩,⟨Z2504,Z6865,Z2504,Z2504⟩,Z3470⟩,⟨⟨(R u65 Z845 65),Z5027,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1903 117),Z5809,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2690 u20 20) u36 36),Z7034,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3787,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z905 84),Z5202,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1975 u118 118),Z5840,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u100 (R u84 Z2711 84) 100),Z7167,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R Z298 u69 69),Z4303,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1182,Z5331,Z1182,Z1182⟩,⟨Z2210,Z6318,Z2210,Z2210⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7469,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z492,Z4792,Z492,Z492⟩,⟨(R (R Z1469 u30 30) u61 61),Z5473,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z6748,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3317⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4895,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1787 u36 36) u39 39),Z5740,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2563,Z6893,Z2563,Z2563⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z5229,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z2052 u36 36) u39 39),Z5867,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨Z2825,Z7201,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z343 7),Z4615,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1250 57),Z5377,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2243,Z6406,Z2243,Z2243⟩,⟨(R u121 Z3046 121),Z7618,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4812,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u96 Z1580 96),Z5493,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2413,Z6780,Z2413,Z2413⟩,Z3375⟩,⟨⟨(R u7 Z713 7),Z4943,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1850 100),Z5766,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2619,Z6915,Z2619,Z2619⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3985,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z5277,Z1023,Z1023⟩,⟨(R u57 Z2099 57),Z6010,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u103 Z2868 103),Z7287,(R u103 Z2868 103),(R u103 Z2868 103)⟩⟩,⟨⟨(R u65 Z431 65),Z4703,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,Z5397,Z1322,Z1322⟩,⟨Z2274,Z6526,Z2274,Z2274⟩,⟨(R Z3119 u92 92),Z7819,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z568,Z4857,Z568,Z568⟩,⟨(R u1 Z1672 1),Z5542,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2459,Z6822,Z2459,Z2459⟩,Z3441⟩,⟨⟨(R u96 Z796 96),Z5009,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u100 Z1867 100),Z5794,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2660,Z6978,Z2660,Z2660⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4055,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,Z5301,Z1108,Z1108⟩,⟨(R (R Z2162 u46 46) u58 58),Z6158,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z2930 u118 118),Z7404,(R Z2930 u118 118),(R Z2930 u118 118)⟩⟩,⟨⟨Z476,Z4769,Z476,Z476⟩,⟨Z1387,Z5429,Z1387,Z1387⟩,⟨Z2295,Z6690,Z2295,Z2295⟩,Z3256⟩,⟨⟨Z621,Z4875,Z621,Z621⟩,⟨(R u100 Z1739 100),Z5715,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2509 57),Z6870,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3475⟩,⟨⟨(R u65 Z853 65),Z5039,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5816,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u100 Z2695 100),Z7051,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3800,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,Z5207,Z909,Z909⟩,⟨(R u103 (R u71 Z2012 71) 103),Z5845,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u117 Z2764 117),Z7173,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z308 7),Z4351,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1205 u20 20),Z5364,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2224,Z6346,Z2224,Z2224⟩,⟨Z3018,Z7478,Z3018,Z3018⟩⟩,⟨⟨Z515,Z4797,Z515,Z515⟩,⟨(R Z1473 u61 61),Z5478,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2388 126),Z6757,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3322⟩,⟨⟨Z683,Z4902,Z683,Z683⟩,⟨(R u103 (R u100 Z1792 100) 103),Z5745,(R u103 (R u100 Z1792 100) 103),(R u103 (R u100 Z1792 100) 103)⟩,⟨Z2576,Z6897,Z2576,Z2576⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1002 84),Z5260,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u103 Z2058 103),Z5958,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R Z2848 u39 39) u53 53),Z7259,(R (R Z2848 u39 39) u53 53),(R (R Z2848 u39 39) u53 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4643,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z5382,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2249,Z6438,Z2249,Z2249⟩,⟨(R u121 Z3056 121),Z7630,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z551,Z4820,Z551,Z551⟩,⟨(R (R Z1605 u79 79) u87 87),Z5498,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R Z2427 u39 39),Z6788,(R Z2427 u39 39),(R Z2427 u39 39)⟩,Z3385⟩,⟨⟨(R u7 Z720 7),Z4949,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1854 100),Z5772,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2629,Z6933,Z2629,Z2629⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3995,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1056 117),Z5282,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2119 121),Z6026,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2884,Z7298,Z2884,Z2884⟩⟩,⟨⟨Z450,Z4734,Z450,Z450⟩,⟨Z1341,Z5402,Z1341,Z1341⟩,⟨Z2278,Z6622,Z2278,Z2278⟩,⟨(R u126 Z3200 126),Z7845,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z581,Z4861,Z581,Z581⟩,⟨(R u65 Z1695 65),Z5574,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6849,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3449⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z5016,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨Z1871,Z5799,Z1871,Z1871⟩,⟨Z2664,Z6990,Z2664,Z2664⟩,Z3696⟩⟩,⟨⟨⟨Z267,Z4191,Z267,Z267⟩,⟨(R (R Z1127 u94 94) u118 118),Z5310,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2180,Z6182,Z2180,Z2180⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7417,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z480,Z4775,Z480,Z480⟩,⟨(R Z1391 u92 92),Z5458,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6706,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R Z3261 u125 125)⟩,⟨⟨Z644,Z4880,Z644,Z644⟩,⟨Z1744,Z5722,Z1744,Z1744⟩,⟨(R Z2530 u53 53),Z6877,(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z3503⟩,⟨⟨Z864,Z5046,Z864,Z864⟩,⟨(R u54 Z1927 54),Z5821,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u84 Z2699 84),Z7103,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),Z5213,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5852,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7187,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4415,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1221 84),Z5368,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2234,Z6366,Z2234,Z2234⟩,⟨(R u57 Z3022 57),Z7486,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z522,Z4803,Z522,Z522⟩,⟨(R (R Z1496 u94 94) u125 125),Z5482,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2394 126),Z6761,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3337⟩,⟨⟨Z696,Z4923,Z696,Z696⟩,⟨(R u103 (R u100 Z1797 100) 103),Z5754,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R Z2607 u118 118),Z6902,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1009 84),Z5265,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u100 Z2067 100),Z5974,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u117 Z2853 117),Z7267,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4671,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z5387,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2258,Z6486,Z2258,Z2258⟩,⟨(R u121 Z3060 121),Z7723,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u28 Z556 28),Z4825,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u96 Z1652 96),Z5506,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u103 Z2432 103),Z6792,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3413⟩,⟨⟨Z758,Z4956,Z758,Z758⟩,⟨(R u100 Z1859 100),Z5778,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2635,Z6940,Z2635,Z2635⟩,Z3645⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4019,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1076,Z5286,Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z6058,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u54 Z2891 54),Z7305,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z459,Z4742,Z459,Z459⟩,⟨Z1355,Z5407,Z1355,Z1355⟩,⟨(R u100 Z2282 100),Z6646,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3211⟩,⟨⟨Z594,Z4866,Z594,Z594⟩,⟨(R u65 Z1704 65),Z5579,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2487,Z6858,Z2487,Z2487⟩,Z3455⟩,⟨⟨(R u1 Z823 1),Z5022,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u103 Z1898 103),Z5804,(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨Z2668,Z7018,Z2668,Z2668⟩,Z3712⟩⟩,⟨⟨⟨Z290,Z4253,Z290,Z290⟩,⟨(R u7 Z1137 7),Z5317,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2187,Z6222,Z2187,Z2187⟩,⟨(R u121 Z2953 121),Z7454,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z484,Z4781,Z484,Z484⟩,⟨(R u28 Z1404 28),Z5464,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2336,Z6723,Z2336,Z2336⟩,(R u126 Z3293 126)⟩,⟨⟨(R Z650 u69 69),Z4884,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u100 Z1752 100),Z5729,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2542 121),Z6884,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3519⟩,⟨⟨(R u84 Z892 84),Z5055,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1937,Z5827,Z1937,Z1937⟩,⟨Z2703,Z7145,Z2703,Z2703⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z902 84),Z5199,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1971 u118 118),Z5836,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z7154,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4293,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u7 Z1146 7),Z5324,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2204,Z6294,Z2204,Z2204⟩,⟨(R u121 Z2962 121),Z7462,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z489,Z4789,Z489,Z489⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),Z5470,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨(R Z2346 u125 125),Z6735,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z674 u46 46),Z4891,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1763,Z5736,Z1763,Z1763⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6889,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3547⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3835,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z945 84),Z5220,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2044,Z5861,Z2044,Z2044⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7198,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4583,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),Z5374,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2240,Z6390,Z2240,Z2240⟩,⟨(R u57 Z3033 57),Z7564,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z4808,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1569,Z5488,Z1569,Z1569⟩,⟨Z2407,Z6774,Z2407,Z2407⟩,Z3357⟩,⟨⟨(R Z704 u94 94),Z4934,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1847 100),Z5762,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2613,Z6911,Z2613,Z2613⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5271,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u57 Z2086 57),Z5998,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2862 117),Z7282,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4687,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1291 28),Z5394,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2271,Z6514,Z2271,Z2271⟩,⟨(R (R Z3092 u58 58) u64 64),Z7804,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u28 Z563 28),Z4853,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1659,Z5535,Z1659,Z1659⟩,⟨(R u103 Z2444 103),Z6813,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3428⟩,⟨⟨(R Z781 u32 32),Z4964,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u100 Z1864 100),Z5790,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2657,Z6955,Z2657,Z2657⟩,Z3663⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4039,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u54 Z1089 54),Z5296,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6146,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z2926 u118 118),Z7379,(R Z2926 u118 118),(R Z2926 u118 118)⟩⟩,⟨⟨Z470,Z4749,Z470,Z470⟩,⟨Z1384,Z5416,Z1384,Z1384⟩,⟨Z2287,Z6678,Z2287,Z2287⟩,(R Z3237 u61 61)⟩,⟨⟨Z599,Z4871,Z599,Z599⟩,⟨Z1732,Z5711,Z1732,Z1732⟩,⟨Z2505,Z6867,Z2505,Z2505⟩,Z3471⟩,⟨⟨(R u65 Z847 65),Z5030,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1905 117),Z5810,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7038,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3793,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z906 84),Z5203,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1976 u118 118),Z5841,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z7168,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u7 Z302 7),Z4307,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1186,Z5333,Z1186,Z1186⟩,⟨Z2212,Z6322,Z2212,Z2212⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7473,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z493,Z4793,Z493,Z493⟩,⟨(R (R Z1470 u30 30) u61 61),Z5474,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z6749,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3318⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4896,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1788 u36 36) u39 39),Z5741,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2564,Z6894,Z2564,Z2564⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z997 84),Z5232,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z2053 u36 36) u39 39),Z5868,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨Z2830,Z7209,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z344 7),Z4619,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1265 121),Z5379,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2245,Z6414,Z2245,Z2245⟩,⟨(R u121 Z3047 121),Z7619,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z546,Z4816,Z546,Z546⟩,⟨(R u96 Z1583 96),Z5494,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2423 u39 39),Z6784,(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3380⟩,⟨⟨(R u7 Z714 7),Z4944,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1851 100),Z5768,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2620,Z6916,Z2620,Z2620⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3987,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1046 u53 53),Z5278,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u121 Z2112 121),Z6014,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2878,Z7288,Z2878,Z2878⟩⟩,⟨⟨Z436,Z4707,Z436,Z436⟩,⟨(R (R Z1336 u92 92) u94 94),Z5398,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2275,Z6530,Z2275,Z2275⟩,⟨(R Z3120 u92 92),Z7836,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z573,Z4858,Z573,Z573⟩,⟨(R u65 Z1689 65),Z5553,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z6824,Z2461,Z2461⟩,Z3443⟩,⟨⟨Z797,Z5012,Z797,Z797⟩,⟨(R u100 Z1868 100),Z5795,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2661,Z6980,Z2661,Z2661⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4059,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,Z5302,Z1114,Z1114⟩,⟨Z2167,Z6162,Z2167,Z2167⟩,⟨(R u57 Z2939 57),Z7406,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z477,Z4770,Z477,Z477⟩,⟨(R Z1388 u92 92),Z5454,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2310,Z6694,Z2310,Z2310⟩,(R Z3258 u125 125)⟩,⟨⟨Z625,Z4876,Z625,Z625⟩,⟨(R u100 Z1740 100),Z5716,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2516 57),Z6872,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3489⟩,⟨⟨(R u65 Z854 65),Z5042,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1914 117),Z5817,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u84 Z2696 84),Z7082,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3818,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z915,Z5208,Z915,Z915⟩,⟨(R u103 (R u71 Z2013 71) 103),Z5846,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7179,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z4359,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5365,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2228,Z6350,Z2228,Z2228⟩,⟨(R u57 Z3019 57),Z7481,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z517,Z4798,Z517,Z517⟩,⟨Z1485,Z5479,Z1485,Z1485⟩,⟨(R u126 Z2390 126),Z6758,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3323⟩,⟨⟨Z689,Z4903,Z689,Z689⟩,⟨(R u100 Z1793 100),Z5746,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u54 Z2579 54),Z6898,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1003 84),Z5261,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u103 Z2059 103),Z5962,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2850 u39 39),Z7260,(R Z2850 u39 39),(R Z2850 u39 39)⟩⟩,⟨⟨(R u1 Z398 1),Z4645,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),Z5383,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2252,Z6442,Z2252,Z2252⟩,⟨(R u121 Z3057 121),Z7639,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u28 Z552 28),Z4821,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u96 Z1640 96),Z5500,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2428,Z6789,Z2428,Z2428⟩,Z3386⟩,⟨⟨(R u7 Z722 7),Z4950,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1855 100),Z5774,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2630,Z6934,Z2630,Z2630⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4007,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1058 117),Z5283,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2121 121),Z6030,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2885,Z7300,Z2885,Z2885⟩⟩,⟨⟨Z452,Z4735,Z452,Z452⟩,⟨(R u28 Z1346 28),Z5403,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2279 100),Z6634,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3202 126),Z7849,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z585,Z4862,Z585,Z585⟩,⟨(R u65 Z1700 65),Z5575,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6851,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3451⟩,⟨⟨Z811,Z5018,Z811,Z811⟩,⟨(R Z1893 u39 39),Z5800,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2665,Z7005,Z2665,Z2665⟩,Z3707⟩⟩,⟨⟨⟨Z268,Z4195,Z268,Z268⟩,⟨(R (R Z1128 u94 94) u118 118),Z5311,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2183,Z6190,Z2183,Z2183⟩,⟨(R u121 Z2949 121),Z7418,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z481,Z4776,Z481,Z481⟩,⟨(R Z1392 u92 92),Z5459,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6710,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R Z3263 u125 125)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4881,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u100 Z1749 100),Z5723,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2535 121),Z6879,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3505⟩,⟨⟨Z882,Z5048,Z882,Z882⟩,⟨Z1928,Z5823,Z1928,Z1928⟩,⟨(R u100 Z2700 100),Z7104,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),Z5214,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z5854,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7193,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4535,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 Z1223 96),Z5370,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2236,Z6370,Z2236,Z2236⟩,⟨(R u57 Z3029 57),Z7508,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z523,Z4804,Z523,Z523⟩,⟨(R (R Z1498 u94 94) u125 125),Z5483,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2396,Z6762,Z2396,Z2396⟩,Z3351⟩,⟨⟨(R Z699 u94 94),Z4926,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1799 100),Z5755,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2608 u118 118),Z6904,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1012 84),Z5266,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u100 Z2068 100),Z5978,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u117 (R u103 Z2854 103) 117),Z7272,(R u117 (R u103 Z2854 103) 117),(R u117 (R u103 Z2854 103) 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4675,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z5388,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2261,Z6498,Z2261,Z2261⟩,⟨Z3069,Z7727,Z3069,Z3069⟩⟩,⟨⟨Z557,Z4849,Z557,Z557⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5507,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2433,Z6801,Z2433,Z2433⟩,Z3422⟩,⟨⟨Z762,Z4957,Z762,Z762⟩,⟨(R u100 Z1860 100),Z5780,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2646,Z6941,Z2646,Z2646⟩,Z3647⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4023,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1077,Z5289,Z1077,Z1077⟩,⟨(R u121 Z2128 121),Z6078,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u54 Z2894 54),Z7306,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z460,Z4743,Z460,Z460⟩,⟨Z1358,Z5409,Z1358,Z1358⟩,⟨(R u100 Z2283 100),Z6654,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3231⟩,⟨⟨(R Z595 u92 92),Z4867,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1706,Z5584,Z1706,Z1706⟩,⟨Z2501,Z6862,Z2501,Z2501⟩,Z3456⟩,⟨⟨(R u1 Z825 1),Z5023,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u103 Z1899 103),Z5805,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨Z2671,Z7023,Z2671,Z2671⟩,Z3713⟩⟩,⟨⟨⟨Z291,Z4255,Z291,Z291⟩,⟨(R u7 Z1139 7),Z5318,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2188,Z6226,Z2188,Z2188⟩,⟨(R u121 Z2955 121),Z7455,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z485,Z4782,Z485,Z485⟩,⟨(R u28 Z1410 28),Z5465,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2339,Z6725,Z2339,Z2339⟩,(R u126 (R u96 Z3294 96) 126)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4886,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u100 Z1753 100),Z5730,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6885,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3521⟩,⟨⟨(R u84 Z894 84),Z5193,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1946 u46 46),Z5829,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u100 Z2704 100),Z7146,(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z903 84),Z5200,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1973 u118 118),Z5837,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u100 Z2709 100),Z7158,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4295,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u7 Z1148 7),Z5325,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z6298,Z2207,Z2207⟩,⟨(R u121 Z2963 121),Z7463,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z490,Z4790,Z490,Z490⟩,⟨Z1447,Z5471,Z1447,Z1447⟩,⟨(R Z2347 u125 125),Z6741,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4892,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1765,Z5737,Z1765,Z1765⟩,⟨Z2560,Z6890,Z2560,Z2560⟩,Z3550⟩⟩,⟨⟨⟨Z35,Z3837,Z35,Z35⟩,⟨(R u84 Z947 84),Z5221,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2045,Z5862,Z2045,Z2045⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7199,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4595,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1245 57),Z5375,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2241,Z6394,Z2241,Z2241⟩,⟨(R u57 Z3034 57),Z7599,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z543 u67 67),Z4810,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1574 u32 32),Z5491,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2408,Z6775,Z2408,Z2408⟩,Z3359⟩,⟨⟨(R u7 Z707 7),Z4937,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1848 100),Z5763,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2614,Z6912,Z2614,Z2614⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5274,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u57 Z2089 57),Z6002,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 (R u103 Z2863 103) 117),Z7285,(R u117 (R u103 Z2863 103) 117),(R u117 (R u103 Z2863 103) 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4697,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1302 28),Z5395,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2272,Z6518,Z2272,Z2272⟩,⟨Z3105,Z7812,Z3105,Z3105⟩⟩,⟨⟨(R u28 Z565 28),Z4854,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u1 Z1663 1),Z5536,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2450 u79 79),Z6816,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3430⟩,⟨⟨(R Z783 u32 32),Z4970,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1865 100),Z5791,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2658,Z6957,Z2658,Z2658⟩,Z3670⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4043,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1103,Z5298,Z1103,Z1103⟩,⟨(R (R Z2159 u46 46) u58 58),Z6150,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z2927 u118 118),Z7392,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z472,Z4750,Z472,Z472⟩,⟨Z1385,Z5424,Z1385,Z1385⟩,⟨(R u100 Z2288 100),Z6682,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3254⟩,⟨⟨Z609,Z4873,Z609,Z609⟩,⟨(R Z1734 u36 36),Z5712,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2506,Z6868,Z2506,Z2506⟩,Z3472⟩,⟨⟨(R u65 Z849 65),Z5031,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1908 103),Z5814,(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨(R (R Z2692 u20 20) u36 36),Z7040,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3795,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z907,Z5205,Z907,Z907⟩,⟨(R u103 (R u71 Z2007 71) 103),Z5842,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u117 Z2758 117),Z7169,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4343,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5334,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2213,Z6334,Z2213,Z2213⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7474,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z503,Z4794,Z503,Z503⟩,⟨(R (R Z1471 u30 30) u61 61),Z5475,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z6751,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3319⟩,⟨⟨Z679,Z4897,Z679,Z679⟩,⟨(R (R Z1790 u36 36) u39 39),Z5742,(R (R Z1790 u36 36) u39 39),(R (R Z1790 u36 36) u39 39)⟩,⟨(R u54 Z2566 54),Z6895,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z999 84),Z5258,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z2055 u36 36) u39 39),Z5872,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨Z2832,Z7221,Z2832,Z2832⟩⟩,⟨⟨Z387,Z4623,Z387,Z387⟩,⟨(R u121 Z1268 121),Z5380,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2246,Z6430,Z2246,Z2246⟩,⟨(R u121 Z3048 121),Z7627,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z547,Z4817,Z547,Z547⟩,⟨(R u96 Z1586 96),Z5496,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2425 u39 39),Z6786,(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3382⟩,⟨⟨(R u7 Z716 7),Z4946,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1852 100),Z5769,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2623,Z6917,Z2623,Z2623⟩,Z3613⟩⟩,⟨⟨⟨Z87,Z3991,Z87,Z87⟩,⟨(R Z1049 u53 53),Z5279,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2115 121),Z6018,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u54 Z2879 54),Z7290,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨Z440,Z4723,Z440,Z440⟩,⟨(R (R Z1337 u92 92) u94 94),Z5400,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u100 Z2276 100),Z6586,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3121 u92 92),Z7837,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z577,Z4859,Z577,Z577⟩,⟨(R u65 Z1692 65),Z5570,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z6827,Z2463,Z2463⟩,Z3445⟩,⟨⟨(R u96 Z800 96),Z5013,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1869 100),Z5796,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2662,Z6987,Z2662,Z2662⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4103,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5304,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2175,Z6174,Z2175,Z2175⟩,⟨(R u57 Z2945 57),Z7414,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z478,Z4773,Z478,Z478⟩,⟨(R Z1389 u92 92),Z5456,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6698,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R Z3259 u125 125)⟩,⟨⟨Z631,Z4877,Z631,Z631⟩,⟨(R u100 Z1741 100),Z5718,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2521 57),Z6873,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3498⟩,⟨⟨(R u65 Z856 65),Z5044,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,Z5818,Z1924,Z1924⟩,⟨Z2697,Z7091,Z2697,Z2697⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3821,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,Z5211,Z932,Z932⟩,⟨(R u103 (R u71 Z2016 71) 103),Z5850,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7181,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z4363,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5366,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2230,Z6354,Z2230,Z2230⟩,⟨(R u57 Z3020 57),Z7482,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z518,Z4799,Z518,Z518⟩,⟨Z1487,Z5480,Z1487,Z1487⟩,⟨(R u126 Z2391 126),Z6759,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3326⟩,⟨⟨Z691,Z4921,Z691,Z691⟩,⟨(R u100 Z1794 100),Z5750,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2584 u58 58),Z6899,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3583⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1006 84),Z5262,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u103 (R u100 Z2061 100) 103),Z5966,(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,⟨(R (R Z2851 u39 39) u53 53),Z7262,(R (R Z2851 u39 39) u53 53),(R (R Z2851 u39 39) u53 53)⟩⟩,⟨⟨(R u1 Z401 1),Z4655,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1276 121),Z5384,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z6450,Z2254,Z2254⟩,⟨(R u121 Z3058 121),Z7641,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u28 Z554 28),Z4823,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u96 Z1641 96),Z5501,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u103 Z2429 103),Z6790,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3388⟩,⟨⟨(R u7 Z723 7),Z4951,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1857 100),Z5776,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2632,Z6937,Z2632,Z2632⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4011,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1067 117),Z5284,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2123 121),Z6042,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2888,Z7301,Z2888,Z2888⟩⟩,⟨⟨Z453,Z4736,Z453,Z453⟩,⟨(R u28 Z1347 28),Z5405,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2280,Z6638,Z2280,Z2280⟩,⟨(R u126 Z3205 126),Z7850,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z590,Z4863,Z590,Z590⟩,⟨(R u65 Z1701 65),Z5576,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6852,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3452⟩,⟨⟨(R u1 Z814 1),Z5019,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1894 u39 39) u53 53),Z5801,(R (R Z1894 u39 39) u53 53),(R (R Z1894 u39 39) u53 53)⟩,⟨Z2666,Z7012,Z2666,Z2666⟩,Z3708⟩⟩,⟨⟨⟨Z269,Z4235,Z269,Z269⟩,⟨(R u7 Z1132 7),Z5312,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2185,Z6198,Z2185,Z2185⟩,⟨(R u121 Z2951 121),Z7422,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z482,Z4777,Z482,Z482⟩,⟨(R u28 Z1397 28),Z5461,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2321 u61 61),Z6713,(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R u126 Z3291 126)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4882,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u100 Z1750 100),Z5724,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6881,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3506⟩,⟨⟨(R Z888 u20 20),Z5049,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1931,Z5825,Z1931,Z1931⟩,⟨(R u84 Z2701 84),Z7105,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),Z5215,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z5855,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7195,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4541,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5371,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2237,Z6374,Z2237,Z2237⟩,⟨(R u57 Z3030 57),Z7510,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z529,Z4805,Z529,Z529⟩,⟨Z1553,Z5485,Z1553,Z1553⟩,⟨Z2401,Z6763,Z2401,Z2401⟩,Z3352⟩,⟨⟨(R Z701 u94 94),Z4928,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1805,Z5756,Z1805,Z1805⟩,⟨Z2610,Z6908,Z2610,Z2610⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1015 84),Z5267,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2070,Z5982,Z2070,Z2070⟩,⟨Z2856,Z7273,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z421 65),Z4681,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1282,Z5389,Z1282,Z1282⟩,⟨(R Z2267 u36 36),Z6502,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3071,Z7729,Z3071,Z3071⟩⟩,⟨⟨(R u28 Z558 28),Z4850,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5508,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u103 Z2435 103),Z6810,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3424⟩,⟨⟨Z771,Z4960,Z771,Z771⟩,⟨(R u100 Z1861 100),Z5781,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2649,Z6942,Z2649,Z2649⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4027,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1079,Z5290,Z1079,Z1079⟩,⟨Z2140,Z6082,Z2140,Z2140⟩,⟨Z2897,Z7339,Z2897,Z2897⟩⟩,⟨⟨Z461,Z4745,Z461,Z461⟩,⟨Z1378,Z5410,Z1378,Z1378⟩,⟨Z2284,Z6662,Z2284,Z2284⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z596 u92 92),Z4868,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1712,Z5708,Z1712,Z1712⟩,⟨Z2502,Z6863,Z2502,Z2502⟩,Z3458⟩,⟨⟨(R u65 Z840 65),Z5024,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5806,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2677,Z7031,Z2677,Z2677⟩,Z3715⟩⟩,⟨⟨⟨Z292,Z4271,Z292,Z292⟩,⟨(R u7 Z1141 7),Z5320,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,Z6238,Z2189,Z2189⟩,⟨(R u121 Z2956 121),Z7456,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z486,Z4783,Z486,Z486⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5466,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R Z2342 u125 125),Z6726,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R u126 Z3301 126)⟩,⟨⟨Z652,Z4887,Z652,Z652⟩,⟨(R u100 Z1754 100),Z5731,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2547 121),Z6886,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3524⟩,⟨⟨Z895,Z5194,Z895,Z895⟩,⟨Z1955,Z5830,Z1955,Z1955⟩,⟨(R u84 Z2705 84),Z7147,(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z904 84),Z5201,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1974 u118 118),Z5838,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u84 Z2710 84),Z7163,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4301,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u7 Z1149 7),Z5326,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2209,Z6302,Z2209,Z2209⟩,⟨(R (R u121 Z2964 121) u125 125),Z7468,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z491,Z4791,Z491,Z491⟩,⟨Z1461,Z5472,Z1461,Z1461⟩,⟨(R u126 Z2377 126),Z6744,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4893,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1779,Z5738,Z1779,Z1779⟩,⟨(R u54 Z2561 54),Z6892,(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3840,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z952 84),Z5228,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2050,Z5866,Z2050,Z2050⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7200,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4603,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),Z5376,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z6398,Z2242,Z2242⟩,⟨(R u121 Z3045 121),Z7602,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4811,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R Z1578 u32 32),Z5492,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2411,Z6779,Z2411,Z2411⟩,Z3373⟩,⟨⟨(R u7 Z710 7),Z4941,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1849 100),Z5765,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2616,Z6913,Z2616,Z2616⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3975,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5275,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u57 Z2095 57),Z6006,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u103 Z2865 103) 117),Z7286,(R u117 (R u103 Z2865 103) 117),(R u117 (R u103 Z2865 103) 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4699,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5396,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u100 Z2273 100),Z6522,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3118,Z7818,Z3118,Z3118⟩⟩,⟨⟨(R u28 Z566 28),Z4856,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u1 Z1666 1),Z5539,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,Z6817,Z2454,Z2454⟩,Z3439⟩,⟨⟨(R Z784 u32 32),Z5006,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u100 Z1866 100),Z5793,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2659,Z6967,Z2659,Z2659⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4053,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,Z5300,Z1105,Z1105⟩,⟨(R (R Z2161 u46 46) u58 58),Z6154,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z2928 u118 118),Z7393,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨Z473,Z4768,Z473,Z473⟩,⟨Z1386,Z5428,Z1386,Z1386⟩,⟨Z2291,Z6686,Z2291,Z2291⟩,Z3255⟩,⟨⟨Z620,Z4874,Z620,Z620⟩,⟨(R Z1735 u36 36),Z5714,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2507,Z6869,Z2507,Z2507⟩,Z3473⟩,⟨⟨(R u65 Z851 65),Z5036,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5815,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2694,Z7049,Z2694,Z2694⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3799,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z908,Z5206,Z908,Z908⟩,⟨(R u103 (R u71 Z2010 71) 103),Z5844,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u117 Z2761 117),Z7170,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z305 7),Z4347,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5337,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2222,Z6342,Z2222,Z2222⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7477,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z514,Z4796,Z514,Z514⟩,⟨(R (R Z1472 u30 30) u61 61),Z5476,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z6756,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3321⟩,⟨⟨Z680,Z4901,Z680,Z680⟩,⟨(R Z1791 u39 39),Z5744,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u54 Z2572 54),Z6896,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1000 84),Z5259,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u103 (R u100 Z2057 100) 103),Z5954,(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,⟨Z2843,Z7224,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z389 1),Z4631,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),Z5381,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,Z6434,Z2248,Z2248⟩,⟨(R u121 Z3055 121),Z7628,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4819,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1592,Z5497,Z1592,Z1592⟩,⟨(R Z2426 u39 39),Z6787,(R Z2426 u39 39),(R Z2426 u39 39)⟩,Z3384⟩,⟨⟨(R u7 Z719 7),Z4947,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1853 100),Z5771,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2625,Z6920,Z2625,Z2625⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3993,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,Z5280,Z1054,Z1054⟩,⟨(R u121 Z2117 121),Z6022,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u54 Z2881 54),Z7294,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z447,Z4731,Z447,Z447⟩,⟨(R (R Z1340 u92 92) u94 94),Z5401,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u100 Z2277 100),Z6594,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z3123 u92 92),Z7839,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z579,Z4860,Z579,Z579⟩,⟨(R u65 Z1694 65),Z5572,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,Z6836,Z2472,Z2472⟩,Z3446⟩,⟨⟨(R u96 Z803 96),Z5015,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1870 100),Z5797,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2663,Z6988,Z2663,Z2663⟩,Z3692⟩⟩,⟨⟨⟨Z247,Z4115,Z247,Z247⟩,⟨(R (R Z1126 u94 94) u118 118),Z5305,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2177,Z6178,Z2177,Z2177⟩,⟨(R u57 Z2947 57),Z7416,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z479,Z4774,Z479,Z479⟩,⟨(R Z1390 u92 92),Z5457,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6702,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R Z3260 u125 125)⟩,⟨⟨Z635,Z4878,Z635,Z635⟩,⟨Z1743,Z5719,Z1743,Z1743⟩,⟨(R u57 Z2522 57),Z6876,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3501⟩,⟨⟨Z859,Z5045,Z859,Z859⟩,⟨Z1925,Z5820,Z1925,Z1925⟩,⟨(R u100 Z2698 100),Z7093,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3822,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z5212,Z935,Z935⟩,⟨(R u103 (R u71 Z2018 71) 103),Z5851,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7182,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z4403,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5367,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2233,Z6358,Z2233,Z2233⟩,⟨(R u57 Z3021 57),Z7484,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z519,Z4802,Z519,Z519⟩,⟨(R (R Z1495 u94 94) u125 125),Z5481,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2393 126),Z6760,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3327⟩,⟨⟨Z693,Z4922,Z693,Z693⟩,⟨(R u103 (R u100 Z1796 100) 103),Z5751,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨Z2596,Z6900,Z2596,Z2596⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1008 84),Z5263,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u103 (R u100 Z2062 100) 103),Z5970,(R u103 (R u100 Z2062 100) 103),(R u103 (R u100 Z2062 100) 103)⟩,⟨(R u117 Z2852 117),Z7266,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4667,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),Z5385,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2255,Z6478,Z2255,Z2255⟩,⟨(R u121 Z3059 121),Z7683,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z555,Z4824,Z555,Z555⟩,⟨(R u96 Z1642 96),Z5502,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2430,Z6791,Z2430,Z2430⟩,Z3390⟩,⟨⟨(R u7 Z725 7),Z4955,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1858 100),Z5777,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2634,Z6939,Z2634,Z2634⟩,Z3644⟩⟩,⟨⟨⟨Z141,Z4015,Z141,Z141⟩,⟨(R (R Z1070 u69 69) u87 87),Z5285,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u121 Z2125 121),Z6046,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u54 Z2890 54),Z7302,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z456,Z4741,Z456,Z456⟩,⟨(R u28 Z1349 28),Z5406,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2281,Z6642,Z2281,Z2281⟩,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩,⟨⟨(R Z593 u92 92),Z4865,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1703 65),Z5578,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6857,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3454⟩,⟨⟨(R u1 Z817 1),Z5020,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1897 u39 39) u53 53),Z5802,(R (R Z1897 u39 39) u53 53),(R (R Z1897 u39 39) u53 53)⟩,⟨Z2667,Z7014,Z2667,Z2667⟩,Z3710⟩⟩,⟨⟨⟨Z270,Z4247,Z270,Z270⟩,⟨(R u7 Z1135 7),Z5316,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2186,Z6218,Z2186,Z2186⟩,⟨(R u121 Z2952 121),Z7429,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z483,Z4778,Z483,Z483⟩,⟨(R u28 Z1398 28),Z5462,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2330,Z6714,Z2330,Z2330⟩,(R u126 Z3292 126)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4883,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u100 Z1751 100),Z5726,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2541 121),Z6883,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3517⟩,⟨⟨(R u84 Z891 84),Z5054,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u54 Z1936 54),Z5826,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z7124,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),Z5216,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z5856,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7196,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4547,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,Z5372,Z1235,Z1235⟩,⟨Z2238,Z6382,Z2238,Z2238⟩,⟨(R u57 Z3031 57),Z7518,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z535,Z4806,Z535,Z535⟩,⟨Z1566,Z5486,Z1566,Z1566⟩,⟨Z2402,Z6764,Z2402,Z2402⟩,Z3353⟩,⟨⟨(R Z702 u94 94),Z4930,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1845 100),Z5758,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2611 u118 118),Z6909,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5268,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u100 Z2073 100),Z5986,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u103 Z2857 103),Z7278,(R u103 Z2857 103),(R u103 Z2857 103)⟩⟩,⟨⟨(R u65 Z422 65),Z4683,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,Z5390,Z1288,Z1288⟩,⟨Z2269,Z6506,Z2269,Z2269⟩,⟨(R u28 Z3080 28),Z7777,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u28 Z560 28),Z4851,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5533,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R u103 Z2438 103),Z6811,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3425⟩,⟨⟨Z773,Z4961,Z773,Z773⟩,⟨(R u100 Z1862 100),Z5786,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2652,Z6944,Z2652,Z2652⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4031,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1082,Z5292,Z1082,Z1082⟩,⟨Z2145,Z6094,Z2145,Z2145⟩,⟨Z2910,Z7373,Z2910,Z2910⟩⟩,⟨⟨Z467,Z4746,Z467,Z467⟩,⟨Z1379,Z5411,Z1379,Z1379⟩,⟨(R u100 Z2285 100),Z6666,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z597 u92 92),Z4869,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1720,Z5709,Z1720,Z1720⟩,⟨Z2503,Z6864,Z2503,Z2503⟩,Z3469⟩,⟨⟨(R u65 Z843 65),Z5026,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,Z5808,Z1902,Z1902⟩,⟨(R (R Z2689 u20 20) u36 36),Z7032,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3716⟩⟩,⟨⟨⟨Z293,Z4279,Z293,Z293⟩,⟨(R u7 Z1143 7),Z5321,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2194,Z6250,Z2194,Z2194⟩,⟨(R u121 Z2957 121),Z7459,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z487,Z4784,Z487,Z487⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),Z5467,(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,⟨(R Z2344 u125 125),Z6731,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R u126 Z3302 126)⟩,⟨⟨Z653,Z4888,Z653,Z653⟩,⟨Z1755,Z5732,Z1755,Z1755⟩,⟨(R u121 Z2548 121),Z6887,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3545⟩,⟨⟨Z897,Z5197,Z897,Z897⟩,⟨Z1957,Z5831,Z1957,Z1957⟩,⟨(R u100 Z2706 100),Z7150,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31553 ok31553)
