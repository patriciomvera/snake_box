import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s27558 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125358553464916) (lf 90117) (lf 90117)) (node (lf 97318390243469) (lf 8486457131592242069548) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 9150566957436944203852) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 7305703376888051138596) (lf 3211529) (lf 3211529))) (node (node (lf 918828892453707908) (lf 7822194192156302082076) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802505322663) (lf 7822257256844736544822) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034775) (lf 9150612001129799385178) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162443) (lf 7969930296323065118788) (lf 3162443) (lf 3162443))) (node (node (lf 1946329101) (lf 8265060165114212745244) (lf 1946329101) (lf 1946329101)) (node (lf 14161600707) (lf 1008908577555349562) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563297027211302) (lf 7231916385199915925512) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 92363272028171)) (node (node (lf 1368103) (lf 1144006672785080360) (lf 1368103) (lf 1368103)) (node (lf 5167996941) (lf 1053965465221333056) (lf 5167996941) (lf 5167996941)) (node (lf 202317723713584) (lf 7010483405318030360596) (lf 202317723713584) (lf 202317723713584)) (lf 136351522422836))) (node (node (node (lf 1597603) (lf 126458467762266) (lf 1597603) (lf 1597603)) (node (lf 62125695672361) (lf 8486322028001467220020) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076770979996205891734) (lf 8634040113371674230868) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293463) (lf 7305703377987562766374) (lf 3293463) (lf 3293463))) (node (node (lf 10403094675) (lf 9150395794262824747036) (lf 10403094675) (lf 10403094675)) (node (lf 8120705077) (lf 954863182198407222) (lf 8120705077) (lf 8120705077)) (node (lf 1144037465621479638) (lf 9150666047623862812768) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3318163)) (node (node (lf 1826971) (lf 8043744272225569259548) (lf 1826971) (lf 1826971)) (node (lf 125907840311429) (lf 9371900854828492554298) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175128805) (lf 7969885227341442498568) (lf 16175128805) (lf 16175128805)) (lf 131951865233436)) (node (node (lf 126456052383911) (lf 9371900844932887904296) (lf 126456052383911) (lf 126456052383911)) (node (lf 7449862223) (lf 981896874993221704) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 7305658333195195957270) (lf 1728691) (lf 1728691)) (lf 12482773050))) (node (node (node (lf 11074183301) (lf 128658296356966) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 1144013269854847028) (lf 12282405043) (lf 12282405043)) (node (lf 136903762043093) (lf 9150611997831264501844) (lf 136903762043093) (lf 136903762043093)) (node (lf 3457325) (lf 7969849217236121141290) (lf 3457325) (lf 3457325))) (node (node (lf 117110136283269) (lf 837755296893321244) (lf 117110136283269) (lf 117110136283269)) (node (lf 1532085) (lf 8855392018564662329398) (lf 1532085) (lf 1532085)) (node (lf 123709555343520) (lf 6493884492663606050824) (lf 123709555343520) (lf 123709555343520)) (lf 3162479)) (node (node (lf 12013838499) (lf 9371972895929856196636) (lf 12013838499) (lf 12013838499)) (node (lf 15436669122) (lf 125351037042752) (lf 15436669122) (lf 15436669122)) (node (lf 1925227) (lf 7969660049559096819724) (lf 1925227) (lf 1925227)) (lf 128654135607336)) (node (node (lf 11342766217) (lf 8043591158634331406380) (lf 11342766217) (lf 11342766217)) (node (lf 5839167571) (lf 1008926169741606984) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 7969849208440028119066) (lf 16712130743) (lf 16712130743)) (lf 14630469696))) (node (node (node (lf 11275411588) (lf 7822176177757792567324) (lf 11275411588) (lf 11275411588)) (node (lf 12148170901) (lf 8043744285419708792884) (lf 12148170901) (lf 12148170901)) (node (lf 122060489244874) (lf 8412724221582542372950) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162431) (lf 7453367415764194721854) (lf 3162431) (lf 3162431))) (node (node (lf 1269787) (lf 1035913683047809052) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 8486511180285328752694) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 7969714090555602108424) (lf 1876069) (lf 1876069)) (lf 3408249)) (node (node (lf 88255274414891845003001860) (lf 819747495453573160) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 1026937269984591936) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 7305703363693911605260) (lf 69826572574799) (lf 69826572574799)) (lf 131952938975276)) (node (node (lf 1053944578930204834) (lf 981879282807078956) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5704933397) (lf 1117024657037197384) (lf 5704933397) (lf 5704933397)) (node (lf 1720444884563509310) (lf 7674737335355692335136) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 16107044936)))) (node (node (node (node (lf 155659) (lf 136353669906516) (lf 155659) (lf 155659)) (node (lf 3288719403) (lf 9371900847131911159852) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215052822) (lf 8634085144969901506636) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326217) (lf 7231979450987862016036) (lf 3326217) (lf 3326217))) (node (node (lf 2214731789) (lf 9150359765465805717532) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974220161190) (lf 9150422830154240180278) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825364418639) (lf 9372026973210245202010) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244369) (lf 7969930299621600002122) (lf 3244369) (lf 3244369))) (node (node (lf 10537361549) (lf 8855355975473992138780) (lf 10537361549) (lf 10537361549)) (node (lf 8338874188302428700867) (lf 1116994970222854202) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577847527) (lf 8191147077034557440008) (lf 16577847527) (lf 16577847527)) (lf 100066027552796)) (node (node (lf 88858040197222780681601030) (lf 7822338313941447966760) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724033677) (lf 1035953265466703936) (lf 114912724033677) (lf 114912724033677)) (node (lf 16174948529) (lf 7231979442191768993812) (lf 16174948529) (lf 16174948529)) (lf 12214403126))) (node (node (node (lf 2483101701) (lf 139652607492186) (lf 2483101701) (lf 2483101701)) (node (lf 91880723694654925561987088) (lf 7822257255745224917044) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287348821) (lf 8486484175180238897236) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244321) (lf 7305766428382346068006) (lf 3244321) (lf 3244321))) (node (node (lf 14161207443) (lf 819740898920677404) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1116992771199664182) (lf 1531963) (lf 1531963)) (node (lf 53332690018337) (lf 8855491124144743727206) (lf 53332690018337) (lf 53332690018337)) (lf 3424613)) (node (node (lf 53330676293661) (lf 8634058096983858167836) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026932878448541828) (lf 8486484160886587736122) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175128745) (lf 5534689831825006821388) (lf 16175128745) (lf 16175128745)) (lf 98967321215016)) (node (node (lf 2751782949) (lf 8265123222106065813544) (lf 2751782949) (lf 2751782949)) (node (lf 53331750395977) (lf 963886874261880904) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 7969849206241004863510) (lf 8121147495) (lf 8121147495)) (lf 119859250413626))) (node (node (node (lf 73735) (lf 131957099724906) (lf 73735) (lf 73735)) (node (lf 12550856883) (lf 1026919677798449204) (lf 12550856883) (lf 12550856883)) (node (lf 123159866687700) (lf 9150621005030519259220) (lf 123159866687700) (lf 123159866687700)) (node (lf 3244337) (lf 7231979457584931782704) (lf 3244337) (lf 3244337))) (node (node (lf 954862087049461892) (lf 7896044218846057807900) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1482909) (lf 8265105215404137693238) (lf 1482909) (lf 1482909)) (node (lf 6778806339) (lf 5903624711100845686792) (lf 6778806339) (lf 6778806339)) (lf 3375473)) (node (node (lf 15235080355) (lf 9150666010240467468316) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 954875276826345536) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630361895557480490) (lf 6272568601973985820684) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 98967589650476)) (node (node (lf 11879653513) (lf 819749694476828716) (lf 11879653513) (lf 11879653513)) (node (lf 14430150867) (lf 1035951066443415624) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 7305649331493499338784) (lf 16577781975) (lf 16577781975)) (lf 15704342592))) (node (node (node (lf 221195) (lf 8412471988117571960860) (lf 221195) (lf 221195)) (node (lf 4228309043) (lf 9371909858729212428340) (lf 4228309043) (lf 4228309043)) (node (lf 794715) (lf 9371954913417183887446) (lf 794715) (lf 794715)) (node (lf 3375425) (lf 7674737351848366751806) (lf 3375425) (lf 3375425))) (node (node (lf 120409073885339) (lf 918820090991411228) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356162593) (lf 8486529194683838267446) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848296484) (lf 6493992579054663139336) (lf 195719848296484) (lf 195719848296484)) (lf 3187075)) (node (node (lf 125906229436579) (lf 9150404808059149271080) (lf 125906229436579) (lf 125906229436579)) (node (lf 129206375243971) (lf 1117009263874179136) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090855) (lf 7674701295563557027852) (lf 132507192090855) (lf 132507192090855)) (lf 102266661453876)) (node (node (lf 26941055131661) (lf 954857684640268332) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530437) (lf 8265096220299510841420) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773386943) (lf 8191291205416773091360) (lf 140203773386943) (lf 140203773386943)) (lf 117661435084876)))) (node (node (node (node (lf 548883) (lf 125358687682646) (lf 548883) (lf 548883)) (node (lf 3154468903) (lf 8412724198492798189612) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881943) (lf 9150621000632472748108) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211535) (lf 8781505953182282924068) (lf 3211535) (lf 3211535))) (node (node (lf 5435957257) (lf 7527082315773431414812) (lf 5435957257) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 963870381587300406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321435) (lf 9371972933313251541088) (lf 15101321435) (lf 15101321435)) (lf 3490133)) (node (node (lf 10537312397) (lf 8043735265026314502172) (lf 10537312397) (lf 10537312397)) (node (lf 55530505183301) (lf 8486421110491804434490) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577781927) (lf 7674701293364533772296) (lf 16577781927) (lf 16577781927)) (lf 112160655638556)) (node (node (lf 88859811120685952352403462) (lf 9150503887250951602216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114362968211596) (lf 1117019159478976576) (lf 114362968211596) (lf 114362968211596)) (node (lf 811091) (lf 7305793440084505690132) (lf 811091) (lf 811091)) (lf 119858981978166))) (node (node (node (lf 4630814725) (lf 131956428636256) (lf 4630814725) (lf 4630814725)) (node (lf 131953275011240) (lf 954862082686713908) (lf 131953275011240) (lf 131953275011240)) (node (lf 66526963769431) (lf 8412724220483030745172) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162407) (lf 7969876236634862157862) (lf 3162407) (lf 3162407))) (node (node (lf 1220629) (lf 8043600157037493141532) (lf 1220629) (lf 1220629)) (node (lf 1414164371814563866) (lf 8265060179407863906358) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025179345) (lf 9150666053121420951658) (lf 123710025179345) (lf 123710025179345)) (lf 3359079)) (node (node (lf 15100813469) (lf 8412724189696705167388) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 9371972912422530613306) (lf 1630279) (lf 1630279)) (node (lf 16711983273) (lf 6124985642184786214924) (lf 16711983273) (lf 16711983273)) (lf 11274879016)) (node (node (lf 2751782921) (lf 8855446054063609479208) (lf 2751782921) (lf 2751782921)) (node (lf 101553310987325458780586000) (lf 1035944469373550664) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800663) (lf 7674728322658879438870) (lf 8523800663) (lf 8523800663)) (lf 128655343566906))) (node (node (node (lf 40134926016521) (lf 139654083887216) (lf 40134926016521) (lf 40134926016521)) (node (lf 12550824083) (lf 8043735278220454035508) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007636) (lf 9371999948313946046548) (lf 136354476007636) (lf 136354476007636)) (node (lf 3473717) (lf 8781505959779352690736) (lf 3473717) (lf 3473717))) (node (node (lf 1252030384766599174) (lf 9371783744745506291740) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 35738356244535) (lf 9150548930943806783542) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 7231799291609604079624) (lf 15369789635) (lf 15369789635)) (lf 3482023)) (node (node (lf 1351717) (lf 8264916056523206393896) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 1026932871938015296) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857656139946) (lf 7305604284502109274124) (lf 130857656139946) (lf 130857656139946)) (lf 112161729380396)) (node (node (lf 58826892337187) (lf 8264961094718503436332) (lf 58826892337187) (lf 58826892337187)) (node (lf 14698602707) (lf 1117018059967332424) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 7231979448788838760480) (lf 2039929) (lf 2039929)) (lf 13690830920))) (node (node (node (lf 42334217805837) (lf 9150341751067296202780) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228309015) (lf 8855446060660679245876) (lf 4228309015) (lf 4228309015)) (node (lf 794709) (lf 9372026971011221946454) (lf 794709) (lf 794709)) (node (lf 3547567) (lf 7969903271426765963326) (lf 3547567) (lf 3547567))) (node (node (lf 981886983818403986) (lf 1008892084880998428) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4765294659) (lf 9150620988537844842550) (lf 4765294659) (lf 4765294659)) (node (lf 15369543845) (lf 7969732104954111623176) (lf 15369543845) (lf 15369543845)) (lf 3383707)) (node (node (lf 125905424130181) (lf 8264979106917989695528) (lf 125905424130181) (lf 125905424130181)) (node (lf 128656552321218) (lf 1035945568885194816) (lf 128656552321218) (lf 128656552321218)) (node (lf 1144046262788374758) (lf 7969885229540465754124) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 116560312827956)) (node (node (lf 1351106279510458380) (lf 7822338316140471222316) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 118761551708356) (lf 8855392030659290234956) (lf 118761551708356) (lf 118761551708356)) (node (lf 140203706269886) (lf 7010510435711887654948) (lf 140203706269886) (lf 140203706269886)) (lf 126457528238156)))) (node (node (node (node (lf 1335429) (lf 136353804124246) (lf 1335429) (lf 1335429)) (node (lf 7449468967) (lf 819754092523339828) (lf 7449468967) (lf 7449468967)) (node (lf 122609976631447) (lf 9372062994310682837068) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227925) (lf 8191327236412815376420) (lf 3227925) (lf 3227925))) (node (node (lf 1543675923) (lf 8264952078723155656732) (lf 1543675923) (lf 1543675923)) (node (lf 4362526761) (lf 1035927976698970166) (lf 4362526761) (lf 4362526761)) (node (lf 140202699612375) (lf 9371981940512506298464) (lf 140202699612375) (lf 140202699612375)) (lf 3277145)) (node (node (lf 1564833) (lf 8634031075386093895708) (lf 1564833) (lf 1564833)) (node (lf 125907840311491) (lf 8265096210403906191418) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 7305793433487435923464) (lf 135805726941383) (lf 135805726941383)) (lf 123155772080156)) (node (node (lf 127005875298467) (lf 8486457129393218813992) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 1117024657037197376) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 6272631657866327261206) (lf 2023635) (lf 2023635)) (lf 128655075131446))) (node (node (node (lf 13221568645) (lf 128658162139236) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 1035926877187342388) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 9150593983432754987092) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309863) (lf 7305703380186586021930) (lf 3309863) (lf 3309863))) (node (node (lf 117108525670547) (lf 8633895967397272535068) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824091) (lf 8265096208204882935862) (lf 12550824091) (lf 12550824091)) (node (lf 123709958062288) (lf 5682227753418909384712) (lf 123709958062288) (lf 123709958062288)) (lf 3359083)) (node (node (lf 2885984291) (lf 9150593952646429409308) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 112155286896704) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131956832239784) (lf 7231790286609372577804) (lf 131956832239784) (lf 131956832239784)) (lf 119858042454056)) (node (node (lf 3288670217) (lf 9150620980841263448104) (lf 3288670217) (lf 3288670217)) (node (lf 131956429430988) (lf 1008923970718318664) (lf 131956429430988) (lf 131956429430988)) (node (lf 7986667575) (lf 7231844337501482516506) (lf 7986667575) (lf 7986667575)) (lf 589888))) (node (node (node (lf 9740205152082650513412) (lf 6862945485923151052828) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3557187605) (lf 8634031088580233429044) (lf 3557187605) (lf 3557187605)) (node (lf 6107521051) (lf 8412697199984778100822) (lf 6107521051) (lf 6107521051)) (node (lf 3391803) (lf 7674737344151785357360) (lf 3391803) (lf 3391803))) (node (node (lf 12282159251) (lf 963856087936139292) (lf 12282159251) (lf 12282159251)) (node (lf 11732417495893935570990) (lf 8486484158687564480566) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15504007331) (lf 6493974564656153624584) (lf 15504007331) (lf 15504007331)) (lf 3473779)) (node (node (lf 55528894308389) (lf 7822230227550390878248) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166948361) (lf 1144026463994478656) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929895) (lf 7010501415318493364236) (lf 62129856929895) (lf 62129856929895)) (lf 123156845821996)) (node (node (lf 129205167022243) (lf 7822257251347178405932) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698569875) (lf 1144040757645852744) (lf 14698569875) (lf 14698569875)) (node (lf 2089087) (lf 8781505950983259668512) (lf 2089087) (lf 2089087)) (lf 15033172040))) (node (node (node (lf 112711552966797) (lf 6862963500321660567580) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104730988573316399126) (lf 9150620987438333214772) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 696349) (lf 8634085152666482901082) (lf 696349) (lf 696349)) (node (lf 3293511) (lf 8191327250706466537534) (lf 3293511) (lf 3293511))) (node (node (lf 15944730714125) (lf 1116978477548503068) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 9372062982216054931510) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 7674593206973476683784) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506559)) (node (node (lf 8412490009117514285188) (lf 963862685005905960) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535388921925) (lf 1053962166686400576) (lf 44535388921925) (lf 44535388921925)) (node (lf 139654017663206) (lf 7231799298206673846292) (lf 139654017663206) (lf 139654017663206)) (lf 125356405981236)) (node (node (lf 11879686315) (lf 7896161321232462676012) (lf 11879686315) (lf 11879686315)) (node (lf 1761367) (lf 9150548943038434689100) (lf 1761367) (lf 1761367)) (node (lf 3326211) (lf 7969759141945038684196) (lf 3326211) (lf 3326211)) (lf 139651667968076))))) (node (node (node (node (node (lf 155653) (lf 126458065109076) (lf 155653) (lf 155653)) (node (lf 11879686285) (lf 8634031084182186917932) (lf 11879686285) (lf 11879686285)) (node (lf 103367511432038939215151174) (lf 9371927886321861476428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 7674638258362913259556) (lf 3227913) (lf 3227913))) (node (node (lf 385035) (lf 8043555121041219354652) (lf 385035) (lf 385035)) (node (lf 135802505322647) (lf 8264979114614571089974) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701915) (lf 9150621008329054142554) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260747) (lf 8781587035567761784900) (lf 3260747) (lf 3260747))) (node (node (lf 10805813403) (lf 8412634117704157593628) (lf 10805813403) (lf 10805813403)) (node (lf 15235342531) (lf 1026922976333267002) (lf 15235342531) (lf 15235342531)) (node (lf 16040911075) (lf 7305703361494888349704) (lf 16040911075) (lf 16040911075)) (lf 92369446043676)) (node (node (lf 56628003282983) (lf 954855485617012776) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388872717) (lf 1080987063388209216) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317723467824) (lf 7231844334202947633172) (lf 202317723467824) (lf 202317723467824)) (lf 139650057355316))) (node (node (node (lf 106663500726404) (lf 128657491050586) (lf 106663500726404) (lf 106663500726404)) (node (lf 62126769446957) (lf 8633895980591412068404) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061472918) (lf 9150548947436481200212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326231) (lf 7674638259462424887334) (lf 3326231) (lf 3326231))) (node (node (lf 12013707411) (lf 9371756723147742019612) (lf 12013707411) (lf 12013707411)) (node (lf 8120606761) (lf 963870381587365942) (lf 8120606761) (lf 8120606761)) (node (lf 1843297) (lf 9372026976508780085344) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 1564823) (lf 8265123215508996046876) (lf 1564823) (lf 1564823)) (node (lf 125908377182341) (lf 8043744288718243676218) (lf 125908377182341) (lf 125908377182341)) (node (lf 16711999717) (lf 7969930263337716285448) (lf 16711999717) (lf 16711999717)) (lf 136349911810076)) (node (node (lf 126456052375714) (lf 8043744278822639026216) (lf 126456052375714) (lf 126456052375714)) (node (lf 1712209) (lf 1008918473160097864) (lf 1712209) (lf 1712209)) (node (lf 135255098540210) (lf 7969741119849947774998) (lf 135255098540210) (lf 135255098540210)) (lf 12482838586))) (node (node (node (lf 13221666949) (lf 131956831289446) (lf 13221666949) (lf 13221666949)) (node (lf 12550840499) (lf 918833285130944564) (lf 12550840499) (lf 12550840499)) (node (lf 136904298930391) (lf 9371972926716181774420) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522861) (lf 8191210146121038413866) (lf 3522861) (lf 3522861))) (node (node (lf 810733704834072708) (lf 837755297430192156) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1532077) (lf 9150539923744552026166) (lf 1532077) (lf 1532077)) (node (lf 1859683) (lf 7010393326728413020168) (lf 1859683) (lf 1859683)) (lf 3244399)) (node (node (lf 15235063971) (lf 8634112140179386712092) (lf 15235063971) (lf 15235063971)) (node (lf 126458200121538) (lf 126450682888256) (lf 126458200121538) (lf 126458200121538)) (node (lf 61030076604459) (lf 8191020978444014092300) (lf 61030076604459) (lf 61030076604459)) (lf 131952670539816)) (node (node (lf 97318121808009) (lf 8264952087519248678956) (lf 97318121808009) (lf 97318121808009)) (node (lf 6107603027) (lf 1117012562409111624) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 8191210137324945391642) (lf 17114783975) (lf 17114783975)) (lf 15033172032))) (node (node (node (lf 11275411588) (lf 7895963154052764991516) (lf 11275411588) (lf 11275411588)) (node (lf 12148056213) (lf 8412679166894570913844) (lf 12148056213) (lf 12148056213)) (node (lf 122060489244826) (lf 8486511197877514797142) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244351) (lf 7674728344649111994430) (lf 3244351) (lf 3244351))) (node (node (lf 50031738724379) (lf 1053928081825726492) (lf 50031738724379) (lf 50031738724379)) (node (lf 139650796044470) (lf 8634085132875273601078) (lf 139650796044470) (lf 139650796044470)) (node (lf 195719848542276) (lf 8781370829800298774536) (lf 195719848542276) (lf 195719848542276)) (lf 3424633)) (node (node (lf 88255274414894044227608580) (lf 819747495990444072) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 58829979623499) (lf 1035944469373550656) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 7969786150348663422988) (lf 69826438324327) (lf 69826438324327)) (lf 136350985551916)) (node (node (lf 128655344099490) (lf 1008900880973955116) (lf 128655344099490) (lf 128655344099490)) (node (lf 5973385285) (lf 1144046255204073544) (lf 5973385285) (lf 5973385285)) (node (lf 1720444884026638398) (lf 7969885240535582031904) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 16643981384)))) (node (node (node (node (lf 286731) (lf 139652204838996) (lf 286731) (lf 286731)) (node (lf 3288719399) (lf 8265123224305089069100) (lf 3288719399) (lf 3288719399)) (node (lf 119311441748167) (lf 9150593979034708475980) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195149) (lf 7305766427282834440228) (lf 3195149) (lf 3195149))) (node (node (lf 3288473613) (lf 6715425576528734748700) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974220161174) (lf 100060390490166) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12913288357932669026382) (lf 9372063002007264231514) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3342673)) (node (node (lf 88521223348365) (lf 9150503880653881835548) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 981886979388538938) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 8781442887394336833544) (lf 16040911047) (lf 16040911047)) (lf 102265050841116)) (node (node (lf 88859811084653856798556166) (lf 8265060171711282511912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114362968260804) (lf 1053967664244621376) (lf 114362968260804) (lf 114362968260804)) (node (lf 132507124760752) (lf 7305766418486741418004) (lf 132507124760752) (lf 132507124760752)) (lf 112162400469046))) (node (node (node (lf 4630585349) (lf 125359358771296) (lf 4630585349) (lf 4630585349)) (node (lf 91882494649641645491159056) (lf 8264979113515059462196) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48934106603593) (lf 8634058127770183745620) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277089) (lf 7969849215037097885734) (lf 3277089) (lf 3277089))) (node (node (lf 12013756563) (lf 7527091322972686172188) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 1144014369366540342) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332689952801) (lf 9150639029324633423974) (lf 53332689952801) (lf 53332689952801)) (lf 3457381)) (node (node (lf 1297071879269613584) (lf 8855419025868775440412) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 1026937276495052932) (lf 9371927876426256826426) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16711999657) (lf 5682263784414951669772) (lf 16711999657) (lf 16711999657)) (lf 100066832859176)) (node (node (lf 22542605918217) (lf 9150566937645734903848) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843418185) (lf 981901273039798344) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147479) (lf 8191210135125922136086) (lf 8121147479) (lf 8121147479)) (lf 123157785346106))) (node (node (node (lf 188423) (lf 136355146301546) (lf 188423) (lf 188423)) (node (lf 12282388643) (lf 7822338320538517733428) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867454570708) (lf 9371981933915436531796) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309873) (lf 7674701315354766327856) (lf 3309873) (lf 3309873))) (node (node (lf 7822230220957683957892) (lf 8043618171436002656284) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1417373) (lf 8412679167994082541622) (lf 1417373) (lf 1417373)) (node (lf 7181492323) (lf 6493920521460625080328) (lf 7181492323) (lf 7181492323)) (lf 3408241)) (node (node (lf 12013887651) (lf 9372062967922403770396) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 963882476215304256) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962059) (lf 6493929530858903093260) (lf 131407411962059) (lf 131407411962059)) (lf 100067101294636)) (node (node (lf 792726454291169416) (lf 819749695013699628) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14698586323) (lf 1053965465221333064) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 7969741125347505913888) (lf 16577781943) (lf 16577781943)) (lf 16107044928))) (node (node (node (lf 352267) (lf 8486258964412544385052) (lf 352267) (lf 352267)) (node (lf 3691405351) (lf 8265123228703135580212) (lf 3691405351) (lf 3691405351)) (node (lf 745557) (lf 9150621006130030886998) (lf 745557) (lf 745557)) (node (lf 3408193) (lf 7969885257028256448574) (lf 3408193) (lf 3408193))) (node (node (lf 14698111123) (lf 954848888547246108) (lf 14698111123) (lf 14698111123)) (node (lf 4362477601) (lf 8634103147273783115830) (lf 4362477601) (lf 4362477601)) (node (lf 15369789637) (lf 7010501413119470108680) (lf 15369789637) (lf 15369789637)) (lf 3219847)) (node (node (lf 125905692598437) (lf 9371765736944066543656) (lf 125905692598437) (lf 125905692598437)) (node (lf 129207314784459) (lf 1144030862041055296) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203907735787) (lf 7969849200743446724620) (lf 140203907735787) (lf 140203907735787)) (lf 12080119860)) (node (node (lf 24741897609229) (lf 963864884029227052) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530389) (lf 8412670172889455689804) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204243271902) (lf 8191327234213792120864) (lf 140204243271902) (lf 140204243271902)) (lf 119860458373196)))) (node (node (node (node (lf 548899) (lf 126458199326806) (lf 548899) (lf 548899)) (node (lf 4228243499) (lf 9150593961442522431532) (lf 4228243499) (lf 4228243499)) (node (lf 135804250415303) (lf 9371981929517390020684) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244303) (lf 7305793448880598712356) (lf 3244303) (lf 3244303))) (node (node (lf 3288604689) (lf 7822230220953321111580) (lf 3288604689) (lf 3288604689)) (node (lf 4362526773) (lf 981884780365217846) (lf 4362526773) (lf 4362526773)) (node (lf 140202833862871) (lf 8634112177562782056544) (lf 140202833862871) (lf 140202833862871)) (lf 3359063)) (node (node (lf 720662262378037388) (lf 8265096193911231774748) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042054213) (lf 8633995063081749282874) (lf 55531042054213) (lf 55531042054213)) (node (lf 15503777959) (lf 7969849198544423469064) (lf 15503777959) (lf 15503777959)) (lf 116558702215196)) (node (node (lf 100616656707747) (lf 8043735271623384268840) (lf 100616656707747) (lf 100616656707747)) (node (lf 5436465227) (lf 1144040757645852736) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 8191237155624174780436) (lf 811059) (lf 811059)) (lf 123157516910646))) (node (node (node (lf 9463472261) (lf 136354475212896) (lf 9463472261) (lf 9463472261)) (node (lf 16107577516) (lf 963869282075672628) (lf 16107577516) (lf 16107577516)) (node (lf 66526426882121) (lf 8486511196778003169364) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211559) (lf 7674737338654227218470) (lf 3211559) (lf 3211559))) (node (node (lf 46732801187861) (lf 8264961085922410414108) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414162721943142426) (lf 8412634131997808754742) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025179297) (lf 9372063010803357253738) (lf 123710025179297) (lf 123710025179297)) (lf 3408231)) (node (node (lf 15033704604) (lf 8486511165991677591580) (lf 15033704604) (lf 15033704604)) (node (lf 56630687899719) (lf 9371981919621785370682) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712081577) (lf 6272559594774731063308) (lf 16712081577) (lf 16712081577)) (lf 112161460944936)) (node (node (lf 3288670245) (lf 9150593959243499175976) (lf 3288670245) (lf 3288670245)) (node (lf 101553901283135817486237712) (lf 1053958868151468104) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800631) (lf 7674737329858134196246) (lf 8523800631) (lf 8523800631)) (lf 131953878499386))) (node (node (node (lf 9740061023700435124228) (lf 139654620758136) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6863008549520194945170) (lf 8265096207105371308084) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 9150666041026793046100) (lf 1794139) (lf 1794139)) (node (lf 3424567) (lf 7305793455477668479024) (lf 3424567) (lf 3424567))) (node (node (lf 1252047976952643590) (lf 85766739329052) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 69823350956091) (lf 9371909859828724056118) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789603) (lf 7305586267904576503816) (lf 15369789603) (lf 15369789603)) (lf 3359091)) (node (node (lf 55528894275619) (lf 9150359772062875484200) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166964745) (lf 1053954470104891456) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857655943338) (lf 7010483400919983849484) (lf 130857655943338) (lf 130857655943338)) (lf 116559775957036)) (node (node (lf 58827831877675) (lf 9150404810258172526636) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134467) (lf 1144039658134208584) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161176) (lf 7674701306558673305632) (lf 206716307161176) (lf 206716307161176)) (lf 14227767368))) (node (node (node (lf 80999653353768227677749252) (lf 9371702679952213475356) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691307031) (lf 9150593965840568942644) (lf 3691307031) (lf 3691307031)) (node (lf 794701) (lf 9372062999808240975958) (lf 794701) (lf 794701)) (node (lf 3162439) (lf 7969930293024530235454) (lf 3162439) (lf 3162439))) (node (node (lf 1286173) (lf 1026906483658915868) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 9371981917422762115126) (lf 5033730115) (lf 5033730115)) (node (lf 125909249589412) (lf 6494001586253917896712) (lf 125909249589412) (lf 125909249589412)) (lf 3408255)) (node (node (lf 125906229436549) (lf 9371783751342576058408) (lf 125906229436549) (lf 125906229436549)) (node (lf 128657491853515) (lf 1144031961552699456) (lf 128657491853515) (lf 128657491853515)) (node (lf 131957436268774) (lf 7969930265536739541004) (lf 131957436268774) (lf 131957436268774)) (lf 117659824472116)) (node (node (lf 1351104630041640972) (lf 8043699245025388494892) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 118761551708308) (lf 9150539935839179931724) (lf 118761551708308) (lf 118761551708308)) (node (lf 3187075) (lf 7674593222366639472676) (lf 3187075) (lf 3187075)) (lf 128656551526476)))) (node (node (node (node (lf 1597573) (lf 139652339056726) (lf 1597573) (lf 1597573)) (node (lf 7449600047) (lf 819754093060210740) (lf 7449600047) (lf 7449600047)) (node (lf 9076798002144061571270) (lf 8043744303011894837332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162391) (lf 8781623046772594769956) (lf 3162391) (lf 3162391))) (node (node (lf 1812111379) (lf 8412526031313100505116) (lf 1812111379) (lf 1812111379)) (node (lf 8120705079) (lf 1053942375476887606) (lf 8120705079) (lf 8120705079)) (node (lf 14967070935) (lf 8855491120846208843872) (lf 14967070935) (lf 14967070935)) (lf 3178845)) (node (node (lf 1826977) (lf 8855392004271011168284) (lf 1826977) (lf 1826977)) (node (lf 125908377182403) (lf 8412670162993851039802) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 7674728314962298044424) (lf 131407143297191) (lf 131407143297191)) (lf 125354795368476)) (node (node (lf 100066833784994) (lf 8634031081983163662376) (lf 100066833784994) (lf 100066833784994)) (node (lf 7449731147) (lf 1144050653250650176) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 6493992586751244533782) (lf 2023603) (lf 2023603)) (lf 131953610063926))) (node (node (node (lf 10000375941) (lf 131956697071716) (lf 10000375941) (lf 10000375941)) (node (lf 3691421747) (lf 1053941275965259828) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 9371954912317672259668) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195179) (lf 7969786166841337839658) (lf 3195179) (lf 3195179))) (node (node (lf 117110136283283) (lf 8855256896282189807644) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550758555) (lf 8412670160794827784246) (lf 12550758555) (lf 12550758555)) (node (lf 123709958062240) (lf 5903588682303826657288) (lf 123709958062240) (lf 123709958062240)) (lf 3391851)) (node (node (lf 2886000675) (lf 9371954881531346681884) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 116553870278720) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136354878750888) (lf 7305577262904345001996) (lf 136354878750888) (lf 136354878750888)) (lf 123156577386536)) (node (node (lf 11342766245) (lf 9150666016837537234984) (lf 11342766245) (lf 11342766245)) (node (lf 16107839692) (lf 1053959967663112264) (lf 16107839692) (lf 16107839692)) (node (lf 17114800375) (lf 7305631313796454940698) (lf 17114800375) (lf 17114800375)) (lf 13690830912))) (node (node (node (lf 9740205152083120300038) (lf 756690503600504860) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3557072917) (lf 8855392017465150701620) (lf 3557072917) (lf 3557072917)) (node (lf 52232909840411) (lf 8486484176279750525014) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440955) (lf 7969885249331675054128) (lf 3440955) (lf 3440955))) (node (node (lf 118209782145171) (lf 981870486714056732) (lf 118209782145171) (lf 118209782145171)) (node (lf 11732696719620923899950) (lf 8855419040162426601526) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 15772442819) (lf 7231844327605877866504) (lf 15772442819) (lf 15772442819)) (lf 3506547)) (node (node (lf 55528894341157) (lf 8264952085320225423400) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852041) (lf 963886874261880896) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826572574827) (lf 7969732107153134878732) (lf 69826572574827) (lf 69826572574827)) (lf 125355869110316)) (node (node (lf 102266125508770) (lf 9371783753541599313964) (lf 102266125508770) (lf 102266125508770)) (node (lf 8043744303020015894674) (lf 1080992560946430024) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826438225983) (lf 7305793446681575456800) (lf 69826438225983) (lf 69826438225983)) (lf 15301640264))) (node (node (node (lf 94568470126724) (lf 774704902110019612) (lf 94568470126724) (lf 94568470126724)) (node (lf 105015642841255) (lf 9150639001836842729524) (lf 105015642841255) (lf 105015642841255)) (node (lf 630813) (lf 8855446081551400173658) (lf 630813) (lf 630813)) (node (lf 3342663) (lf 8781623061066245931070) (lf 3342663) (lf 3342663))) (node (node (lf 18143888187405) (lf 1144000075715379228) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 102259413745722) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 7969741112153366380552) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539327)) (node (node (lf 8412526037914533249156) (lf 1008898681950699560) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388921869) (lf 1117012562409111616) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 7010456383720266088468) (lf 1974385) (lf 1974385)) (lf 126455917625396)) (node (node (lf 11611234469) (lf 8043735273822407524396) (lf 11611234469) (lf 11611234469)) (node (lf 52232775721031) (lf 8412697194487219961932) (lf 52232775721031) (lf 52232775721031)) (node (lf 3482023) (lf 8781415881189735350308) (lf 3482023) (lf 3482023)) (lf 117661971955796))))) (node (node (node (node (node (lf 286725) (lf 128657088397396) (lf 286725) (lf 286725)) (node (lf 11611185293) (lf 8855392013067104190508) (lf 11611185293) (lf 11611185293)) (node (lf 103367511432038939215151126) (lf 8412724216084984234060) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 7969786163542802956324) (lf 3260681) (lf 3260681))) (node (node (lf 9961593105863934033926) (lf 8264916049926136627228) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 135801968320663) (lf 8412553067204515938358) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701911) (lf 9371981937213971415130) (lf 69825498701911) (lf 69825498701911)) (node (lf 3342667) (lf 7969930297422576746566) (lf 3342667) (lf 3342667))) (node (node (lf 86322065875085) (lf 8486421093999130017820) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1035930175722225722) (lf 14161633475) (lf 14161633475)) (node (lf 15504007367) (lf 7674638242969750470664) (lf 15504007367) (lf 15504007367)) (lf 94568469331996)) (node (node (lf 56628540153895) (lf 1008898681950765096) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724082885) (lf 1117015860944044096) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194321) (lf 7305631310497920057364) (lf 16175194321) (lf 16175194321)) (lf 102266795671606))) (node (node (node (lf 1089541) (lf 131956025983066) (lf 1089541) (lf 1089541)) (node (lf 62125695672337) (lf 9150404814656219037748) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798001593970114710) (lf 8265123246295321624660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178785) (lf 7969786164642314584102) (lf 3178785) (lf 3178785))) (node (node (lf 14161191059) (lf 6863008536317934354460) (lf 14161191059) (lf 14161191059)) (node (lf 8120705065) (lf 1035927976699035702) (lf 8120705065) (lf 8120705065)) (node (lf 6510338129) (lf 9372063005305799114848) (lf 6510338129) (lf 6510338129)) (lf 3375461)) (node (node (lf 1826967) (lf 8412697168098940895260) (lf 1826967) (lf 1826967)) (node (lf 1026937276964839618) (lf 9371909862027747311674) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15504023721) (lf 8191327221019652587528) (lf 15504023721) (lf 15504023721)) (lf 139648446742556)) (node (node (lf 1384489) (lf 8486466136592473571368) (lf 1384489) (lf 1384489)) (node (lf 53331750412361) (lf 1117004865827602504) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 6494019608349008805910) (lf 2023543) (lf 2023543)) (lf 116560715481146))) (node (node (node (lf 13221798021) (lf 136354877866086) (lf 13221798021) (lf 13221798021)) (node (lf 12148170915) (lf 954862082686779444) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930389) (lf 8634112170965712289876) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178801) (lf 8781505956480817807402) (lf 3178801) (lf 3178801))) (node (node (lf 954848892909928580) (lf 7527109337371195686940) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1532061) (lf 9371900852629469298742) (lf 1532061) (lf 1532061)) (node (lf 6913040483) (lf 7969624018563054534664) (lf 6913040483) (lf 6913040483)) (lf 3285391)) (node (node (lf 11476983971) (lf 9150620974244193681436) (lf 11476983971) (lf 11476983971)) (node (lf 15436792007) (lf 136347495497792) (lf 15436792007) (lf 15436792007)) (node (lf 1630363545429098570) (lf 8781316788803793485836) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 136350717116456)) (node (node (lf 11879653541) (lf 8412526040109193527340) (lf 11879653541) (lf 11879653541)) (node (lf 6107619411) (lf 1144034160575987784) (lf 6107619411) (lf 6107619411)) (node (lf 17114783959) (lf 8191327230915257237530) (lf 17114783959) (lf 17114783959)) (lf 15301640256))) (node (node (node (lf 1376393) (lf 8043537106642709839900) (lf 1376393) (lf 1376393)) (node (lf 99517749035156) (lf 8486466143189543338036) (lf 99517749035156) (lf 99517749035156)) (node (lf 122060489179290) (lf 8855446079352376918102) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309887) (lf 7969876249829001691198) (lf 3309887) (lf 3309887))) (node (node (lf 14698127515) (lf 1116978477548437532) (lf 14698127515) (lf 14698127515)) (node (lf 4362592305) (lf 8855446061760190873654) (lf 4362592305) (lf 4362592305)) (node (lf 195719848542244) (lf 6125057697579801018376) (lf 195719848542244) (lf 195719848542244)) (lf 3449251)) (node (node (lf 99517145063587) (lf 7822239234749645635624) (lf 99517145063587) (lf 99517145063587)) (node (lf 99739700883462732043010058) (lf 1053958868151468096) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110621361578709332299202606) (lf 8781442889593360089100) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 139649520484396)) (node (node (lf 1417261) (lf 1116987273641459756) (lf 1417261) (lf 1417261)) (node (lf 5704818709) (lf 7896161338824648720460) (lf 5704818709) (lf 5704818709)) (node (lf 140204310388959) (lf 8781541979780278698016) (lf 140204310388959) (lf 140204310388959)) (lf 17046683720)))) (node (node (node (node (lf 548875) (lf 119861129461846) (lf 548875) (lf 548875)) (node (lf 4228259887) (lf 8412697176895033917484) (lf 4228259887) (lf 4228259887)) (node (lf 119311441748119) (lf 9371954907919625748556) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244301) (lf 7969849213937586257956) (lf 3244301) (lf 3244301))) (node (node (lf 2214731785) (lf 810733699129049116) (lf 2214731785) (lf 2214731785)) (node (lf 1107986125593821334) (lf 918834384642506806) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025195735) (lf 8634103170363527299168) (lf 123710025195735) (lf 123710025195735)) (lf 3391829)) (node (node (lf 10805813397) (lf 9371864809538799108124) (lf 10805813397) (lf 10805813397)) (node (lf 55530236715075) (lf 1144016568389795898) (lf 55530236715075) (lf 55530236715075)) (node (lf 16040911015) (lf 7231979435594699227144) (lf 16040911015) (lf 16040911015)) (lf 10469507100)) (node (node (lf 88859811120682653817520134) (lf 8486421100596199784488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114362968260748) (lf 1144039658134208576) (lf 114362968260748) (lf 114362968260748)) (node (lf 974947) (lf 7674701299961603538964) (lf 974947) (lf 974947)) (lf 116560447045686))) (node (node (node (lf 1409392645) (lf 126458870415456) (lf 1409392645) (lf 1409392645)) (node (lf 132503030833321) (lf 8412553066105004310580) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526426882133) (lf 9150566961834990714964) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195173) (lf 7305793449980110340134) (lf 3195173) (lf 3195173))) (node (node (lf 14161240211) (lf 7822239228152575868956) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629418) (lf 7822338321638029361206) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510223393) (lf 9150666050922397696102) (lf 6510223393) (lf 6510223393)) (lf 3506533)) (node (node (lf 1297089471455658000) (lf 9150566931048665137180) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 8412670172895966150788) (lf 8412724206189379584058) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081637) (lf 5903624713299868942348) (lf 16712081637) (lf 16712081637)) (lf 102265856147496)) (node (node (lf 3288670247) (lf 8412724196293774934056) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192781) (lf 1008922871206674504) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 8781505945485701529622) (lf 8121147447) (lf 8121147447)) (lf 125356808634426))) (node (node (node (lf 319495) (lf 139653681234026) (lf 319495) (lf 319495)) (node (lf 12282388627) (lf 8265060178308352278580) (lf 12282388627) (lf 12282388627)) (node (lf 136354006221012) (lf 8855491114249139077204) (lf 136354006221012) (lf 136354006221012)) (node (lf 3391797) (lf 7969849220534656024624) (lf 3391797) (lf 3391797))) (node (node (lf 954862087519248516) (lf 8264979100320919928860) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 102266662387868) (lf 8486466144289054965814) (lf 102266662387868) (lf 102266662387868)) (node (lf 15504023779) (lf 7010429355525432049672) (lf 15504023779) (lf 15504023779)) (lf 3441009)) (node (node (lf 15235113123) (lf 774711499179786280) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 981896874993221696) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411765419) (lf 7010456379322219577356) (lf 131407411765419) (lf 131407411765419)) (lf 11543248940)) (node (node (lf 1400875) (lf 7822239236948668891180) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 1117015860944044104) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 7969786161343779700768) (lf 16577650871) (lf 16577650871)) (lf 16643981376))) (node (node (node (lf 614411) (lf 8633832917002489233436) (lf 614411) (lf 614411)) (node (lf 3691405335) (lf 8412724202890844700724) (lf 3691405335) (lf 3691405335)) (node (lf 745549) (lf 9371981935014948159574) (lf 745549) (lf 745549)) (node (lf 3473729) (lf 8191246185913173721150) (lf 3473729) (lf 3473729))) (node (node (lf 14698373275) (lf 963856087936204828) (lf 14698373275) (lf 14698373275)) (node (lf 1441187619047604256) (lf 8855464076158700388406) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789605) (lf 7305649318299359805448) (lf 15369789605) (lf 15369789605)) (lf 3416479)) (node (node (lf 99517145063557) (lf 837761893963087912) (lf 99517145063557) (lf 99517145063557)) (node (lf 129207314768067) (lf 981902372551442496) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203907735783) (lf 8191210129628363997196) (lf 140203907735783) (lf 140203907735783)) (lf 12080185396)) (node (node (lf 26941055082509) (lf 1008900880974020652) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112149942421) (lf 8486457149184428113996) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204243271870) (lf 8781650066171335786528) (lf 140204243271870) (lf 140204243271870)) (lf 123158993305676)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128657222615126) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449468971) (lf 8634112148975479734316) (lf 7449468971) (lf 7449468971)) (node (lf 119311441649815) (lf 9150639015030982262860) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260687) (lf 8191237164420267802660) (lf 3260687) (lf 3260687))) (node (node (lf 5436088337) (lf 7896017197248293535772) (lf 5436088337) (lf 5436088337)) (node (lf 3691421737) (lf 1008906378532094006) (lf 3691421737) (lf 3691421737)) (node (lf 15101321431) (lf 8855473106447699329120) (lf 15101321431) (lf 15101321431)) (lf 3424599)) (node (node (lf 1319067) (lf 8412670146501176623132) (lf 1319067) (lf 1319067)) (node (lf 55531042086981) (lf 9371864826031473524794) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 8191210127429340741640) (lf 131407143526599) (lf 131407143526599)) (lf 117658213859356)) (node (node (lf 127004935774371) (lf 8265096200508301541416) (lf 127004935774371) (lf 127004935774371)) (node (lf 5436465223) (lf 1117021358502264896) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 7674755343157132083220) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 125356540198966))) (node (node (node (lf 10000343173) (lf 139653010145376) (lf 10000343173) (lf 10000343173)) (node (lf 16107577512) (lf 1008905279020466228) (lf 16107577512) (lf 16107577512)) (node (lf 53332287332425) (lf 8634085149367948017748) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227943) (lf 7969885243834116915238) (lf 3227943) (lf 3227943))) (node (node (lf 10182836931262867980292) (lf 8412535038512355262492) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819325099) (lf 7896161326730020814902) (lf 12819325099) (lf 12819325099)) (node (lf 123710025113761) (lf 9372063014101892137072) (lf 123710025113761) (lf 123710025113761)) (lf 3424615)) (node (node (lf 1335331) (lf 8634085118581622439964) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 9150666026733141884986) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355549855972) (lf 6493920523659648335884) (lf 136355549855972) (lf 136355549855972)) (lf 116559507521576)) (node (node (lf 26940786647049) (lf 9371954888128416448552) (lf 26940786647049) (lf 26940786647049)) (node (lf 101553901350691461298454544) (lf 1117009263874179144) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798679) (lf 8191327228716233981974) (lf 7986798679) (lf 7986798679)) (lf 136351925076026))) (node (node (node (lf 9740205138888510980100) (lf 6346436651858344083484) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1482805) (lf 8412670159695316156468) (lf 1482805) (lf 1482805)) (node (lf 6376087627) (lf 9372026969911710318676) (lf 6376087627) (lf 6376087627)) (node (lf 3277113) (lf 7674728336952530599984) (lf 3277113) (lf 3277113))) (node (node (lf 1252047979033059334) (lf 918820090991345692) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 69823350956087) (lf 8265123229802647207990) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772475619) (lf 7674521149379438624776) (lf 15772475619) (lf 15772475619)) (lf 3391859)) (node (node (lf 29140078370853) (lf 6715425583125804515368) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852101) (lf 1080976068271767616) (lf 48933703852101) (lf 48933703852101)) (node (lf 129207784521898) (lf 7231844329804901122060) (lf 129207784521898) (lf 129207784521898)) (lf 117659287601196)) (node (node (lf 90067113590792198824411146) (lf 9371765739143089799212) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134419) (lf 1053968763756265544) (lf 14430134419) (lf 14430134419)) (node (lf 16712130777) (lf 7969849211738563002400) (lf 16712130777) (lf 16712130777)) (lf 14362001480))) (node (node (node (lf 81000833945388945089052676) (lf 6641602571436743295004) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 30239992635415) (lf 9371954894725486215220) (lf 30239992635415) (lf 30239992635415)) (node (lf 794653) (lf 8412724223781565628506) (lf 794653) (lf 794653)) (node (lf 3227975) (lf 8191291221909447508030) (lf 3227975) (lf 3227975))) (node (node (lf 18143888236565) (lf 1035913683047874588) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 9150639002936354357302) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 7231871349203642138632) (lf 1892455) (lf 1892455)) (lf 3441023)) (node (node (lf 6641602578041397330052) (lf 92363809095720) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128657491845314) (lf 1008926169741606976) (lf 128657491845314) (lf 128657491845314)) (node (lf 139654084813034) (lf 8191327223218675843084) (lf 139654084813034) (lf 139654084813034)) (lf 119858847760436)) (node (node (lf 1351106279510409228) (lf 8486421102795223040044) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 117112082825364) (lf 9371900864724097204300) (lf 117112082825364) (lf 117112082825364)) (node (lf 3252619) (lf 7969741127546529169444) (lf 3252619) (lf 3252619)) (lf 131955086458956)))) (node (node (node (node (lf 1335443) (lf 123159932829786) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 7822239241346715402292) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 8265105231896812109908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227927) (lf 7010555472807673069606) (lf 3227927) (lf 3227927))) (node (node (lf 1812127763) (lf 8486313007608072929308) (lf 1812127763) (lf 1812127763)) (node (lf 8120623145) (lf 1116992771199598646) (lf 8120623145) (lf 8120623145)) (node (lf 17114587355) (lf 9150639026026098540640) (lf 17114587355) (lf 17114587355)) (lf 3277149)) (node (node (lf 1269911) (lf 9150539909450900865052) (lf 1269911) (lf 1269911)) (node (lf 125908377247941) (lf 8855392020763685584954) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805189808295) (lf 7969876220142187741192) (lf 135805189808295) (lf 135805189808295)) (lf 126454307012636)) (node (node (lf 126455112851618) (lf 8855392010868080934952) (lf 126455112851618) (lf 126455112851618)) (node (lf 6375989319) (lf 954875276826345544) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 7010501420816051503126) (lf 1859795) (lf 1859795)) (lf 136351656640566))) (node (node (node (lf 11074117765) (lf 136354743648356) (lf 11074117765) (lf 11074117765)) (node (lf 3959857203) (lf 1080962874132135988) (lf 3959857203) (lf 3959857203)) (node (lf 12691900407449987481672) (lf 8634103163766457532500) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3375405) (lf 8781442906086034505770) (lf 3375405) (lf 3375405))) (node (node (lf 117108525670533) (lf 9150404801462079504412) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911211163) (lf 8486457137089800208438) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709957996704) (lf 6051162634893771505672) (lf 123709957996704) (lf 123709957996704)) (lf 3441003)) (node (node (lf 11208532131) (lf 8634103132980131954716) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 119852807815232) (lf 127008023044291) (lf 127008023044291)) (node (lf 136355549855912) (lf 7453151215494289850380) (lf 136355549855912) (lf 136355549855912)) (lf 125355600674856)) (node (node (lf 97318121824393) (lf 810742495758942252) (lf 97318121824393) (lf 97318121824393)) (node (lf 16107962577) (lf 1117010363385823304) (lf 16107962577) (lf 16107962577)) (node (lf 16712130791) (lf 7969714100451206758426) (lf 16712130791) (lf 16712130791)) (lf 14227767360))) (node (node (node (lf 11275411588) (lf 756690504137375772) (lf 11275411588) (lf 11275411588)) (node (lf 1387137825643986964) (lf 9150539922645040398388) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066955) (lf 8855419057754612645974) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473723) (lf 8781650074967428808752) (lf 3473723) (lf 3473723))) (node (node (lf 14429905047) (lf 1008892084880932892) (lf 14429905047) (lf 14429905047)) (node (lf 140200551866551) (lf 9150566945342316298294) (lf 140200551866551) (lf 140200551866551)) (node (lf 15772442787) (lf 7305631303900850290696) (lf 15772442787) (lf 15772442787)) (lf 3252619)) (node (node (lf 55528894275589) (lf 9150395800859894513704) (lf 55528894275589) (lf 55528894275589)) (node (lf 12101460473106039095364) (lf 981901273039798336) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 62129856929871) (lf 7969759128750899150860) (lf 62129856929871) (lf 62129856929871)) (lf 126455380754476)) (node (node (lf 128654404575394) (lf 94562832351276) (lf 128654404575394) (lf 128654404575394)) (node (lf 1744981) (lf 1117021358502264904) (lf 1744981) (lf 1744981)) (node (lf 1720444884563640414) (lf 7674728328156437577760) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 15435874376))) (node (node (node (lf 112160656171140) (lf 774704902646890524) (lf 112160656171140) (lf 112160656171140)) (node (lf 105015642841239) (lf 9372062981116543303732) (lf 105015642841239) (lf 105015642841239)) (node (lf 12839366270349736509468) (lf 9150593986731289870426) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3424585) (lf 7674737355146901635140) (lf 3424585) (lf 3424585))) (node (node (lf 2214830101) (lf 7822338307344378200092) (lf 2214830101) (lf 2214830101)) (node (lf 15235326147) (lf 918836583665762362) (lf 15235326147) (lf 15235326147)) (node (lf 13208400238163494748198) (lf 6494019600652427411464) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 15033171975)) (node (node (lf 8412526040113556504708) (lf 1026913080728617000) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167996997) (lf 1026943867054456896) (lf 5167996997) (lf 5167996997)) (node (lf 62129856716849) (lf 7231817312605183361044) (lf 62129856716849) (lf 62129856716849)) (lf 128654940913716)) (node (node (lf 95119232770189) (lf 8265096202707324796972) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775720983) (lf 8486484170782192386124) (lf 52232775720983) (lf 52232775720983)) (node (lf 3383707) (lf 7010555471708161441828) (lf 3383707) (lf 3383707)) (lf 119860995244116))))) (node (node (node (node (node (lf 548869) (lf 131955623329876) (lf 548869) (lf 548869)) (node (lf 792728653582860428) (lf 9150539918246993887276) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511405016791359471638) (lf 8486511192379956658252) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293449) (lf 8781442902787499622436) (lf 3293449) (lf 3293449))) (node (node (lf 1140957193) (lf 8412490002516081475612) (lf 1140957193) (lf 1140957193)) (node (lf 855784546461073558) (lf 8486340043499488362550) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825364451415) (lf 9150666044325327929434) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178833) (lf 8781587036667273412678) (lf 3178833) (lf 3178833))) (node (node (lf 10537361557) (lf 8633995046589074866204) (lf 10537361557) (lf 10537361557)) (node (lf 15235375299) (lf 1053944574500143162) (lf 15235375299) (lf 15235375299)) (node (lf 15504007335) (lf 7969786148149640167432) (lf 15504007335) (lf 15504007335)) (lf 98966515908636)) (node (node (lf 56628540203047) (lf 1116985074618269736) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082829) (lf 1144037459110920256) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194289) (lf 7969714097152671875092) (lf 16175194289) (lf 16175194289)) (lf 12214337590))) (node (node (node (lf 872488965) (lf 136354072559706) (lf 872488965) (lf 872488965)) (node (lf 62126769446953) (lf 837768491032854580) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777753) (lf 8412697198885266473044) (lf 1777753) (lf 1777753)) (node (lf 3211553) (lf 7231979452087373643814) (lf 3211553) (lf 3211553))) (node (node (lf 12013723795) (lf 819740898383806492) (lf 12013723795) (lf 12013723795)) (node (lf 1405189058061565992) (lf 1080963973643829302) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 53332690018385) (lf 9150666049822886068324) (lf 53332690018385) (lf 53332690018385)) (lf 3391845)) (node (node (lf 1827007) (lf 8486484144393913319452) (lf 1827007) (lf 1827007)) (node (lf 954875284410613892) (lf 8265123232001670463546) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16712081639) (lf 8781623031379431981064) (lf 16712081639) (lf 16712081639)) (lf 94569274638376)) (node (node (lf 26940786663461) (lf 9150548923247225389096) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843434569) (lf 1144026463994478664) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523817079) (lf 7305766419586253045782) (lf 8523817079) (lf 8523817079)) (lf 117660227125306))) (node (node (node (lf 7231862348606289805445) (lf 139653412798566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148170899) (lf 1008905279020531764) (lf 12148170899) (lf 12148170899)) (node (lf 1117015867454570708) (lf 8855473099850629562452) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211569) (lf 8781623050071129653290) (lf 3211569) (lf 3211569))) (node (node (lf 954862087519248530) (lf 7822257242551085383708) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1482925) (lf 8043744286519220420662) (lf 1482925) (lf 1482925)) (node (lf 7181475939) (lf 5682263782215928414216) (lf 7181475939) (lf 7181475939)) (lf 3309935)) (node (node (lf 12013854883) (lf 9150638988642703196188) (lf 12013854883) (lf 12013854883)) (node (lf 126458200121538) (lf 139646433034304) (lf 126458200121538) (lf 126458200121538)) (node (lf 1630363545429098538) (lf 6051207673089068548108) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 139649252048936)) (node (node (lf 11342749833) (lf 6863008545114027376684) (lf 11342749833) (lf 11342749833)) (node (lf 5839151123) (lf 1026943867054456904) (lf 5839151123) (lf 5839151123)) (node (lf 17114783927) (lf 6493992592248802672672) (lf 17114783927) (lf 17114783927)) (lf 15435874368))) (node (node (node (lf 106507) (lf 8264898035527627112476) (lf 106507) (lf 106507)) (node (lf 1499191) (lf 8855401024664405458996) (lf 1499191) (lf 1499191)) (node (lf 120410617757850) (lf 9150593984532266614870) (lf 120410617757850) (lf 120410617757850)) (node (lf 3350935) (lf 8781532989073698357310) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 1144000075715313692) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362592289) (lf 9150593966940080570422) (lf 4362592289) (lf 4362592289)) (node (lf 1603336999258325028) (lf 6272631650169745866760) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473785)) (node (node (lf 125905424130211) (lf 8264961092519480180776) (lf 125905424130211) (lf 125905424130211)) (node (lf 120410282221763) (lf 1080980466318344256) (lf 120410282221763) (lf 120410282221763)) (node (lf 110621361574202983892762670) (lf 7231979437793722482700) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 100067638165556)) (node (node (lf 26941055131685) (lf 1144008871808335916) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544182333624451366932) (lf 8043735291414593568844) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140204310388927) (lf 7969930276531855818784) (lf 140204310388927) (lf 140204310388927)) (lf 116561923440716)))) (node (node (node (node (lf 286739) (lf 123159664394326) (lf 286739) (lf 286739)) (node (lf 7449485359) (lf 9150566939844758159404) (lf 7449485359) (lf 7449485359)) (node (lf 122610110881991) (lf 8855464088253328293964) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162383) (lf 8191210142822503530532) (lf 3162383) (lf 3162383))) (node (node (lf 3288473609) (lf 810733699665920028) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974220062870) (lf 954863182198341686) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 140202833862875) (lf 9150612004428334268512) (lf 140202833862875) (lf 140202833862875)) (lf 3473749)) (node (node (lf 10805813389) (lf 7896161312436369653788) (lf 10805813389) (lf 10805813389)) (node (lf 46734412161093) (lf 8043699252721969889338) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781959) (lf 7305766411889671651336) (lf 16577781959) (lf 16577781959)) (lf 10469572636)) (node (node (lf 88859811120685952419553286) (lf 8633995053186144632872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112713499443340) (lf 1053968763756265536) (lf 112713499443340) (lf 112713499443340)) (node (lf 974899) (lf 7969849205141493235732) (lf 974899) (lf 974899)) (lf 117659958689846))) (node (node (node (lf 2483134469) (lf 128657893703776) (lf 2483134469) (lf 2483134469)) (node (lf 11879678120) (lf 98960878862388) (lf 11879678120) (lf 11879678120)) (node (lf 53332287348809) (lf 9371927890719907987540) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309861) (lf 7674728331454972461094) (lf 3309861) (lf 3309861))) (node (node (lf 7748434236364146507923) (lf 7896026204447548293148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629402) (lf 8043699250522946633782) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287299617) (lf 9372063008604333998182) (lf 53332287299617) (lf 53332287299617)) (lf 3539301)) (node (node (lf 1297089473536073744) (lf 9371927859933582409756) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 1026937276964839556) (lf 8855446063959214129210) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175112361) (lf 6051198665889813790732) (lf 16175112361) (lf 16175112361)) (lf 11274813480)) (node (node (lf 26940786663433) (lf 8486511172588747358248) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192777) (lf 1026937269984591944) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800679) (lf 7305793441184017317910) (lf 8523800679) (lf 8523800679)) (lf 126456320278586))) (node (node (node (lf 581639) (lf 136355548954736) (lf 581639) (lf 581639)) (node (lf 12550824099) (lf 7896161325630509187124) (lf 12550824099) (lf 12550824099)) (node (lf 136354476007638) (lf 9150639019429028773972) (lf 136354476007638) (lf 136354476007638)) (node (lf 3424565) (lf 8191210149419573297200) (lf 3424565) (lf 3424565))) (node (node (lf 1237015) (lf 8486340029205837201436) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 8855401025763917086774) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 6493929528659879837704) (lf 15772459235) (lf 15772459235)) (lf 3457393)) (node (node (lf 8338730055520019054755) (lf 7822194198753371848744) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852103) (lf 1008918473160097856) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857656139978) (lf 7231817308207136849932) (lf 130857656139978) (lf 130857656139978)) (lf 11543314476)) (node (node (lf 58827026571307) (lf 7896026213243641315372) (lf 58827026571307) (lf 58827026571307)) (node (lf 14295916691) (lf 1144037459110920264) (lf 14295916691) (lf 14295916691)) (node (lf 9372063017957162926262) (lf 8191147090228696973344) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 17046683712))) (node (node (node (lf 1155085) (lf 8855193845887406506012) (lf 1155085) (lf 1155085)) (node (lf 4228309031) (lf 8486511179185817124916) (lf 4228309031) (lf 4228309031)) (node (lf 745501) (lf 9150639020528540401750) (lf 745501) (lf 745501)) (node (lf 3522881) (lf 8781541996272953114686) (lf 3522881) (lf 3522881))) (node (node (lf 120409073868947) (lf 981870486714122268) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 9371972910223507357750) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 7674584199774221926408) (lf 125909316706469) (lf 125909316706469)) (lf 3359103)) (node (node (lf 125906229469349) (lf 7822257249148155150376) (lf 125906229469349) (lf 125906229469349)) (node (lf 119860459299010) (lf 1008923970718318656) (lf 119860459299010) (lf 119860459299010)) (node (lf 140203773485287) (lf 8781505939988143390732) (lf 140203773485287) (lf 140203773485287)) (lf 112162266251316)) (node (node (lf 1351106279510458404) (lf 1116987273641525292) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119311307415701) (lf 8634031101774372962380) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204243140798) (lf 6494001601647080685604) (lf 140204243140798) (lf 140204243140798)) (lf 125358016593996)))) (node (node (node (node (lf 1204357) (lf 131955757547606) (lf 1204357) (lf 1204357)) (node (lf 4228243495) (lf 9150666019036560490540) (lf 4228243495) (lf 4228243495)) (node (lf 135804250415255) (lf 9150666036628746534988) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293455) (lf 7674737337554715590692) (lf 3293455) (lf 3293455))) (node (node (lf 5436219409) (lf 8043591149838238384156) (lf 5436219409) (lf 5436219409)) (node (lf 8120623157) (lf 1026920777310011446) (lf 8120623157) (lf 8120623157)) (node (lf 17114603743) (lf 9150621011627589025888) (lf 17114603743) (lf 17114603743)) (lf 3490135)) (node (node (lf 1319063) (lf 8486457122796149047324) (lf 1319063) (lf 1319063)) (node (lf 117111747289283) (lf 8043735281518988918842) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 8781505937789120135176) (lf 127008828350631) (lf 127008828350631)) (lf 119857237147676)) (node (node (lf 127005875314855) (lf 8412670153098246389800) (lf 127005875314855) (lf 127005875314855)) (node (lf 6376005711) (lf 1144042956669141056) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 8781623037976501747732) (lf 2023651) (lf 2023651)) (lf 126456051843126))) (node (node (node (lf 11074084997) (lf 126459138850916) (lf 11074084997) (lf 11074084997)) (node (lf 131953275011240) (lf 1026919677798383668) (lf 131953275011240) (lf 131953275011240)) (node (lf 66526963769429) (lf 8855446078252865290324) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260711) (lf 7010555475006696325162) (lf 3260711) (lf 3260711))) (node (node (lf 99516339626131) (lf 8486322014807327686684) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819325083) (lf 8043735279319965663286) (lf 12819325083) (lf 12819325083)) (node (lf 123709622460577) (lf 5460866824533992112136) (lf 123709622460577) (lf 123709622460577)) (lf 3457383)) (node (node (lf 2617548835) (lf 8855446047466539712540) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 9372062984415078187066) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664420122792) (lf 7010429357724455305228) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 117659019165736)) (node (node (lf 2751766537) (lf 9150611973642008690728) (lf 2751766537) (lf 2751766537)) (node (lf 132506252353741) (lf 981902372551442504) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986798647) (lf 7010483408616565243930) (lf 7986798647) (lf 7986798647)) (lf 139650460008506))) (node (node (node (lf 79791760605864921497911300) (lf 6641584557038233780252) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3557187621) (lf 8486457135990288580660) (lf 3557187621) (lf 3557187621)) (node (lf 6376087579) (lf 9372062998708729348180) (lf 6376087579) (lf 6376087579)) (node (lf 3359035) (lf 7969876242132420296752) (lf 3359035) (lf 3359035))) (node (node (lf 10256777044238822162438) (lf 954848888547180572) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 69823216705591) (lf 8412697182392592056374) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007363) (lf 5903651732698609958920) (lf 15504007363) (lf 15504007363)) (lf 3424627)) (node (node (lf 55528357437477) (lf 810740296198815784) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120437257) (lf 1117004865827602496) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 7305631306099873546252) (lf 1957999) (lf 1957999)) (lf 119858310889516)) (node (node (lf 90068884478223274941366282) (lf 837764092986343468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569923) (lf 1080990361923141704) (lf 14698569923) (lf 14698569923)) (node (lf 16712122584) (lf 8191210140623480274976) (lf 16712122584) (lf 16712122584)) (lf 14630469704))) (node (node (node (lf 112710479093893) (lf 6715389547731715719196) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638307581975) (lf 8486529193584326639668) (lf 34638307581975) (lf 34638307581975)) (node (lf 696397) (lf 8486511200076538052698) (lf 696397) (lf 696397)) (node (lf 3260743) (lf 8781587032269226901566) (lf 3260743) (lf 3260743))) (node (node (lf 18143888236557) (lf 1053928081825792028) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 9150666024534118629430) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 7305658325498614562824) (lf 61029808136231) (lf 61029808136231)) (lf 3473791)) (node (node (lf 8412526040113757855906) (lf 954855485616947240) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1679437) (lf 1026940568519524416) (lf 1679437) (lf 1679437)) (node (lf 139654084813030) (lf 8781623033578455236620) (lf 139654084813030) (lf 139654084813030)) (lf 123157382692916)) (node (node (lf 97318390292645) (lf 9371864818334892130348) (lf 97318390292645) (lf 97318390292645)) (node (lf 118761551593620) (lf 8043744298613848326220) (lf 118761551593620) (lf 118761551593620)) (node (lf 3318163) (lf 7305676355290286866468) (lf 3318163) (lf 3318163)) (lf 136353133035596)))) (node (node (node (node (lf 1597587) (lf 125358956118106) (lf 1597587) (lf 1597587)) (node (lf 35737416605737) (lf 8264961099116549947444) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798002144061571222) (lf 8486466160781729382484) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277079) (lf 7231916401692590342182) (lf 3277079) (lf 3277079))) (node (node (lf 10134659219) (lf 8633886960198017777692) (lf 10134659219) (lf 10134659219)) (node (lf 4362510377) (lf 1144014369366474806) (lf 4362510377) (lf 4362510377)) (node (lf 17114587351) (lf 9371999954911015813216) (lf 17114587351) (lf 17114587351)) (lf 3277151)) (node (node (lf 1564827) (lf 9371900838335818137628) (lf 1564827) (lf 1564827)) (node (lf 117111747289221) (lf 9150539925943575281722) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870067985174806694) (lf 7674737322161552801800) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 128653330300956)) (node (node (lf 1035927981128999074) (lf 9150539916047970631720) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 7449731143) (lf 963882476215304264) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 7231862349700968775702) (lf 1859763) (lf 1859763)) (lf 139650191573046))) (node (node (node (lf 13221601413) (lf 139653278580836) (lf 13221601413) (lf 13221601413)) (node (lf 3959873587) (lf 1116991671687970868) (lf 3959873587) (lf 3959873587)) (node (lf 123709622509781) (lf 8855464092651374805076) (lf 123709622509781) (lf 123709622509781)) (node (lf 3391789) (lf 7231979454286396899370) (lf 3391789) (lf 3391789))) (node (node (lf 117110136348821) (lf 9371765730346996776988) (lf 117110136348821) (lf 117110136348821)) (node (lf 855786745484361882) (lf 8634031089679745056822) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1013431976446263456) (lf 6272523563778688778248) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457387)) (node (node (lf 11476967587) (lf 9150611967044938924060) (lf 11476967587) (lf 11476967587)) (node (lf 14362927298) (lf 123151745351744) (lf 14362927298) (lf 14362927298)) (node (lf 136355549839528) (lf 7674512144379207122956) (lf 136355549839528) (lf 136355549839528)) (lf 126455112319016)) (node (node (lf 11879653543) (lf 7822230229749414133804) (lf 11879653543) (lf 11879653543)) (node (lf 1728595) (lf 1144031961552699464) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 7231979445490303877146) (lf 16712130775) (lf 16712130775)) (lf 14362001472))) (node (node (node (lf 1122436) (lf 7527028272577902870556) (lf 1122436) (lf 1122436)) (node (lf 12148170917) (lf 9371900851529957670964) (lf 12148170917) (lf 12148170917)) (node (lf 120410684874907) (lf 9150566962934502342742) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522875) (lf 7305793463174249873470) (lf 3522875) (lf 3522875))) (node (node (lf 117659959222418) (lf 1026906483658850332) (lf 117659959222418) (lf 117659959222418)) (node (lf 17114325179) (lf 8412724203990356328502) (lf 17114325179) (lf 17114325179)) (node (lf 8634112179769926238370) (lf 7674566185375712411656) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375481)) (node (node (lf 88253503491431971867082756) (lf 6863008542915004121128) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12101460469257547055112) (lf 1008922871206674496) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 69826572574823) (lf 7010555458514021908492) (lf 69826572574823) (lf 69826572574823)) (lf 128654404042796)) (node (node (lf 128655344107691) (lf 954857684640202796) (lf 128655344107691) (lf 128655344107691)) (node (lf 5704933445) (lf 1144042956669141064) (lf 5704933445) (lf 5704933445)) (node (lf 1720444884563640382) (lf 8781532972581023940640) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 15704342600))) (node (node (node (lf 112161730035853) (lf 7527046286976412385308) (lf 112161730035853) (lf 112161730035853)) (node (lf 100617327796375) (lf 837769591081353270) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 9371954915616207143002) (lf 1826911) (lf 1826911)) (node (lf 3490121) (lf 7969885260326791331908) (lf 3490121) (lf 3490121))) (node (node (lf 2214830093) (lf 7896125283639350624284) (lf 2214830093) (lf 2214830093)) (node (lf 13624729795) (lf 954865381221597242) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012120989734) (lf 7010555456314998652936) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 15033171979)) (node (node (lf 8412526040113757855876) (lf 1116985074618204200) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 42336231399437) (lf 1035951066443415616) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317723713616) (lf 7305604288900155785236) (lf 202317723713616) (lf 202317723713616)) (lf 131953475846196)) (node (node (lf 11611234445) (lf 8412670155297269645356) (lf 11611234445) (lf 11611234445)) (node (lf 48934106488855) (lf 8855419052257054507084) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 7231916400593078714404) (lf 3178761) (lf 3178761)) (lf 123159530176596))))))
set_option maxRecDepth 524288 in
private def p27558 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d461e483f082570b9c0954f4f8b8a124c2f74f4784e60342313c56b0aa5182e1788334825b00dc0314075825a01d430586269e730bec1954619802e017a306c2f7067d02d6267855480e701cc05a86190c191a2634483b09e233c440964f318bd215da785c2731e993c1e27685a29e0b08f41564ef585ee103c19f46f180420ca2376c14102f11bae0a0817c8dd317142f5410f821e01ea372c2730dbb3ba430f8f4c8b2b1a5c2ca46db85ee0caa369c0730da6183217dc2fd05f6168a36cc0531de63d32033c5c5092617aa017c20b034e022c01781ed00cd0a3e01e810f1e8d0a1e143859b051d1b5e78583368da7180c02946d187423bd2033c0671e0905fe026817e831f01340c745f3809e17ca20ec41d083d1b1e17f850e83ab01ac0ea46c5841a3c1a360c2171e7104ee108813a80af012402b40538092014a02cc04900b10156024805480b7012402d4189809a062219bc04f066d01ce0338072866b013c19a433b809e0cea19cc04f06710636026818c832301340c8418b809a062a06bc04b01ad034e02580d281ab012c06a436580da0d9203ac06700e91afe37286d68d6b1b9435a46958dca1a5233ec6e50cf9194e37286528d531b94354463f8dda18fa30cc6dd0c311a8e3748f308d031ba436046718dd21a02337c6710cdd197e338865e8c8719c432146978d461a5a348c6a30d2119fe351867e8d731b4435f46b78da21ada355c6d10d551a6e378869a8d631bc435c468b8de21ac2333c6670d151a8635086c68c5f1a8431745f98d8a17e234fc6c50d3d1a6636286988cab1b1432a462b8d8a18aa316c6eb0c59165636d85948d3b1b642ca469b8da6165223ec69b08f917e634e847c802b17e400a412b811a01240954ee9809a3ba27a6c09d01a3012c06840338066017276cc5bf1db13d2e17f833e825704ac0294f4989b6008a320c6d10c813d1e102807a8c8f083404982e9045118ee323863a9e47013413b8f229e8b0f442334f438ad617c2332c6a10cc93d0613986388c6b18d436e86628d0b199c3424a0f803e0cb24f0c01f002e0caa0e1c037038527064e08a0f0542278279fc13d02f1185601c805e810b185404248a5914a0b5446043b38afa0eca339c6730bfd3c7678e812e831f063c0424ee984223ba279ec1b10c1f0124042860f0dd217fc02b800502fd3bfe0428eff01a52c462b18b109e7301a479c4f3b84ee18e279cc09d04ee3c3a79bc55917bd184e30980849ddf3bbc04246138c26180c02b4f358092034a756c4ab1d591a2630186889e67079c1144f318c1e02120bfc17f03151b5637686d50b29257e169895e9e5f162411a4f2d809206ac01480529e57180c3244f0785d208aa77ac5db0aca15ec11a4639809218c435086390312003c0028ef48c63012430386211e0d063e318818e9e5316241184f2782460a2233dc6670cf53c962c382348c2318440424ead810a0ed4756860e82573c440954f23813a03420eac2ab03a93c8603581d49e3f1bcc32cc6ed0cb13c7678086288403144c1a241d78402075a371c6e50dc5185e30b80849e371a5c35186f88d1b1bb43464657832e0a222fec5fd0cad3c662d884850bc13c5e019805e9e2b08fc16b82ae8ddf1bc43778ed29e271b7431a4f118c52180e36e86029e1f012c0428eff01ad3c2637886568c171bac3054efd9d361a92778c4e50c67165477886a483af00f403d413b80d6013409d8f0903ae18cc77cc6eb0c7518c677e86348bef00cc03d45f38c6218e42f985f70bfe19e477c4f0d8c26021277ccef900ad19d636e86749e1718e435086789e1304ec0c5461d806a017a2fac04b011e06e4042860f0c2617cc2fa85ff0c3a3c1e029800301a13abe01b8eae9e0b01cc114860b0c8f1bac3234f03806a017277dcefb01093c0636e861c9dcf024c1758ee69dff187477ec6dd0c253bee30a8ebd01a1192e2fb864a9df3001c19b410b82163b8a30dc6e90c353bde0258029011a3b9602980851dca17fa339c6e90ce53bbe77786168c3f187c36286369deb03440298ef38c361ba42ff4ef18de21b4a777c1891ddb17dc31c4eeb8de61aee37686ba82ff18e404285f70c2d05de0bb801902fd3ba609d81889dcf08a404286451dcb1ba43074ee3807601ea770c13d03353b7e09e819c8d9f1bdc2c085fb8bf61b3a76ec5a70bbe3a7674e85d280c300e40304edb87460e2a76cc4410bad3b5e0a381490b453b562d485d29da7169c2f0464d8dda1932768c5b50666100a767c5c10bad17f62fe86689d9b00f40bc4ecb8b661782743c55f06663a1a36bc6d70b293b262dd85ec8d271bc4349464f8dca193a763c01d003e137a762c36b07153b0e2ee857f0dde1bc43644ec1802e007c19341fb827e07ec0ed4ebf85fe0dd2330c6e90cc13af6362861e8a1f0d04282850f0b4505060a081430b4510762e4834108393aee05283da9d73027c0624eb78b76175a75ac4b507793ace29c8eb18b7a175a0e1c1c300c13abe0e380609d5b1ba43434eab8b76170c29a44238846166420e4ea9883e10742e48ea785ee0d02752c17302d2008a751c14503b53a8637086a78dda1a9a74fc5a10b32047408f828a9d3b1b7c74dc6f10ddd3a661e683cf00453a5e11185829d2b08fc16882ac9d2705140d14e91885e0ea47454e8f844607ba746c3ab075e302a745c33306b9) (q (ReplayFast.packedGroup 6 0x1efc19987c6a1470a846274f6d9eda3b52850c14503c5427e05981291b0d42762dd85eea13704a45cc4429886a10dc2148bbca1333c7c2ef50578f021dac14d87669e230a5c54d4515811a3c42044c4130a2901d604480749ea716bc82b40078122001a7a0c1b11e8135666af8d588427085c7a9415f8052057a0eac21303a91b1604986c485e70e4c179509785aa3b2a84ac5290681424e1b983710796424617c83f4a11f13dc19b508d84920a22845c4450bad42262d585d2a10f055c7d950859de60152841c5a10519191e0f386468be715342b94337866e17ca840c1370352062283fc4990199032e02080caa0fb0a843b44d819b02370283dc5b50b5616c465750799e6e11ac23b87ea9e6f1ff4237871297b32f5479b8bd897ab157c2ad8bd4a0ef1ee4150876c8da7009c369507589d241ce7fa8580a0e304dc10b81889d7300d475c506f8796118a836c5a305f641ae26c80229d3b169c74e85dc85e70bcc1bc8364a0d3142c1a05067828a0772369c0870da541960468052910f136c1b4854e90d321a4832887502b2221a832c15502ae226a434c85510d2056c42b503980360be481582412071418e09e81a29f6313147d9855f1f61418676b819ca0bf00fc03d505d80360cfa81dc4f7207501d6016807482ff04dc0bf505b8802034a03ac0fb00e9337e2ce83f499bb0f241fa4cdb99b6337c1a48cdc99ab0d2466a4f119e22014a82cc1d31d29415e2af84f8a0ab157c16a8fcea0a716842cd8424a0a3023c0d7820b0d463bfc2ff800300a5413e1a58d0282ff069c0bf504d83d207b4673504b998233a40f58cfc9bb7376c1a88ddc9f1f16742cb84209e7714fc29e84cd09e536ee26284e29aaf085c79d4d519aa236ec07c8d569aa303ec07a8d5099af0f247c74cc98b4e1772663c36b0a9d32ee1698ed2997332e46648cb701ee331a65cccb9197603e466b4cb981f603d465c504982b613a219bc013000a0cda823c1b119d941161e08ed09ecb0bc47b25043834e06ac68340d78322187c06b467782f60b1c0bc45958b6a16547684335839201920dec1bd00ba00640cd40078c0a19dc1a88335000e01520bfc20b02fd17ce2f9818aa08316742d0814ea07f078c16181dca07b04dc81dc219031540e61f880c8a06f144c7eb50358e461c341508706a0670be41b750318b8e17b2817ced7033540b604e80d6a0570f4c811c3070b45406e021832895b7408c3d9901b1e9e16b416e84931af640ac45d8f7b15b540ae80d85ad1e9e35ec16e902988f22b02813c0790719408e80d80670aae3d3c16784930b5216b46bd8adb2046210c2b78848a04b152c7f4c30706e135ee21f8d7b022e3fa256dcadb08d60b845604adb85c22b6a811c3d120394086247901f85c217ba80ec58f0b1a118c23080e106c20abc6a98544a03716ac2d68acf05c2169480cc4970bdd405e2b690158b8617aa809c3c9202317342d1500f8626403626384e2a0170f442308fa90849402618884e2896b0f2c25a811508c5401e2a28eeb0bb940160fd80b4a0070dac1c750018b9a106a7ffc55b1ffb131c7d185449ff715642658544941f005c5074ff982ae087c0fa4ff7807e02027fac6a90d993fce71782731b613fc60ab84e89fdf0eac2bf4fed8892175a7f5c4431f3d3fa61e484930b8a107a7f3ce9b0bbd194635586509fcb10fc7c44d5f83d6079c6af4d599ab207a46fe4fe3898e13927f0c3cb08cd3f7601380528a07140c2d14db783a60acc2a38d538d7219726a6cd531a9936066c780f91ad5354e7ee8d8101f2354a6a6cd4d1b6d3f7e6e08dd501ee35aa6bdc493097535366bd80fb1a993f7607a80f71a6d3f6e0a2819c9fb33bcc068414b829605342d14fd7827a06ec0ce4fd5813a3bfa7e9c0cd06e93f4603683990d45057e0d5813702bd3f3e2d785de9f9b0c7c066836e9f9704fc0ed4fc9803e3ef474c80c48ddf1bbc36f4f7b87a23dea7e3c4c709cd3f160228f3886f70dec1bc8d389f8716047b1c5fb0dcd1a167b18334802b1a1400a4515881e0c0c2f5851506813f0602080c88133026404e8d2a9dff012c77f4fbf808a008a7dec4d71e43172c2d1463b841208a431d8f209f7706747dcc01900b93ede2078344857b0af40ed4fb583a6156c7224da384e2368a7d9c4c509c93ec627d8faf8d161a92778c4c51de103361e88462818f033400b80c69f5b156c2ef4fab87960fc27d4c2ff06813e9e1f88fa58b32175a7d1c4e3065f1aa435e4325864a006c1974fa18626138a7cfc5bf0bad3e761e583f29f37169c2e94f9986d63d627cbc5d10a693e561e583f49f270b4c1584f918b0a153a7c7c31d07e93e362e684249f1717341454f8987920fca7c3c24104c93e161b584669f070c742794f81876e13027bfc4cf0a9d3df61b584609ef703a42314f79817a0fd27bbc4d309a2008a7bac3cb08c13dce09884bc9ee30c2c1c54f6f847a0aca7b6c6e30d793dae26385489ed3005c0ba469d8d6e1a7203ec03f00f919ce1b9837505f20e4219bc3370ce6015a7b3c4d50a9d3d96015834d066e3d8e33980549caf395c72d83591ca5395e1a683531cad3d861e884609ebf07147944f5d8b0e08ca7adc27701a13d661e8848d08c13bbe034804d042e3bba7a4c4dd1e91146628a85190b453d5e18183010b453d5616480c49ea709dc791861f0311) (ReplayFast.packedGroup 6 0x288c2968a7a84eb0adc6208557058a43fc80b836104ea222c23c88d911c2229c1e085b9099642aa445c2c521fe11e429688bc90eb11c445945018d161b7a13ac2b71882155c16290ff202e0d8423c889d1116223c44a84cb0b6e0f04199842b0a8a1af434a86b50d7e101c13a850090af1b9c35b84f8856f171483f82b70bdd05d60ba8885058a43fc161847910ae22e444f48579882155c16290ff06c2215c80b8875098e151435e86a9111a21ec47088a702b616dc11d8fc707be1afa446c4c70a8a1af4354888d052621da446c15b1fc521d645a829311bd215e80b8361113621d444e888d098e151435e86e30d52421c42b901708e222641db84b9084e288429988a0a15708ec8558544988317c42f58599056e118a53dca3b053629ea510c29b144122164428c4121820b1444988d70a5a4432860cc41110a0b0c1b0911921820b1448f8881123224540ad84c70a4e139488e8916a183221462090c1058a235a860c8851882446415082c5123931060ba8c4121f64302880c4cb0ac642d2860cc410a5a4302851c47518713106442817505860d848848c412146202c3a98801100a056c7f186a50a4e1ac488d8802a14726fc52c8a5f14aa428c0ab853312b1428e7f186a50a4e1ac488d8a5698830edc25c842706c231045b58a3113be2d840ad8b651fc61aac3738f9b16d131068919125214644041508c4102b63f8c35286b122363124294829f133d449689189bf14b2295452e8f9b0dc21a9c35d8fe32236055c52b852912b1448e52f82a118ad442644282c306c230ec86090df08ea30d461889fd02b6131c29384e5223a30ca860c885218211d45af50c1a1be11d486051018542281a86fc47514a530ee23a8c3a910b05d444290fb058a11e488a88850a5a437c162847908e20a8449c50df82ea221423c90df21f70edc25c90fb0a5a113287dc0ed0199383e2e5828c91470f44800488588f205d41618e0f110a0b144519109111a21ec0ad88e306c23f8c35286b111ca239c293911b11c1228e1b0871b0e3e0edc26388a321f61c140ad8fe30d4a1ac42a285570b1614cc11750fb9112252c0ad8fe30d4a1ac488d89450a5243ea451c8a11146223c88086bd0d52403a880d11b0a4e2272442c479110a0b142388934910b383c23c82c322020b141b090ad110a056c23889391276131c29384e51266447635286b1223522162388884a2030b1423889309c1f11e4707910105420b1447151019c1e11e40ba82c3220244741db84b9058a109c46f887b02b63f8c35586e71f36239a88ed10108f20b1488ac47111b9442616288dea2030a84707c479222a11e40ba8e0f21be0edc25c84272202403c162888ea2031aac37382c51f36228a86fc2c5215b11c444c4e0f858a226a6cec3b709792fae1db84b89203442452042b982521dda0bac17521fe0b1415c8901115a235c149889297cb16ec2f5490182ea0ae45f2890097d32afc1498b6497cb43fc5f28a8f052e0a545b4853312ed2f9687f847b05262ab24f8c47b17d5240615c847b14950ae60ba847912020ae245cc8b90526238a480d0ff058a0c1c23b82931155224623b8902860f11dc46a42b9858a11dc4484175858605d416182c5120227c44408893122a056c47e84731226247c87e88d7054224741b8802100360c14183817d21be118c48782b70572168c2e08d9d115927c61618175058624045f4847b17ea292c4f882c521fa2fac0ad90ad17e6443c1b8802100360c14183817d21be118c5f282b70572168c2e08aad1b3b047416a8d9d1c1e100470550ad8542443a480c2c508ee11e44488175058a240423c8477121a241c87e83611206131c880890b06e20c1418390df08c623fc15c83c10b62168c2e085bd115642b488e51218746155c2c5511f807a020288ec90d22362412811c305204505d61b88021003605d288dc4cb0ac61512880c47908ee440288cc2c51125445e2e5908ca22b0b1444f4175860e0be4279852f02e9444e4808be911fa11cc4894be988ea11ec5f4490188ee11c423c8900a223247423d8bf2a21f2d2423d88d6a21b0a8448e510b8ca2097245ec2a11179288676a8a20a213158c51c51078b562dca882c30709bd440e14e8956a2030a8446a50ff85ba171c2f74bbb885a10e45dd50fd85fe0dc2512c31311a522f614988bc92bb257414c8a24a1f70a7c43850f98b8a168a87bc129105508b62c5822d0a7543d674c83f107e60be405c8022a1e73db47fd50918046030c84850f182521c7a62cc48518b13de618f8f78a1df1af4354900ca1db045425d50eb803e006c06450e985421ef2873c3d300454396279816b0a79438e2d982d50bbd43861d1857ea1bf110c2df841aa1bb078c0108374a1b7157c76e50d985422d8a86bc6bb21ab1b2c2bf50d38b5e157c2ee50d19f6616040d384faa19f31342af8c4497af156c2b18bd6a19b085c7a04c958ab6158c64a50cb8ab6158c62350c981661c92863cebb0b454316011825121870f542d1432f898e0cbc80750c1854230e285fc48718c542f62b18edca177011419550b9876e19ca197c32f0a9142de2ac8c4aa16b0ccc27c4bdb9f36174c2d58a6897ab2f545ed50b3867e147a858c55b1db93c4685882a11e2142c65ca829315e942be35c86f70bbd42b611d90ab8d7e1af2854c55f1f9d429e1908390a14b))) (q (q (ReplayFast.packedGroup 6 0x375a6e7ce4f05ce373a884c78122121f328e5c2a50e5147263e691c78f3a0a643a251c585360a9439551c395fe0b5c54751c185aa0b4c54451bf81ca119a7c6c0dd1f19194e32986f4a37b44e439440a3814602942d14ad18b4e2b428ddc29f0f9d25a616990a892bb0f6423149558b5231b2151c2a312d22572151c2a312a946e640587e50856206a8dbc7bd0f7210ac3df51afa35e10b43df51b587ae0dc28d9c55b1d8526f615089bc9b5f36bc40446738ce60e328d8c78d05261dc2610c75308721d3a55ac80508721f7a527c4390ff527e655a8a4e93d727e421c842d13d527e64fc843313d12eee5dd8bb3086630828d7cb3b08662d6a60dcc1b087210b45db4c1b983610cc5d551ad877e1b526d8c42b0ee536be3f1842b103133466d88cd106a236ba20dc421024a106a8d5c4c7201146a67cd85d30542441a8d3c5d120ad46967d283f2a347209c23687f698d716bc63551a185ee0d0a8cfc4c70a89467614d8b7887870f0c1e08b6c9f87156c7e18f9aa3370f1434d50b58ab242d28cccb6b14be0a4c5624f7b891a3dea86ac6a721a945de189907483eb45dc0fa4ad18b6216cc5684a23a33211ac5115199985a11dc60051978c663eca766c13f1d992b562358ad4a217056c8858fc6a32b17242d1906b89ae41aa8c9c31707e946460228329231f00840bc44059e3610128c6c1571d41462e0678286a31305940b68022a30f0f4c7de5179a2f23a3a8c2c29b16c943be877917a9d43174c7508fe29fcf3f9c364515387460e3264acc9522a6328a8c1c67f0d593bae8bd8eeb0bc53176241848518b946062388996a2ff120c242880c9cbb156c1118e5ca15f42bc8bd5139a2720a4c14f872aa2fb0a4c3cf517b898e151a0f9c15b03e645e67f191778c861aba494c471125145d60ab8728a2e73fd42c14fed8b763fb28b8c2930f1d45be1498790a2db132c2db8559030a13ea8b5c15b1f653f860748fe0956b0a4c55a51699eae0d1a8add15b0fb119b62fd866ca2cf0d847fd516587a63a928b1c29d0f0d458605480de9db70d8476d515f844216028aec3d30b453dc61b08f70a2b710ac4075159890a434a8abc2230b01455634586c8a2a7156464c4a4b88e611c452551518ab616cc2ee514fa24e3d8c76a5103803200841934f21899a3c8250cc43708721f624aac9550536440a4aac955054a28628a6c4d302ce13ca853c077214d3aa608b8ea8a29741dc3f1514988e211ac5ba496992d20a4c14a897e85470a84151829712c1451e15082a30e5d10d641987e3086a2022884c29f0e89415e884905698cf0ebc3b6442998ce10a489d880898cf45248a38c66a293307461c84331759451e21684391771319e5e6842b18cd45162d385ad0b522bca8a1c43b0ed9450626585590a8d44fe22783f092bb257451f513d8eee10c43b9513b886210ec3ea44a98fb210cc40744a7894e39d42578dd6894f12a42538dd284a3375473984ab1cf1093e1278251004544e63c382950e5d44de2d685ab1521442689b910905261e7289bd1090f9944d61d78e9692d325a414f8a9ca2670dd41c751318f260a4c3e14ac98b5616b4564512f8612008a896c2f906e133262ad8cc8a257093c26985a2a2530f2422083f0a24f157c2bf4e8787563a1a615c47108d230aa892d0491fea3a5a836c5c320d9384e011824f20d9367e70984011b3d42461998f529e2311d42398906917b11d445e4c09981211ec49a41759e2242440ba4c5989063162848c2c506ea008400f801b060a4242891c15b02b2254288ec5d50b45446688c846d08d2302a88ccc7d08e630022c9c59304b9445e0ad864ea21b172c26c85a29f47121c2418c66991f320463e846f127132062348475125929ae6408469191d22662638fa32235225e44b889908de29aa44bc46908ea225a606cc0d08d211cc601510985420a5c3c34c0d981a11b463f50fb9d42174a46ec8db08d22372860c249202531862438c608c9f193c354825d184a139a85cc30b07e931061e58c40a15711d481a4c138b4e16a4609501b8b92168a788c175079603b42314c4187e23e7417c901a984b0c2c05883f4980b301448584731271301623d8475181529ee53d847308ea240a5f4cbe9169e11ec46e4be988e611d446a4a7b980a11ec4984a5994b2303423d893a94b311cc23a890c91431af435a84fa86e70f2c022804107e905d616188a102ea0b141b9891094a330a42368bec93fb158c88d8eeb1f9d27ee55b84691571265e4fd846913f9244e0aa899692232444234846f1225244661284751221288e2368bf29443092415f494d9eda446a494c46914a1248e88d8eeb113523860ad81591299227e23c889e917b11a449448b988d611c463c48a188f205d41618373058a227e23584711245227623587749137158c2d785dc912b065c88b488d88d611c45354373911a0edc1b9488d86e612f41ba90b90036043a442c29b13bd0ade2008d4284eb12142ee4175910a43fc620855702ea09d415b8be921fe405c1b0889511362d8c59d8b5b099616dc446489ba02e43fc149889586c22af455a8aa1099616d4446c3330a8a1af435a84f885bf03b416f8463111716642f7427582ea2214620855721fe405c1b08a5914ae287426585b70a8a1af435a8a45056e42d45274175910a05d413a888b21fe14b4788488ba1fe) (ReplayFast.packedGroup 6 0xdf42c785ad0b561e4c40781f30d4a18f433484e502ae056c39d8777032e090416482890f861c641678223240e03fc0f841f39e121ac47b740bf8616150421383e30ffe3eac1f883f7103a49a41e6846f0fda1c6489980bf00de07cc3bb437d8616498c41584c724d620c42e986e10dce1aec2fd854906c20df43f6838b07463a5c3e14895a4c620ac2e182c50e3211bc23c881d0ffe3eac21388951d42056c1608776912b16b42d58793101e0b7424c85ee849f498c41584c7201a1a943558f090d621b9c12784270ba649742c785ad0b561cec3c9880f1ede1eac16e88949edf074c159854901c2116483f881c849f498c415900d0d561b9c35286b11e12131c2e1824f0f56074c2a4836124ea1c648ad87ff24f249dc7d583f7103a02fc22c8f6f0eed49e62d0823907e602c405f910b0eed456e235881d1ec2203c8ad9088a4ef49dc1e4880f0b5612a42e9527785f6168c1f984d90086476293ac46f08f220743ff9273879649c6233926f82421182127c2c50e3211ec23784790fda20743ff83cb1f560fcc18b831f049e41b405d9267a4ce1dda92fc2990f85496e92d843924bd1bc600c86f0a4db00ec040526ba4d6149c419526b8a52497439d526988da11dc40e83cb0ffd499e15087c2a4cb0a6c3e152638a4a148c39d925d1065498618e83f0a4bf0fc43ff51e7a3ce008a92ec2a50f85496e21c84a907921ffa8b9d17309d149662e2849f0bdd495e1e891f69e57490c0da8f2a880b16c420285e0a4ab403c21c90faa4a73f9421f925180860fc2927c2d7047e0ab2926c4d50ef5358e26a8d628be7161c2f9524b8142029423151d38abe16bc761508f876e0e2a2b4c5691ecd36e6386872305361c225c9c59923a52c165c98b0505ae2a626aac39f211d353e6a780f901ea35526a7cd4f01f636e26bfcd3b1b0a03dc6bf52438052490a924c01d0185491e286819ca48b052c0ed4f2b9e5608a2129c28704a5490e0da8052a4830ffc3ea523f86c2118231dc017247d0abe11f82ae827304e40f3863aa47f007c194523d8042007c12982faa47722c423688aa9e3b3c74068521384e6484a253c7770ee612143c14251894e0942031c01700c548e60a2819a8c33186406f52378f7e04a438a52358f9e20d409487248acf0e842b342f38afe0bcc8cf5233891e118a918c09f01bd48be022817ca45b16a42b185dc9fd316747f4846693d727ac3b1522b8ab643547f1522987560c447fac57f1fea138a488c91104de488a34ec69d09f143ce35b86f69db73b6c87952278756449a912c36d08c1488e8548efd1f6548860d2921f8ba214f286bd0d70a89487602291f89ec312647b043b3812e0eca309c0490c2505360ef81db029a153a90dc4cf0aa148662b58550a42f021c01386d88daf0e7c09b86d6a42b08f4157521384e238a2908c23d0d35483e7d784fca1a3131437986f50dee1a9c35a85fb21a1437666f84f29f63146c0ce49118b5e3ec203cc079071d227e44f8910a077153486e4fc980423f2281cc30520711b4610d86d09df7012c77d4fcd85f23f3279ac26f20e11b5e27b86d720751a161ab802b00a9001631b860500a600140c54007800e0d4475e8f350022000c342520d80d23f52905c0431d820312904c043064d481e11182eca40b123c25e46ef8dde3e6a089c03f0086044a901c5511d46147a900c0db068210828ffc5cb032e036c14651e7a3c2479a8e5c52f239537366e68e4d05d6375244ed1ff054222743b851ff8f7a11ac3e04fa383d61b4a70cc59f0b2e0a2a635c5a718d531f616987849737383470c8e1a8193010c0644a3b9f4628ec63e4b37966e2e6a8f8c119022545762e6915c92ab41ec4aa51cb859244268849147a3e2451c8e551fda2c61cba861c2411f793e4e0e98f92820f041c23341ef83a607ba081c48d1c76040c25d4e3b891a03326fcc5850aa1358e2b48550987317248614c0b8532274a5f9cc0b187211cc5f94c0b88e211dc6054d5d88e226826adcd5b1c76358c0f58e049ab7356c0f381ed1ab9356e6ad81e91bf1271e16a82d3138d38662ed8e18a3f7478480849e393be11c44f1495d81ce2572808c3d1202104fe09f81e09ed300747b451f985f2008a8fbc30506dd47d61fa85990b423a6409e91f39e4e0a328b2d1eb23ce4592635d07b18d547c68a3876aa3df10047ea4b37966e0b4457c51ed8aaa04fc8f251eb848240428e0c36707150aae155872ca2770a943a34e599a0a39541a68e58970b03942314b698b9647842d14a9da3822a7253fc2d314fd26065c28b6892e71ac42a3496d85ee478a4b5c96b12e60b444c0495f92da257c4b04b8588e22e12254d13b095147a614680a90b45479e2e690c2a3cb076c2aa51e3848a091c01151e18496478220bc417081a168a8f0c24d0045333e6818401199d25b616a82d712d910de3e984370fb14146026905096270f2c23381051f392a7658482d7153928ee2428c5e85630b4c2f08f1f056124064808a3a96232c4458951dfa35e1f328eec5cd07aa09342d151db878a121c76851d99d32008c05c83f2a3af178c7e78c830906325a8eac78908661e3a800d0010b9a474e2d08288a3a31f3c42982a10f05426616990990561473e3ba84870ee5373617282e71b99473616887b6a2ff45fc40e8487101d393e41484811035373e6e782e505d6)) (q (ReplayFast.packedGroup 6 0x10046a284f504ce0354311867b056e0cec028800d00223bec10782151a6a07e4699451b996e04f469780290a36158469b81190246047c0938d2d1a5202646a1808d07fa014c77980d28ac332dc09e851b028a34cc0a382cf0ac234b408a8d2b05570afc1554561828a34cc65b813d0a3634bc014808d00a6181c325839b8c8e0e6a28dcd2f036a0e6e7928d3486730e7c1d0839b1a76350c2078d3c85b71b4469a42b788020ce2035c267033648e40d0813d1a6634bc03582150a360b6c15b8cb68a3709c469b44ad834a32dc109837b996e023409e90371fae34ec27a850d1a8a0e7c7b28d39008a13c433b42f19e9a34aa04ec09d00d209c477d42db8232049c6968ef71a850ade0ca8fb883e715440f940d18a1a0fe4010834701a234ea109c1b71a5d06f60df8d3480af003c6968095037a13d427b8d4500ae34f40938d43023e100469580690dba3f54699820b0be634d20dec137031a18dc75e80d501a310040938d42809f07247974037806e34fc0078d2d012a09c4173804f1e0218a40de404f81aa0344200804f013106f6256812e831309c409b81a9042e062431b8f131d7a3c3400480d0806f09c401b8d31026e06a410b8189042618dc6958ebd01aa1004027c1211a8500de1788271001e34b417382cf02a2033c18580371f0e38640e081bd1a6a08342798d350366255c3808151009e23844be815b040e3b9c7ed839f0a1a35120dec1c11e5d00de0de8d35036607044b0400f806e34ec08c800f1a6d00de01b8d3103820dec00d805c8097006c02f403780ca046469b81c91a6a09bc08b804b1a51003e01b8d31001e0192115d0811a5d035e7d48d3c80970834172804b196e023c7a081b91a6218c4332864b05b60b64114822b0bb20aa40f2857b1d4634cc03585f50ac2351428d85768097046c757805f00ca350c697801b01ae198c02540d7834a3c4c83881c11a61012e10682e505b6176c8348d44801f3abc69781a51e6a18dc75e826f022a045c15b857d1a55002e025827700163c347878f13001e0642005c0090016035a2bed02d1a510ed61cb8eac86f7144c1a042f585f63efa02bc3b5012a013c1c9806d066a34d42be8f0d07260254027806d0afa015c6a184ab0d461a1c1bd405780ae3abc69740578afa013c0368393012a1a8c32282f51e26015c17581b312e9015e2be81a50382015c6988d4505d63cd40bf822b1a6e13d42bd8f308afb0824105820f1a6634c46a281450382491a1bdc395076218541bd42f19a7207040304037806e351428681c11f7500de19a8d3500be185469c82b7006e34bc2be81a7834e0bc427b86791dda40f2304c3351a6915f669881c100c90ade08b8d2902360ada284c13d0ced0ed61a883490a1232da02bc6d700ae32da0fcc1f9045d0ece08f8d2a812f0e148964057841e025c0d283511aaa34c42be8395037634bc01480570c12199c1d9847307691b5e0d281c1038e34c469786d70692142630a8d3885e313dc178839f0675140e2848502886f10dc68e83511d0110de1a4834d1a4510d621a8437143210ec3ff4aef8876496a1c1c3830a363ea41a080210606068c2aa82e10af12a5e4818a8788de2fea542c5df0b4e475a1c1c51b1f520e0a4f3cb0516660b4457949db95de2e341688b3093af275c54b82d71605275e16a82d31509275658282d505a62a1a4e4c4130816168a4e3c9c71392275c16b89e6938f271c4ea82d113b531f659b91cd0f9d2cde63e879e953b2a7459b4d4b85362bba6a3c4c509f907a60f481eb03ce352a0f4cd4703d2366a6bfcd7f10150e0e92c851b06890dfe3fb876f05421eea1bcc3791b2a0dfc69f437987060de469e52598a3649642bc85550b3e05240d180dd1f153ec67d8851b00420d1a932c3a10d45498e145811f015d3bde1d08ef6870f0e1c87e50c985f20caa80dc7870f2604a43844c7d98fa1e1a6bfd0c90f05354616982d515052dce238847510c12c8639d872f02521c0a53fc2d514fd2b165628b2105a22daa592cb2515a60b445b948e192ae23844be4cfd858a1eba673c32b05f20e3266fc01900420caa5f6c47908f62fb24b9c3c9203518f60f781d312e618f265ecd511afd2c6658c8cdf197a079c6604cdf83d207ac6744cbf87de0caa58cccbf19ce07b467e48cd863a337c7c148c79632233423888c6963311d423c8b18a4bf0f5c938525d96be11d446b4c7fa1f6403249cc91d08e224e263cc47508e2245258bcb1708de11ac4634b17919611e458b4b2798f22c9c23a88ca98f311bc23488cc96eb24bc23a8c7e91bb237423a846f16e922f645e893508de31e28bfc4990dd1147e28f8f4b0a9d448e3b3878d01661c22536c1191f15284615087be935b256c5368157138505568918a1102aa26b28bcc387077518ce31984e2871329141508b3a80fb0e2403e515b8346072a727d17f1c9e20d2817cfad1dfa3f8a7b7c4d50aa1093e26a856f0aa102fe05f88330a561cec12788958eee0a7c3e1427b8a3e40bc13d85a28cd3074c8bc424f817e20cc12787930a56195e92f873a88bb055c7f1440f881e3d2a127c5c30482093c286837d85c20a22127c0bf10660b8476441f3860a11741ba40bf817e20bc93287930b8615bc17085ec817f499c05f82c70eb107c61208656817f093c18592631056131c93588310b8622543d581d3017e) (ReplayFast.packedGroup 6 0x1c69d82770016063c1fc81a500a1000e0028d3f006e001c69d800d1a6201b403480831a7a34ac17f811d023e34a469b800b07f20cfa000c0051a7e00dc0068d31000601a400080091a56047408f8d291a6e42147ad4003809634b40028d3f006e001c69d800d1a62000c6a2850b1d4e34e401282170422082c69b8d331a6a049c2f98d430d0a0de42558688804b001469f80370056003479e8d308007001469f80370056001c69d800d1a62013410c8f0d0c1e180c0d5868500aa34bc69c802500060bdc278833f0db60fe47c48eff082a34a2025c0051a7e00dc0068d31001e045c08c8cb71a52433469b403781220254029402b89ea00ac65b80071a76012c1a0402b89ea001c69d800d1a6200dc1a08fa905ee34f469c806d005606c43094037801a34c410b8187030634dc02d80d0800f003469880071a52048c69b8217000a34fc08b8d2d012a00dc65b8351072a015c27b804f1a89015e0d88336809f001469f80071a52045c6968095072a04746958069001a34c402681231a6e085c3518687024a350c2558037196e0d441d88377076a15ec042869f09ea15dc2ec909d091614f4229845b034a34f43099033005634e201bc00d1a6201340028d3f000e34a408b8d2d012a0e5408e8d2b00d2048c69b82171e1a3c4c33a803700be099c01c86191a720fe41a4860a800f001469f8395001a34c40278d2d012a001c2008d43024e048469b8d2b0132085c13b80691df500de0068d311d5e019469781a520e1001e0028d3f009e34b404a8395006e34dc08f8d2b241a0034698820b1a6a00dc69b80051a7e013c6968395012a001c65b800d1a62070c69781a904e6015a01bc0051a7e013c6968395012a001c65b8eaf006e34ba027c0051a7e0e540068d31001e045408d8119196e34ac6a18d37012210043604005800a32dc0078d2d001a34c40278d350416024c0068d31013a350c024806b00d20024695811d023e34a469b805d04ee023204ec09d024a34a204ec1211a56049c69b800d1a6209dc791808d8c3e0232024c39d009234ea046c00d1a62001465b8eaf045501ae0028cb71d5e34bc0068d31009a021430b8ebd1dda02340358d28811b003469881231a6e09bc840406b800a32dc7578d2f001a34c4026805d0132047c0c48d3680bb00347a38d30800b003469880051a6e048c08f8d291a56017475e8f0a80bb001469b81271a86047c08c8d2d011a017469d80491a5601a40068d31009a18147968d2f00d60212024c3a1073235140248d3c80d700346988211041601aa02ec0051a6e047c6958069023234b404681271a86048c6948099001a34c41ce840120b641448f78ebd1a6a08443028d331e5a01746974005801a34c410b809d1a52047409281171a56350c6968069011a001469a858905ce034c312812f09460ef2069c00d1a6201347e886a31a7a0e841ce8d451a76012617f9068800b027469481171a5a023408e8d2b00d204946a1800d1a6206bc1748005025e128c1de800d1a62085c026857b0b0a1b146a292650c89001604e8d29022e34b4046811d1a5601a40928d43001a34c410b804d0c4a18ac3518005073a13d40248d3a813b00346988277042e034c04e8d2d011a3d02069c00d1a62188477681b1001a34c413b8d5720e23ba40478d2f00d734cc69a805d83ee3d7a02dcef300b501261cc80d6801b01240de800d0126023c029cd2d001e32da006c00d05d60b9469681191a6d0036024800d0c92180c06981c1196d00360298049001a017469d81bb1a5e144c7498d3304123cca02ec06b01aa186c024800d028e34dc1068229037607941068cb701aa1a0433080531a5e01740f382711a6634a40a28e9303ba049427a850d0a82350c6a285db0acd051e091811f024e34a404c905b1a8503562ff80d300d632da069c049037e06ec69a8d2f011e490a029c0490376012469780530379027608b81150139014e0358cb70052099c006808f00a617fc330861b01a2017469b40d18246047c04ec2f11a51017604782e5041a3cac16c81e503ce0172035c1c10091017669982a91d45012602481171a5a048c69b800d05ce1cba024c00d1a5201746a2806500d634a40068cb7013a02340248d4103aa035475e860500b6014c1a980291a7640dc697405da48e006402e8d29196e027469480490a36350204ecd2d023234dc08d8d43022a34ac068819d0336491c27a82671a8a3d341d0821b0c420274350808f05b5034669681191a6e0454695800d028e05141558d32809332dc006808d00923514923813d028a34bc699802900a617fc303861b0c9603441cd8d3681a3047c068809901a5012665b8339009200a41bd8d2e80930034035808d0092014c0048fd880930124006808d00d61b647728d2b0436047c69b41d5996e0fe40068d4107fa0ffc6a18d3b0242046c7d88d2b1a5a3514046903700d61b640148d2e80a3417402e400d834a0034008c1a500c9003665b800d1fae084a006ccb7009213d428685130a22351469d839f001a34a4091811d024a045c69b8d2b1a8634b410d85db00d202347b286110c2e34e477c86a10aca15ec008819b247204d469981d503ca08841188d34802306640db827f01b20bd4697400d8a1a35142898d3b073e32dc028800d1a86046c0084051996e066c09e8212802312b4696400d9a76)))) (q (q (q (ReplayFast.packedGroup 6 0x110c22086770c8a16fc1e880650a720de423f80cd08c2109428785130156047c0f88235050e050402782a90d8b2dcc39d43798d461b1441a87ab10621cec1698379105d1b1636886c50d451b463b884710eed1b3e7cf86770b7e149c363c49b20151b1614f8b728d830f4424d8f7c86f3089c2ad83788d47497423c91148d4331542388ca28cf319e43e2469f8f961d0c14f877e800b0014148441f823a107a103c1bf2142081a30dc61b105d1a2641887cb02521c82343cca12136252220ec3d1019a047420e4685893241fc2e28681823e17ba33dce3b091a045425e46798e7a0a7c3bc467788220474066466d907a198633087788ccf275c4ed46659c761234876466385a64852330c2a10f89194605580f088070f1424384028c9b16b42d38ad28c972b442dc8af886bb460c1ae46499476322a2bec5af0af9191e14a837a84eb16c413a464586ce497a31ec5a91a8d051e251814683fb07f476646378bb231aa312c5d10c4918c61e492528c5f173481c462b849a47a2314c5bd216518962d38954895b12b46d74623a38a471a310c4a323010b7e24e82de886f092c8864355976e2f142428bc0869f16648414099813210dc1a9834f0696346a04cc0990c420d641aa8d1e8c4339f41ad8d188133026473f461f888a12e230dd0f10f91185e1e5913e8c27460c748433186620604800410988ce04241c646118abe12fa307c44f1f39182e0cc814e8c13157c86890d28917122c1f84607807e043a083cf9d079631040834603898a3e822ffc4c509f1026604c8e848bfb0f2c1b986ec8beb123c5f245f3877612e22f1c32b007e0e3212ec4e50ca209722edc5db195a158c65845db8ab6157c6554593995e32d42ac8cb28b1b0d9c18c838e8afb132c2b184fa8acf126c5c241bd844206f22b0c56f1ecd15362e3837c85530aa40d981ad1be114761b5927107b20314021803b2005146e26290d30a2f43cc7a9450b8ab6435480644ff8aee153a25fcfe70afd12be2af8092895b12b42198a4e895b1f4c21687d4857b0fbc15e42b7808632fa0f4c2b703d23522255c3cb087e12347ac82f9012e107408b84be89173aa425d445b888a3eaa12ec23d04b91056830828c881f16641f585d687f3157c1bc43b5848245921d9c47511010ec611f86d4874b12641d0c3d11ef90e6e35a8f528733056c353864d0b2613921cbc05d0b3a3e121cac2d31e310e4e7a4855486f70a643b543798d9e178a19cc0bd07de44ba19bc14509be3b1c00c80c286070f2c17bc36b24e10bc6267805d001e400c01e81fd00f50ba628681a085b749bc07842bd808643ac19542b780de07a46cc81ed1b490aae037904d20950aa66fe81b719fd09fe3c482990f7109de00c801d018909c60218f3884a71c7440180b30ef508c601f8f3884574544114cefd2019086e2ad917a842f170c2f7421585a20b5c5a3421383a64502108c0a521cd083e219833310ae3b52106c5471aa60ab2104d26f1e8907e61ec83d71d4907de1688e950bfa0bb20faca3b194907c63638f4b082a094a0f3c4911709077687d84e883b300840ed41d586d6189a0e1c01d002e05e20dec55f20e6421a0c6c1f509c9061e2b585ec83070c7c1fa41478306051c03385ab1019051e0a381838b4e20a20a3c18d030e15b40a38183017d063e17c83748307208c2d6818f037a060c54941bd831e16ac5b6418f831e0a843ba82c10f5106ae11192070cda16020c7c5570b1a063c1d1857f0d961aec2a381d305421dd41638756831f063c24985e90b5a16ac56385a505420a9453081f11345063e2d285ef023212f20c6c5a91041062623c88ee830f16ac2d485ad0ade2b6463b8c5b03070b847a7417f88ee2ff20a3cadb18f5051600f801b018504de2408c70825f316c2428c7681af31ec62e8c8881ab16642d0828a81a70ccc27f40d1a236132c450409d9a4a349c2ed8d12813310dc1ab8d20812b13542678534812713147fa408d861631fa042c3c924c1020e2ac857e80db074c927406b889e0fca034c02309ba076402ec36b0aa9016e49c84792145015e03d838e80ab167c2cb828880a70a1c08e8a2080a31564265863c809f2cdc63e82d505ae1e82026c11f23e1012e16582bc809304f417a40378a160d12015c385077500963178606801f133c279400d8a163a9c8348535060613ca005c50d0aed00262a681e2800f118c1ba40058a2e14742d140038586419c15f4001801a34c40028d3f006e00040058cb7001e34b40018d43024a049c0908d291a6e34ac04c821704ee01a477d83a50011000e0058cb7000a34fc01b80071a76003469883971d5e017c697801b068213d4001817f0c11002e00080051a7e00dc0038d3b001a34c41ad83571a8234e4753860d1dea13d428583f9082a350c6a28d2900920864005920d076634da000c0051a7e00041c98d3d072e350c0038d3b004a103c6a04025801a34c40028d3f00020e5c6a181271a6e04946948277023634b40908099006e12bc004c2e71e3900060028d3f006e00ac0258d2d000232dc0048d37024634a40938d430956047c04c8d2b001a34c41398f0b1e3a18841758eed1a6a070c697813703520632004c0051a7e00dc0158001196e000c0258d2d001a34c40268217010a18ac0048d29024a350c25582e7025d00260068d31000a34fc01b8003042e) (ReplayFast.packedGroup 6 0x31ac2fa82ad148a11c45dc4a4587a212645c242ad8f460ab42fa8a4505960f0423889ed0592291c11e815b168a2f242958da6968b13142da91968beb17d43f04b3986d611922fac5f51545234e23c88d2954711e438745f598d60ab43ed82c90bea155c1658aa30f712aa60ad825c95471db43a7815b0446455c83a86cb07cb0f941cc4aa1898e23ce0e9820c87bf43f421242ad8f4631ac4798a4307be2ed415689ef88e22f32156cbb5055a11e447c42ad891e2ed45d58b45155208fc16882cb13de27a45ee84c703a60ab410683c10aae019c5de49e9891e0dac7be84650b321a02156c4c703a60ab21efc3df0fc122a626383b087bf0f7c454847908e223c459f82c91a6115861b5856091532cec5d684751aad0f7e63587a307be2cec4f488a9084e34b42e38d4293d3123c2d285a90b5634ac2f78bb11752155c167856f07a240745d948a98ba61b9c2fd829b1542171c695855722ae27a21efcc6b07be109c2168d2d0b8e17148d7829b15450f7e63587a311e611e445483df1d5634b2454c48f0b4a16b42d585ef05c222a45518a4f87a2079a1efc479091e174c37385fb175e2ce41ef8bc7202a085c2ab8119149e15fa5e3c29b16852ebe2e390209673123c4548d451a45292624785f29487290c59d8b9d176a355456d49e99a8227a2521cbaf149211dc5218b38975f11dc5d24a4988f211dc16488e891e72f445a088f314912eae2e3901e948b11c45e348f3975e11e447946bf8d7e2eaa4c1c2c9148a14cc14f89829be3369c5234de1852622a26d7d09d1b5704646ce4da7853e26126d2c29f0e6136862cf82451b37076c90c467388e22cfa087c3b7098219cc0878ac700360dd26cac3b7092e36526ccc4d52405365625e81191e8531ae3e9846b0fad0626235818898b7316c7f146bf88de23aa156c23f055a083432d85570d7e019c6354d5791d6355616482a11489354e7b8919e9a93421c0ab821f18b7316c3574d47829a47dc92248f3859223ca693c6271a4e48621b1c3631ff9290e1508a429a8b40542ab90e11ee5350e14d8aa09a830a841638a449a7f11ec2378ba080d30c5c18f8068810302047fb803d001d34f61b5805d0aa613547984d3b86d6047c2324d3980e648940114d37891e16742cb84610a9634aa69ad09d1a67047c83740ef8582452a034c3291f0a03bc0344a4985422922698c2a1148d34be2dd84451a5b123c5b64d2b891e17aa694c1652312136c0454d2789b60dba691c44d1a431714066811d2015347e2b790149a3b123c25d45e38bc63b1268dc31707e134662e98f631fdd32fe3f1829b0f1132de1a68e2e996b132c85a43df898a3b5437086a707620f7c6dd4cb382de14d2644c1b9191132be1a68de0995b15648ab4ca58b420fd21ffc3ff1b55326e262833309c63ebc7a94c8ba426369a644c1ad19f1321e680904f1a0d31f60d68ce898f7484c6d3826f1b4131e6663859d1ef906d60da8cfa98e30ffc6d44c6b8b722ef2630d2450aa91576092812321390e9e2ae83a70afd30c689590c4935b049c80a82e2926331e46188479126105560aa89ac98b7190c0f74c2988e211a46144c3b994211a46434bfb843e089c50b464d8b5619325e2c227044621525e0ce9907e92efe8ae91e687ff0ffc20083fd1cd50ffe73683ff1cf1022e2d1807387b20f5c011402d811600b40394305860a430a329c4d50b4509e6329827892ff26ec4a9822312fd2ede0db9064819702940654b738982046c25c4b6d8bde046425d4b478a4a133c8724b37909e2cce3e582a10efd2cc616985e096530ccc65e4b0d889e3102582c4b10771215e64a8c9a86f3215c1bc88d095f331846484af3890612045df417582ea3dd256dc47b08ee23aa56cc47b0fcd1d463b087650eba1d5474387509217444423c8477121502ce39080b30efd026e1e583d9018901ce04d80f900e52b46328864523c5176e25487e28b27176c2c943fb87f60ff46d34ac7871a417c1c54a618b0e486a496c46b1259293e1d19204943328644854a21898a402250cc46d1259276e1b58f6693af49842ce8f82934710bc1e284810b2924e619985b50d4a1ab4345867f0bfe448474548e189ba053a002c00511c122862348774815b110404240ab815a228405582cb191e228405582cb1db2227a44bca7f161902b645080ab05960b1c49c8896800b03c4056801f0b9a194408e81211f1a047c002834092fb478401184dd2025258623588da92730b2c45082a101562372450c8a1058e0b2c0558feb1271255e3b884790e0d24e649c82a112ab209c237872292731c1c237877491c3167c2ce80db015d22fe467846f1651229683e87b491430b1c16580ab1fd640d4440c46f0f81215e452837986f2239c16b88a6810f021c7ee46cf88d6209a055c6cf1c76047424680ab058e415c88485cd2016065c360470190121c8c05987808dbb10fc33246cf8d9e0b2c05586db906611d439146d788ea234a367c6d70d9e0b2c36cc4750e191b5e3e186cf858e0a843bb82a105960b1c363c4750e0d1b0608f8286855f0b44157441f9876247a1bcc2d305a222fa055c5bf06f202ac24c868120fd0de62df83d11c761234221841e81570b2c05582a99db2444a0f8c479215902ae2df8f9f0cee02ac29186c681570b0c2df82cb058e3e7c33b86c10d9e02ac29586c68157)) (q (ReplayFast.packedGroup 6 0x22ac23988b29af335e4556847b115935e623c8477115526264c484791af1263e4c7847b10d923ce11f88f29d7b16ac2d68acc98ef0a6c3e34bff88da11cc63b4ba7957a11e445b48fb91f611ec5d3492b8f360a6c3e5490997fe2424236892a97ff11ec2378bfe9d5b0c6c12288f8891712542454eab8e5e0a6c3954aaf88f611bc5574ea99d3201aa492c47b1561240e492846d12053a9623c847712113a4623c8471127521d623c88749a9701cc075846692b711c44ad4b8d9a962e32743c29b0f89303e2e88bd094170c3c60749dd887220024cbc2c105c513be27789dc8c4318844cb846b1415224e05180c483e307c486f8892882b167c20a4e819ec240948bf43d587aa355273fce9907e137c61e781669b8b371444d48a39eb243f44514de1906211c4403416782e2059c0114dc5a23611fc91f4989931211ec4304d7988ee217a4d8c4d109a623e24d7c5970b3e167420a81231af126664d78471133126764d88471133936d687487709b5f124425e4da78ba236961bf8d9588f640d24c6c46f08f62ff2435c86b08f626326bac0b907e934967278d751a4a36d490b8dc49b2735d46e280f71bd5364606d84149af3134c0ce80549aaf0a943814d558b9a48026a4c71d025220b24eec3e90b4526f64de89dc9a8f3b1c0514d458b8e0b8480c48f791ee20426a0c803085a204a69fc477120934d676391dc9a470a843bd4c75854229925e5c021003605e25e4c11d050d2ee61e4842495f32be463a456787a2159a5d4ce990b452e7674f846495f70f2c2d14adb80363f22555c4330e6d23e606088f8800709248468a4f000508c61c58231071929fe3188a7e951749441f949838872260a53fc3291ea129163b8842d0ee5290e40d842d101527b61b08f7486e70f2c1b940a1814203c24c2c4871975228e24688a291f302ec01148f7885a2002202c487078a0a2414682cf019e101247ac47908d624921b9c3730dd523be5c58fad17190f4e1e9919491db028406248e99d32346a339c6731489234e69f88e911dd225e5d48adb1739122e1e4848a90bb10fc7a8448b887e122a371c3550906121c5dc46bf83a642ba168cf99095506260c486be855b23b44754215855a2a2c156821515f50ab644b82d114fe2aaa148c14b03c103be07785bb11f20ab446982dd21fe061c12481250242000c148450f9eae143a156c2ad01de2f0c07788f911a61b8c3ed8d411a6a217465f487d853e1db242ec2c90a4e2f2452187a310ba27b423a887d11ee352447a485d930a11d442e4bc98b76286e170818691a735046918a1b11a6348c5d649ed93da2f246a48bca9a471b8c6a082c90e1e09fc6914d4191f214cc0774aa185a22a8269ac8f901de0b1c2998cbe9a4711d44c24cbf8f7236943b64bc3893a34d250dca8b14360a7c4b146e3855a2cf4077c7e301de452c6a28bc30f72351416386e297470bd413246e3855a35ec47c87db0f461f543a785ab197e171c6a087df03a6348c2ab917b0d7a11bc37187d70ba6109c5d14d239a56348a6a2c2c90e1d350e0e9917a88b311647b54d418ad6291c6ca8d279a8e349a2f6c5730bd934c635286b122f5348606080bb079246525a2cd211f0d23e61568b4511f21c3c5e18ba31a4711bc3eb4d2182da0594635ce9907e52e8e1e59233091e43b2474c46d11d12d161568b45088a2e8a5eecbc30e1d2d165a28ba397462f0e23a87d8968b2d142138ba317a2452c3dc82ad0fc209042e38d7b18d611bc23d8bc3174a123c1e592051a563df47ba85a30746155c5ee83610986435a635c5c70faa16ac16385d30e9e1b9c23782230bf61f5c2c085571a552f4665f87b8974723e43874b0b83a63daa461c8c308de2c2a478c8f108f611d45d148f191e211cc4744bc7893234825dec3bb09792d1647c813309662d1408c821697671f8c3dc82a50e612ec608c85f0968b0ab447c8535088a04ca47cc2c511f12cfe1b58fe091f31ee43f082ad11f21f6c59f87a3176608f416585bb053e3b6439887d90faa1d3c29584730446056c62d87dd0fa22d143ef83bf078a3de45d887d6976b056c3a74bb385921db25d8cf8506d6039c7a48c60975b1db4149878896db15cc5f24b3f91f20ab459ec4451d6d2cee2dd8b6c94872cfc2348b3c91f30b248a548ed91f210b447648d392ea0a5451744019b22364c2008d78911f1aec3594389838a162a156c7d307120ab416288d287130e243398389055a290c23c8189111e123c87f8de0862b0c543e84a4f823a0a2a521c2c10559260e235847717410e2616282ad9486260c4758389055a31ac59d8a4f17592cee4758a471759290e4c182ad18d60e245218673149f16ec24785ef023e36bc4f7c48f13de48ca521c983055a31ac523867293070ab41c48a4313062cea521cc6b055a0e245218471167e0b242998df0948716ec2478a470bde047c0f38daf13df46d4232438993de31ac1568a43071223ac5278bad88ea2eb21c4cbb505920e224f7cc6b055a290c4f78673149f123c80b8d2317d527be6358a43055a0b2452789ef08e234c459f41d58ad60dac0a681d4949f123c527844d17d52ebe2e38d2c975715ac7a185eb0b32047c2314ba988f211dc4744a478ad6123c6958f430b32047c9194a45975a11d447545f587463a5a156c7d30bea0ab4339c47908e223c2156c5f50ce6) (ReplayFast.packedGroup 6 0x26c46ba878f0f321e5c23d84c90666132c3c5892b09f2155c2b18ef708de1e7c1db8791240a123c5d84afd858e469a135c5d117a235d42e986df0d261b9c35b829b18ee1f243df84cb0666083c27e85570ac609ac13987cf0d3610241e2847f0f8234cc2f84aed85821e824d8c5d11b7122de7c189b1119922be45d88af099222da50acca904462852575caed15d22bac2648aca95df1c6c87b87c486030d0c18083f095cb14c45a3464b8b56192a201c5b1080518262d786088d03166c3404adf876e0e4256bc029176d2b560778bd295930f348c9433987d60ce2317c01f0c5d03462b180d09573109c577420987a2082255bcd41108913262da8cb4861b0c3426484e2956b04e48d34a0d87563a5a4eec03b2265271e3de84390f7125b63d2842d0f4d1fce3f9847b0e3d081e01d8035040e072a49ec37124e504e616381388d031684340493b80860cb23f3c31306221f9a458c5c3116104e629281389233168c17d83ed24110f3e2d083cf079a462413248ef88661efa459c8e3138e0de423d88b291c7239c23d8b58827314a4456813891bf30dc5604139827224aa46ccae508e22b02412c82508d220c245ac44d17d922c68358ba8827304e4456c2410f53172c22cc19723e50ace2e8842707e612b2115cc3508ea246209cc22b05660b042e88bd108b2069457181390d0730f43cc44d791a211bc59544598866206c3d3878f0eaa204440a823f05ae074c2ad84c704190cf664f847118a108966218471192104e67cd86e10d76169c858855b1f86199c4e3917b044a3a8411181d3027108ae11585d117a20acc19e82c108b21a0c7cd86e10d4e135c3ca8799201e1e3226bc6831f361b8432c87a909ae4614235919d1c76038478a829b160d1ea67cd86df1d36169c14d88ee8d072e343cf85ad0ba61b8426b829b172d135e32c86a7201e2bf222cc4391842277455a878d0f4a202c0e985ad05ae156c857433d8b9210fc1e48fe50c620fc405d841b12da4652115c2c9056608ac16085d1086a21d42d685d30dbe3a6c44f911308a2231c322841d08fe3bf416b8ed284570b0416482b30ba22f44115833c874f2dd4234846f12750cf61e48f0d074e116437086a7067a22ac4b986451e2111662e98f9b0b5a3bdc54f43a78cce2e3485883a6867b130c26b84d909c623e485c422b87921724213843b15de3e2454587930eb220bc4158835061602ec20d855b1ffe08ac877906b067a25b422a81d315f6384c3d442b3856609041bec5c3032e0df2159c2c105650f0e1e1847908d622c21e1cab708de22b20c1c5a12326060a1d3c93d19190ace78785c301de174415983a70d06113469683c30f2211ac3c643c38b5a174c370845908d61ea4411925507862832341cf0f0b860acc45c868305921e442378708910b22d42378ad68d07170c78782b3117203bc1d382c9110a16b42e986e105361a0c26387c108de236446083c5076122e61e58681891e1a0491948858536238c2378b788d07237c2378b76874f10cc3c7829b0f7d0ace07785d11e16113c78e82b3157e16b42e986e70bf602fc23883af16ca3a5c44242b38566114c76680f3074e17e434184710f191a0e5649255157117e655d847115bd0e9e2d685d30dc21b9c35386bb0bf60e9c5b084c7201a403c804830d1e0222147b583650d0617e41d78e970f790ace4fd86210b5a174c37086a70cb21aec5b082b3117230aa159d00f05662b5278ec2c91e1a0f2c7ce8fab24e62a2c05d906d05f2478a787cf0f05923bb2788c18311553c3e1648f0e8307091447c818323c53c3e6bd86851e1b3bdc46e4f0b887602fa61ec29b0f912bf614d8afc91530b4c85843c38cb241641e188a916ed11662d685d30dc21aec32c88850f4a30f48c282b3847e41640e982b308b22d72780c885100a074c56ac29b15fd27ee4fd847115a93bfe14d87bc985730ac61a4efd901611e43924efb96b611e446c4877939a11e443b4ef9823217ba477c66711dd30267888c089def0a6c38484750f253af61e688f89d4b20ac23a871a927b11d449e4d3f900211e438d4a6f94de11c452b4c37989a3154502806d163930ce0738e3a950f037c91883cf07e5240e481847b150d2fbe23b871095fb2bf45b54bed8b8634b25f3c46f17cd24ce5f6847108f224ca5f6cc3308ea245a526ca4d17da34fa483cbef123211dc4834bef88f211ec5f74af99d4a2be249bcab308f622d248dc937123611d461b493788e211e449b4c598ae6019a5f8c71b08f61fba5bec83f0f2a0b543e24af997e211ec48d49e798b22be2374c49f0dd103b6076846693ab27544f34b61853627c65be847116c1224644889f0987b2aec61e89ff20b22d826bac5a91d79120e2ce8d751eed04be0978483217d2d4e183829b1af127c64f88914949b2fb448b48ab91562fa2525ca4b14a611dc5264ae38f3e0a6c3e74ab196a61e1a556caad156211dc55c4abf95c611c455f4ef5832a4102556c47308e22ab2492cb8708e22daa455c29b115611d44924bf597ea247c23b890c97eb11e423d8bf4860f443c23c83069ddb3bb414d8ef38f1a11e43844eed8ba236e4773c4790f793b964538479151d3b36351829b10eb21d455c84751159217e23a847310bd224623c889095fb2bf44ef4b538f921d3403687a095fb2bfc0368b6491672bf40368b529157))) (q (q (ReplayFast.packedGroup 6 0x72a5bcc1dd0dde20fa555c35b06a235c21d4c3a910620eac3f64aa784e633445538aaa956b2064413848710a52aae66a8cd28bb711d43874137826e176a0d6c6e3035a2ad46818e59069234024c5caab0e89230e4c588c287530ea41d787f4826f12a409b4b7799ee0d2c67a415f8f1e1e7c2438790816b003c8fc80b4804b00940af4b758aee15425b5c70316c311e439a41b59e9215420d7c1b5208633c40d78e04836b38940da8df4969b010c4494b4980860caa42ac85508f2253a5a3c4f115f906e60dc81ad0362341a0dcccfb03723892575caeb19f52c8e591827304de36a2591cda31c552c3e70f834d1c412ace1a283088dc72acc3714b07902a208c243884c95fb463c1954af3928e11e46274aed803e006c0624aeb9c620d3471a4ae9837206dc0d88dee8dc72ba467c43558dc60d545798bce95d333d41a48cf6956b06c4559cab306ae0d447164ab3996e38ca558c34501312abe68083491a05262e5ec898a95472a8c3e94aa786ae0d346d9464b9032214c3258a938ab612fa09bc833085e206206bc13701ad27ce09188f3824a17ba447c88f103622bc3d3c78f05ae1e9a447c3c10ce2223c2dc89f2915f204c3aa878f0f4e132c2ac88f2911f403c35284790d1622ba338c6710eb620dc44787ac93e7131c189863308f208fc385488f911e084a4c5cbd717c5260e0e98a06925b11e449640d798ca328c24380d6826f317409b80d6921b0ccc34e4905988a488c62848ff902a1f7c217882e856f010c15b801f0189230e5ea8bde885b10b421c842708ee260c4518b9e917f3ddc8f0901291070c8c05e8f9489070c74241414791a6051c49089051106262c880846f1219220e5fb846f11fd135e44184d71186440445f498d86ea423a493cbff17fa11a4603492188da11ec49789212202249a482c98d1209262e6018ba122022ff247ec76f08da1dd246dcbe711f9232e48f846f185d23261db8b72910723242378b22895712ac42e487f90fe11ec236888290ff21fc23789f2918b231423d846d11952316587846f1189051e2d5814708de11b447f48d591b62d3423788d490c321942358860922b171c69548d791ae11bc5ae48e791ce11e45b548f58d4e1aec6a9900c90cf23d4613846f122919c641d84c9106d11f64c5847b10cd0d9623e867106c928ae433846f135128a62d485ab16e127467b0907f06ce039c01149cd85ca16024e3c5fb1d2d270e4e6847113a124d66528264845708ac2388479126926fe16b90a892c311e44b048db88f611b446d490f921e2d242398b5e921f11c423b8b4e91d73e040858ade91c7091c12284f306320c8401148c182e62f02156c5d1121e10cc1564899921e245c19988ea8f1326fc23889c28d0728a42388a2a8c47170c34085a284d711e4460420f891e405209cc4c70c650236341808d041e04e43c684390f1104e6107808d084e04e447180850f1609ac23d87088273083c3c385d10f2a238c1358709234e188c09c87971dee21746bd830b0f3e226423783611eb21e42471c20f23aa0232107c29b041e271c046420f853609ac471870d234e083c0b788b708f61eea546ca8d08661fa4236880c951b1f4423687d691c70a6c47147eb951a11ec23787ea951b1c5c236871091c72bf43e288e3151a21746bd830b0f9e403435282971e121dac1608ab091c7238c0464a9188ea11e43ff4a8d811a23bc3dc493788de2072471c7c308761ee23ccc319238102360468799238a1e1a3ccc08d0f3122ee26689729167201c453c4790e41221642d847912ed21de18d91e28f331744311820e85a302f405c8f76841f0a74397408d811a1e64046820f04d6238c559893705a2469c09c816f110a22cc3738a910bf621da442c8a7116e3b92168c08d126e2acc471826b041e469c09c888511661b8437386a70bf60b4443bcba710ee32b481488ba910b083c046826b110a238a49bc52f126d229e453847b151924de04688e304d6083c8d3813911661b8435382d11af20f0c1db867a910b229c2378ee50dba2a4a168c85d0616403449b82d111092a4621f885d010a12ac54848e3811a09ac77b8a9508ea229a459ced50f2d02360468c3c8b5b351c062408d811a09ac776408d8536083c557808d234e05bc57e88b70b5a174c3708659027209ac3e58aa711c642c416088b2956702ac1074aaf8a5e0232059c0b3100d2a9e6bd8bc711b92a965048cad1895273e4ef8b6716c6084c57f49cb875e020a046c26b011a0f74776408d9dfe469c14d85ad041e3a1c16489b11256023442e492b88ea1f0a1d8c3611ec1083e1078799187a083e1d88aaf234e04e46ba85d30dce1adc2fd820f15fa14bc4e789cb125613243cb420fa34e04e46ba85d30dbe1a4c37386b70dc21a9c557820f0ba211345528c0f0f1a403c5658ae9078211dc7688ab308fe2fac2fc4aa59aea303c57592550f19272e55289cb195a2a9a4e7cacf159a32b44e74aaf85360ec254fc47917dd2a6e81f82be876344dc10785d30dc244dc8d3813907622a3c23c82c913610ec663b84cb0f7a1efc1e083b115d92a66092811709792a46557923a85730ae4383420f841e09ae16491a6841f2ad46ba85d30dce1adc2e88bd1136209ac5838a9915362a4426584c908f611d4107892b151a11bc54a856315260edc54f8b2b879648cc08a9204960f) (ReplayFast.packedGroup 6 0x5b40b2826305820b2426a9113178218ec8fc81fb0aa9009e078802704ca167c471802704ca03c40c182c7048e091416480f70bee0aa401c8bfd113d0aa61de839081ef009c13280f1030603dc15482c105921684339842f061624c444f822b067a49c41b08ffc885f15c41718961067a0ef448242a9811a0b24295805a81ef0b2416380f1004e09940c182c10b3616842cf89d518c101f65c68550804f03dc01382c705922f82013c7a701ee0b0417182c70592069406080bb088e15c402f804f17ba0aa48d083ef004e49cc04b8857188623fc64a842f115e205a013c133014212845fb8e4f00fa009a154c2e3077a0aa2223c44700be30de11981ca8f4f03dc16382c90f4e2f8630e8b2984ee2f624eac36b113d111e749844692e7133c478c27717dd1e9e07b80f1116e3b6429a44479e922dd207bc0f105820b2429580f70f4e0f7c214844712c20b8c28e8c268f4f0b0417182c70592113c09b804f184e49cc1b5812881ef0b04295826105c60b241fc896101ee0f7e046805a81ef172426a85a307a202842288133086a224c01d8c3681e30b1c16482c111e203dc13285a1048e03c48894379823a0b6c09083de81e30fd47fb909324e203c2193c379042a1e9c59489d481ef0b2407b911285530d145cb40f785922f744b982c9058e0aa4099832711e214c41dc82c105c603dc61e8fa509420fc412886f103c22f843d54bf78942393c55240f792e60aa447883b905820b8c5fb8021127a03da5fbc3eb12e60aa413083270a5623c429883b905820b8c2ea85a3220a49cc07bc4a101ed25ce16082c912e523c616383270a560b044788b8f84ca2de62cf824517dd23c6164911305820b2416383270a6214ac154897305c623c406083b916f20084378834300be2e5a5bcc0bb01823d245f742a985920aa41934ae38a4a2fba4b9c37917d2296423a8d50864f0b0416482c707720c9c13285a117a2013c88982e307ea3fdc09983a91b1a374c6b480fd81fa03ec39140fd81fa26c220ec11d024a3f32193c2c9064e30e21fcc2611a410c9e130832707f21494267800f0b9e24621fcc2c922260b042278c3d18690c9e4b983f90a6a133c0078043064e0be427f43f992e62c7c16082c7018214d4267800f06360fbc57183f8875b0eb4746884e87f32f3420e847f0f9a213c4298763108a088c1fc4ae38a6a0d0400784cf00be0ee41718bcd083a11fc5718bd1075239a41a98d1092e70984164897322252c7e160804e954f11dc4044a3b9bbe37941a68ce293a7123469c46bf9c7e38240f58d668c9b2c8c6ad89d287af212c3da883d10a61afc3b1436d8c9a2de2074c0e907ae0db4233412f81ae04bc91189e690af39bc73b83511a2d13e626284f91f5e139219eca1508e2215c64a8bf70679260e6278983163d285655390cb219d28166268c4718aa2c7450284c71475150e7338e5f1c7e39847248e270a8613dc50a8b8e992305bc0074c5189b62f8e0ec8be2985b136c8f24b25838e2e5a562d14503b91e9e3d38b24954f315485b8c508c930a6c1e1412f825e1922371caa70dc50c261b68308954b345473683511ce9241668b8e6706ae39da46fc9051fc61a943538f090d621b2c46f89cf205e2a92482c905189925861bc8479158924b64968c2d08de247246bc96111ad2b1656291c305a60b545404c8d8ae2230c3a78e111c8a07ac6b74c85801e47e46304c77a12649c2639c84b0f6a213c3b18fb510a52f8602782e3026612847278be11bae390c0e9861a98db1f3c3b290591099319657186da98bb11c43894ae38dde2b8a013cdc31bae34540138d6c98af1a943538e9b0d9617843e787651d2e2142622ce711c82150c73d4671902219c441d4c439ce6344c1a88e6a988302348d14c3fa34619340ee8902987b31049394c39811a3012600ced9180906ae2378c008253013c046884b0ec61c8c427885310661f342ad8129035503de72780f697a72f4c6894bff8a661142121c24323c607645ff4c379fbe36e2603c83d1d0e1e5228ad1f923c903de1d48e74804f009c07b8c070a2930d61718137089e013c61340f1809e0b8c09980f11a9a1c642398710985f344c1a68e6a9857076c6b1855103463d740e54c278942393c73c4bd98466456a24dc49b04662f642124c218a1a15425eccbd90681002e0ed82330aa2002c0e54c0f9d46072a603c4690e2d300e1b6927297ff167c5f191e297fb19140114bf78abe324a5f7c1db16e92fb61b6927097d7315c23c894a95f3224457c8a4d24462fd25f3cf3708f211ac38b46118b5e18425f1c3690aa928ee0e985630419192e325884e890324c4750822a825f04bc642848118d919260978c9883eb28ec0fa8649090231ca5f0c75908d21d5a5efc80b24562012505ca0b187d29fe21f885d05f629fa5ecc51303952f5e5eb81b7036237ca5ebccef035233e2555caab1ae52f5641d8313100d26ae4d5846f10e12f4e73983571cc92f3e28289c895fb011457e4b97979e2e5c1a683571cd12f3e7318d0d06a2397a5d8c4d5179d000665e8cb9069a353c0008bb101ee35f25e7cc3907a6008a5e6d03309fd2ede1ab83511ca52ec66c1834d1b0925ce26a8972974f10e439a4ba5899a26ba5d0c1df029d0eb65f08ba5075a2f32460c16909e223025cfc7e10fa20eb43ec4b979a1e0d246884b8d8a1a)) (q (ReplayFast.packedGroup 6 0x150c3338a0b152e0c3c12141638bee24d44b0857109460b8c0e8850302c6090c44788388a07099449a896104720b8c28183bb06ee090c1898d891ace01d46e842438ae2090a0e8c96105c60e4425e847f1f6e04846a687210e3635340e886bf0ea1140e4538a0489eb0f4c13282c70012126e1228bd887a718741e9448d9cbe34341a98e6487a70b1c004802700160b2404a8b2884871d4c3d2880b1f6a201209fc00905820b1c09f8b8e83a30c4c48b891f1132146a09fc00905820b1c30e8577027e13745ec41638ec22f5435f413f8aa23a8c19e4095888a3e9a005c009004e0b0417182c70592002c04a808d0ae2164c54e8535027e09942d0859b048a091c1488e4502c2058c2fb80390392478c8fc8d59063249c443f41638ae2164c12184f482c30c8c43b413f8ae214d42c98e11058e0b241608255034a04fc30e85710a6a13842c98d1700520f4c7538e6f06a62bcc73d84b71bb22b5c300862d03be05840b181d11c890f4e753885684873ea404b8856827f010c13080bb07de0fb430e8f771cf6168c68b835b0b4a213c25f8852812b0b1c160813f099e0254132824515c5025609f809500120b1c16482c112e504fe004853481ef31445a440958012009c04a8535063a0c8c18d91e304ca0fb42d185cf0dba2f32005c00905820b8c005808d0ae2164c54e8e670a6a13cc2cf84d104ca03dc1a08e6e81ef0d3430e8d16801b3ddc279400b8012324429a40098a562f44004808d0a560b24005816f02da03dc24d800d0c920caa006c2c9058e14ac004800b01ee126c0b6805705820b8c01380090a56023454e800b01ee0b1c09f825f02da0594121807307a63d2c00643d38b92123471d811d084a146463942439d7e0dd400f83d3001903de16080270a56002400582631fca023454e80f70a560024005826302ca05bc0b683cf048649c416480270a560024163800b04c605940b7816d04862f047f28503158e18ea281c263079e0fcc213816d02ca2f04185816f02a20b248c48ac9187d090e5e0830b011a0d8441e884f10963ffc429400b804e14ac1608009011a2a7417182c90a4a090c00585750a060c941648b490c931914496457585f20cac01c8047812e011c7a5844d095a310a023c0970cf6063a005c52b0486002404682c90016011c281c2650b4213d6938892c808f002c2958243058200240468a9d05c6098429582c705820b24023803b071e242a023c27703c20314052850318e5002e16082c70a56002400582650b42166c148808d153a0b8c2ba8c7280171874013852b04860b04004808d153a0b8c164800b04ca13d48bc804723c6126c1b3892c89eb2e5c75f867b1e95002e12180270a560b04004808d153a0b8c16382c9001613d224dc08d1215002e1d1808d153a2bb41ba800b0b9219941e88677093513d65cb90fd07f33b8c1c842438012009c295824309ea02341fc82650b4249c40c191a287f30b040468a9d058e0b241fc80c124e6310403d80f7071913d604b84f504ca060c84944f587de2dca121c009004e14ac121885d0582023454e927301ee02341c591a28487009c42e852b058200240468a9d05c63d2c121842f088f0f3c1fa442f8182017a121c85d172e03de1d1800b8c96212a004c2c10a56149407b800904be05940b68bb1058e0b24005842f06d624b409dc64911ad01f61ac834b1a1d003622684ad088e3abc617400b92c20c945e882e3032a111a004c52501ee0b04013852b09aa0b1c164807d04ca16842cd8245048e31843d3824306d6194426a8009115e002c01c8c368017258426a854109ea0b8c0d2800b1c4e17dc0ed813a8013135400585f703822f444b082e311b60024119800d0c99236e26a80f0801b12540068425022e35344d8893f06262472326c44d095a037c3268d8113611e9e16082c700fa099429280f70a560b240d2832517a213542a082e3032a25843d388af9d4630823d3c24509ea389c0ed807f027501f616082c709aa187419e8ea3046601f209dc6bf027638fa333c3110626236a223c44d095a39920cac7e7112103de16082c701ee0f3c0ca825f1f9613542818550885f13548f6419581ee0f3c1fa80271fca0b0426a82c704ca166c122824718c247e47a580391b3208cc5c640f784c6030416082c704c203dc0ca833d846604a630e81ca81ef135474c850301e3076c2a8402785820b8c16382c9004e0544131816502de05b412f80f101ee04a42958571085e25844988447113e0cf4322832b1ccd111e4b088750ce624cc2db831311bd10be5648e9909be44741f94129858e03dc16082c902510aa60468c8e81ef03c4013825f02da05bc16382c9058203dc0978f3903bb0cac2cb8be2825f01ec801889e81ef0b04013816501e203dc0b6816f04c60b8c1648ac92312013c29a8ed903ba12840b7813302a207141d388dd025e373a0eec36b1a9503de12f816d02ca0b0416382c90a562ec426a91e506d6227c2508f4b058205bc5e8825f02da0594131815105c60b245e08e9906160e141f985a3084e169407b82a903ea0e9c0ee89e68553071c55240f78cce077454e40f18592444c013816f01e2098c0b2816d04be03dc5e083291d320bec1f985d50a6903de04682c90a563012078c02702de0b240b6816504c603c407b8bc1222503de194863b23f2136c27f40f182de) (ReplayFast.packedGroup 6 0xbdc16488aa80d70f2c5f680070b86135457d824511f201aa147cd370796188c29a4251822a0eec90242439e96366210ac56b1a4d07b62388b2c83bb2cbc2388b1c83b32c042388afe832b1d6423a8704831f0734070839682873d2457d40fd99b6376c1ab8cae81f3312423c894481eb11fc2ab8c7881c711ac497409787de042a04ac18f158d016642987230f6a1f344138ab501c60ac2023caab198900b61db839121922b1a013cfa90682002e0108c2c800f001c2998027000e14bc04a802d058e0b2402c83b7001617dc01c8ce68017001c005852f012a01641db82c1058e009c5e8804f005a0b8c04b8607071a0be4195801902da09942cf8c2b008d025e7c08d9d092a113202cc2c1058e009c003800b0a5e013c04a802d05c60b240998bff086a0f7c6c78dd51b7203ec07a8d6b1b8200fc568806c804f001c299802d000e002c2978095063e2b24185802705820b8c5e880591fca0edc8d085cf15320f3c8f185a307e609940a184df084e05441c4854b20c60e34147804f1b3a11fc1b6879d108a20641998c8a80b30b040138007001614bc016830b0592025418f8ac9079e478c1f98265084e05440278c0718ca11fc04b84611efa0d840468058812f2b146474095805a002c013800705820b8c16382c90a6614bc378863b064a013c1e780951fca173c5d183f31fee167c04b84b3022a41bc62080cda066318204bc59f1b72353409082db097a025c0ed8df8812b001c299800b005a14bc19283cf07e6113c21382c1058e009c027863b0de20b2461c8c6508fe0254132816d1e92145204ac59b0b3e318428a8fa9083a2ee2016c0070a5e14cc01640318fa60c543ed402d85820b1c0138031009e0b24003800b012a0b8c12a80f90bee071c0e48adf01fa36240668d671c12392408a81ed005a36fa07ccbd1009e0b8c07c83b7211e3ea45cb40f9809e0b8c07e8d8900fe03346b38db901f204546df40fd832a2f42066cd671b1203f46e8409597a20b8c0998bff009e10d47328dd515de36e418984750ffd00c6223800b800e14cc164800b000e14bc0858007004e002c297803104c20fbc04a88c90de1025605d80430916173c17d80228063002c164810b0016010c02f800b07de0b045e8802705c6013c01891a1026e30d46218c3d070a49ca018c2c905820b1c013800b04c6001c01886f1012a16142c48385039649cc74981490aa20aa204acbd1009e0fb41f780951d4e0b8c2108c43084616940908db9019a3e14046884b07ae21142b18852819b0334419815f88d2209a066c43b126d0256171804f0266047409280cd04a220742378db8806302ec02188f923f20c5c6168c388017001c299861d0582001c164800b04ee2bb401382e312c2098c5e88341172e16248ad400b8062217401380950b9e0b04164800704c614bc5e880c105c60b1c0af808d153a017c00588eb1f56468a005c85d068a0fac5cb8291076e01ec005415f8182017c013803110ba02542e782c117a2030405d826105c6013c09f83f100fa0f341a0413f87d63d242d140318582001c2998031011a0b1c1648a9d0182009c03d8c39071e0d8402cc84b108a27f442940318c3a001c29982c100b22a74045826317a2030405d8261004e0b8c1638f490061022e2138f51026d016630e82c1000e14cc1318bd11572030405d8261004e0b8c1638f49163e00c601881b50a9e3a8c7d481cb0b122e5a018c585172e2f4c4e48344804f14a4003400b8ec620f43fb83110d7d00260608e7e800f0b0417182c9004e002400382150062002c2988059027e022c2eb859907e62a8a09fcfeb234215c44618e6f058e0b241608263008603dc73d813f169201ec0ec8c8c827f02ec06f92411b5903de22282b680b314c416382c100b203dc2eb85990b360fcc09f40f780b214c416382c1088a03dc09fc26502da01b207bc2c705822de202cc26301ed00c600382c90062098c0b2816d17822a8a018c007058e002c2e882c1042a002401384a305c60b240d2813f0ae2230c7088e670062022c73d874f00b2345c2fb81c91ade07b4728405980b2181434c83e30879022e2228aa280172f44003c2c9000e05bc0b6800b01160c94195864517cd022e16082c90012001c0b7800b004e14d47f5896105c6022c0e3834500f9022e004800702de009c29a8feb068a0b04004800702de057c29a80270592002c4b0825f02da05941718b2509622f9c2ea807301164414230407d891a01f4617415f8582001c163800902de05b412f800b00da0b244b0816d00f605bc0a88be720062be2036cf3903ba0c92005c00702de098c00480270a6a11148d24007800e185416380090016126c132400b804e002c00480070a620b2407b806d02172bb45a4406d858e15c41608feb23420c2c17182c9088a18742eb8a870b4a013c0e881630d4a3c2434582430216077c11982ab0746025c25a8c5702be2c1c62284d707f631b4036875485571a9474d84450c3e310c23f8c570bc20d6c3b282ab1985090e26084bb074611fc62b41d18ce220e20b1d00d1b76210207bc531058e0b040b180f70649058e16382c1088a18742eb859716ea08cc6074007804e002c7f5853100120b0417182c7059204fc2b883d304ca24d42d0859b12c2175c14884f50bee07040e4816300be12dc08d811500360e442318345000e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11fc77541298252189401380e302a2174425689071d422242094c2c90a06351488940e38252140c7c382410592009c2e881350b9a0d1c0c981c915da137c8f580e3084e10d424d812708323e2a071cb1711ae038c16980e3120e42f40bf41c9a02244141044135804e04a428182c90ba2444c0e484ad026a0d849388491173907260e48c1b112e10e423782ac8393189448381470a02174a09ac907149a25345fa412f80e615d2094c2c902521a145f341298a0609047c382c9004e171c2e882770b5a2bb4226801709be168c1ed8d2d222500a626f90c6804f0b040148503004e01560dd8128804f009c014816d02ca04bc30080bb005206ec281851f005205440b2816d025e3a6401382b3088e0c2c0ed80550c4a174c37086df0d4e3a6c274883f10221eb440f89850f89015602e857500a904be01380290a06174409d816d048201b422688c9059204ba095c34f0d8202ba013c2c1005205940b6812b0a0600a40e481290582009a094c16d02ca09042e68bbf051a136c06d9188804f147c01481c902a2140c2e882c9004e12b4094813b0ba20594164844d02da04d40e383090ba20594256816d00e63f2c14185508613161430f4283859209042cb8055051a0b3c08e846308fe1bbc5fa412b84c62f04194863b025507260dd8028836b0ca431d91f9185906260398308826b283c196812ba43a30b2094cbf51f361b8435388671f6605fa014c13b0a0609047c382c9031200a42e6809d018202ec20f897c813b173412082c905823e1c13b834703b602742c282770b9a0fe42a58bbf169a00ec1c8409d8aa2162c1db802717fe03747c740298312140c12082c905823e1c28f813b036a030405d80270ce218047a480a1026a064c0a791f3005240ec2c38585039617dc1c6402984ce06940948ee30b1207241c883ef16e604cc25084a905020a0c1c19235173602740148e4f184e364c09543839bc636f46e58ce11bce37546f5839d01223bba140c4a11a4906d60c4850304820b241608f87027609dc0ed8281068e165c0da42818502165c1c1854b0b0a0fe61c6838b00763ce21c1c51d0c0e162a140c27703b606d62a8858502160fe20c4c5031f0e09040da8189018202ec7a490128313140c0da85cd04820b241608f870a3e04ec13b8aed03b60d1c14085e10c4616142ce818115da24ec13b81db07063e2c75c90950b9e109c04c81888b9f2bb449d85cf0b52169c609847718950e0e09383831f19188e1b785528bc347ac92b91e4868f09048f9428187a215d47c5811d1c76444a0dac50305823e1c09d8241068e030405d8f49050219c40da862300421782311c61d03b6188a0dacea30b0a06d2338cf870ccb0f2c5f688f903261932140c5031f0e0d1c05d80c11e92090409d82810042064c8f985990c9a1994328466785a62352332c58700be072a328c36f0a9d19362ba82870c97049408e906e8503140c7c383470176030428f8f490276189412082c905823a6401191e503b6168c60182f905fe06d41f884270502017c31146498c4a17442e986df1d362c9c60688d505a62a12140c181050207042e7c8d324da2e5c2c385d30dce1adc48188d510fe23141728b1905a6211c72c83510c790d1e28182c905823e1c09d827715da076c49d85cf006a0d1c2c285510aa60dbc316c59d0aea3864313c11d024a118a311d1f30396165c2c38550868f17441a3844d0c3f026444b45cf8a063e1c16082c904ee076c576813b0b9e187c1b785850aa5187e2e8844d16e6444a2c5c1bf0b15173e2818f870592031405282c1249611fc04f827703b6147c2e885751c3215442ab84ad0b9d181e1db889e8c033d245f180228bc30dbc7c845cf9d3a2fd22bac11f024e118a28fc13b0a06171c50d4503858204ec046851f0a06001a0a6c14d0c4d147e09d8007011a15ac1608da104ca0b2428f80c1017606d47a48ea30a9e14542a181291dc616241c883ef16e63c322a1c1db00420dba28fc08d0ad61ba413b808d0ba2145428c844d021623ac44f4519842a165c6cd4515893a2eaa281c56b1f9648642cb8187830e049c2f544f59f96486226bc5c70979002605d80c100460bec00444bd837647ca09dc13b04821ea47cb44b58c8a137c808449b897603745364495814a3552246cb1711ae038c1698af8891705940398bed231111867a480232046479221ec5a307ea0bf426f4005800a477206bc6250ba61b7c74d80d6874f107c01140d7874e22f45938cbb1152035a211c3cf1782168c7638ba288434414938441f862e408c02b42db8b8e2bec939854d0326441215bcf490b4647cc0c98e9882ff2944235817e8537090428e836b04ca05948f2859d0b2e3e147be811d05363862135c8b30dbe3a6c37385fb05b611e415b826a883b3b6c04143e3898a13ea1ebc44d175d0f4e2d48ea0856f22a44b482d3197629344a180f51db909ae15b826b11a2233c2af915686db246c49988c70d4625a4748841e86b7135428f40e3919611e40714315939e2d9216dca1522ae0b6c4ec426b84d62bfa16dca0112d2282215bc87908f22762158c57f05530e8c47a429ba48a34f209dc2c9000e023415485d1027626c4147846f0f820a6c3c8413b855204ec003808d13d22d4a157cd1d1a5a166408a923285530b241548ecc85570abc0c78e9485530b24786808d0796) (ReplayFast.packedGroup 6 0x15341dc81c101de11241f780fd0752050c1224121801201b488c40f18b8e23cc145407f80be0904090405f80da227c03f806d0266030407885310a663adc1a283b901de0fbc02f80fd075209141638142848b1f0c0e3c4690f81050e17582331cb103c60048c0480ff01b40a182c700da04cc04585310a6616ec1a2855d01de0ee406b807f048a05940dd81c701e218ec12f82f4848b14cc1638265048a24d430a8bd8811700248d1406d80da2f9a014caed005101b60048b3d2345009e013806d058e36840458681048e3fb429a4247801214c4602408b804e022c0a1cfed05f1022e036859b058e3684013800914463adc24b8142804f01b41238241048a16840458bed058e097c13089350046368401340f180021b8c384408b80da0984036859f0b361684163825f18c240cc49a406d80da022c07885331d6e16ec2248215891e050e1848bbc81e3022c03680f10a2a14d2078c16f1922482c132408b80da002404580f1017603040a185bb0a2a0a3c60240f1811601b41e58bed04ca3e540b68328811701b4004853102de14bc1a28c9104ca0fbc1578133109e04dc1dc87e31d1a3a146f388190f9a0ccc6a4406da0f201b406080bb01163adc2dd813e811701b405d80c11e920b1c045856b2432150c2a7408b8a6a01b40048531099e14bc0788c9107de246404585f31809048626b826480db0b1c132911f02da05bc0e3821505f214cc75b85bb068a01b422480ef02420c24000871708d61c4a17cc00914450856132816f058e085417c82fb8b76157406b80af84ca05b40b282c7079e02bc23042f98012446210ac2f9042a2cf429a42f985f20bea1a7c4e71f8e1314655432d822a27ba184c4b31df10ace24782b285f716642cb83f52066155217cc59907ea1bc40ed42db97f211b462f42b3a1263dd2108ccab18de24e46dd41f783a607da09dc44d1491048608a8121177903c618d8c9081af047c09085ee80130b1c00440cd893a2e1201cc3a9173d00260048525001205bc01c8f870592033406b80f109e61344316813481e30024297800909d61744078800902de00e47c380d7116e010c12082c9018a029416088ed0b4647ac2d284ad0ba61b7c74d8be708c612441b641359dc644ca06bc00902de00e406680d7229a13cc2cb859d1f0e0904164813520f23fa42ba8a4e826b134447c40d7801205bc01c8f870592482c004816f00723e1c06682c101e20904164831b07de24f4275852f202604a425480d717d104a61dd8b7281e3033400480390b8e14bc17085ec819b00240b780391f0e0b241608c91099e14bc05a88b7169a171c47840b5848205bc7c38c91099e24642e3852f0592482c3388bcc80730b041648009011a324401c83190642478c0b788b7099e001c2e8826504ee2d3428e91e50b8a0e1422680f10bca12e444f4039858200e2040c5a10b36318417c868106dd00e6004808d099e05bc6488007059200e42e28081016a3ab41f690f8816b010c26791031d82084464240818b8a09942d08685019900e6004816f011a14bc2678c91000e00e40b0831b04ca0fb41f785a3010229242f9808b8bca1942040c3ef06460234040852f095204cc119805f03963a4c90d8d5b0bce37343a64039801205bc0468c9122063b0401c82650086076c05a4039811a00240b78c9122063b0429784cf0b42166c642802780722f62004c13b0a520b0401385030012022c09a81290176030416485cd04820ab4010810e855b17341208023032608c606e828c82532b2409441358276140c013800901160ab416483b7048208c409a809715da09dc25a898c855b0b24045813b0012009c2818bff0463173412082311f0e04a40b6902b05f6015a118caed04ee042c25a8495226600ec06241358b9a0904094902b046104a67c38d352311022e09d800901160b2409a83b716e604a40608097045701ec56f41298a0604ec1db802702523e1c0bfc579071104d600485030116009c2e8844f04822d1409a819323e6165c0b28ba0826b030447488f882530b2412085c70a9a064c08781bb1f0d043e06080bb074d022e09d8009004e140c2e8808b084e10a41db810f0269022e09d80090ba21134464808a821f0b245d7810e81170b242818027025218942e986e10d4e1744226813b00121204115889f126219cc0a8900d0c8a022c7c3830b0686060430e8099028f16240e541298a06009c12082c901de15340c0808b81161b9c35b86e10d4e08ac4988933201e18f444c833308ea3072016c07b0059038e23c83131b76250a045c5d31daa16ac6318471183d00260138503048217440718129028e17341e4828302fe109c1f9842700121bc404542838b9a29fa0bfc3c90b9a0b241208a5914f630242d38ea102a23e1c05d83790b463fa43f54147828e038c2138c3d1519051e01380e3025218940bf85d30dce1adc164828306c249cc0a387f2850718942e986e10d761a9c5f887f3098e15242a2828322361f748d58b1103a627d2141c8fb23562c540e989f682ff18942e986e10d4e0b242e88a5914f63024806830b0c2e19242b189268253009c281824101c60b2416d87ea81c70b242818129004e038c0a8817f084e444c451911302fe10b479b417f920e22441e98a4c82530b2409441358ba2109c8ef89eb156e25b45dd8a4311ee12e4169856303a6)) (q (ReplayFast.packedGroup 6 0x16ec05080051d6e0fac00d82c70b7614cc1318261021e168c0a4833c8143006c002853103060f3c0904073814202bc03980d9800a112476740a1800a01cc2e08241014202ec06082b6815f006c03982c7000a14cc767844505362f9a050c00500e6006c12082c718a217047c383cf01e2462204ece5901372edc5574073858e006c00280070b7601cc2d0859f04c231841b5818317cd01ce00280070b763adc0398449013602ec060813e813700140038eb705f61122039c007000a006c4f4805f967a2f9a002c2c1000901664a48475194101564448475142500161648004806b01cc1b391be805b088c3e640058036017c00382c7048200d4002802d00aa14bc02c816502da34d41564059800e1734120801b1f0e0d1c0c981c90b5a2bb404d405580be001c01685cd000a00d4163801b0506015404e402d805a001401a80090142016c1638059003502862978034805b001400d803500be001c16380091f0e14bc0b6802d00b50166226810b11d5001602f8059000a030405d801b000e17341638241083e04a2002c05900be001c2e682411f0e036c66e8165000a2e8a02cc0a104c6017c00380a100b200d40dd801b048247cc2cc83f3089e0edc0bf40a180b2017c00382c7006a006c12082671f0e02ec06080af0b2e10bc06c80f9050a028432288f88143069405085790b160edc03d8137089e0a0207cc1471dc62b1c8fc839081b3064c5d0405980be001c163801b0482002406c80bb018206d43008f49056e05940c9814f0b4a073402c40d980be001c7c3816502da006c16382410c0206ec06c812a8137010c4ee403580be00d4003816f0b9a0d1c0048241125a0f442ba8f8b023a19dc71d8133086a06fc6e687cc806b00d4131805f02de00d40048135058e06242c9857104ee12b422681e117d6386c7238983013600ec6bb81eb0ec5026e062809b249649c423f836101f211e4491894683130a3c0b7c01b0a6a05bc45b41358036002401a81350a3a24b209ac01b058e02ec060860102ca22dc29a403580be00d2078c0d924c5017e163805e81af090417080f0815f090404ac01b23e6064c087405f8012006c1088095038a016c10880950b8a006c5e383c9015e02ec0608261083e43e484a805f026a0fbc20d40af842202542e280d7003614bc1e48f89015e060c090c18904c902be2e2856b1b4202bc20885ea812b002436d821100360484108801b076e2cac00d8095018223241f7822a812b0edc0c1844704ca0e242b58094855b2efc0118601220a0bf402b428f801224b2146ced70345084629a801b001205bc45b82110b8a0a0c62c805a850705bc45b8c91099e0c641908893051a0992108c01b02de22dc1088282851b167c8f1832109e50a0e004805a8423006c0b788b7089a0024157892c8287050c0ef41c59e9e124c6d54121889a232202fc4dd08c1006e16482c10035009e93891050b45006e00d8027000e0904090805f01ab0f4476785750cee3e2a02fc01b004e001c09085c104820714108805f0a6614c41a381931d9e2bb422484df0b460bd406a8247822e04945de4211800e17041208f8702ca05b40dd8073051a168c08e8fe8838b009c090801b000e170429982c7068e18b410a41b58cca001a097cad50002250206dc007048240441e88f8702ca05bc21080071f0e05b40b285cd048234a406d812f1f15061e19984f8824300244858121003649cc01380bb0182061c003824100be16941b08009036a06040e2821108f61fda108c94501a2251a0e2cc1908f6252a0dac3cb0c99061e003848b0ce1048600d83cb004e06d463b40b5868e001a00dc0b5003604847f591128243048405ac01b1db2009c003801b0482002405a8283180904a61568006816b0f240c391ea811709047c3816502de05b4211401b804e001c045801b016a04a4014c5c10a62090413b80288253009c003808b0b8202d412091f300360b1c29985711d9e45a40e081bf07de111425083b9026604a491a861b12122fa443f8e4f1cb904a6250857101fa0d544618dec816b006c013800704823e1c0a8816502de05b405a85330b82108c24640b58012242c013800700363e1c05a800902de05b40b2824117822d14211830b0b4a109c48188d302a20d3c352868b05b6071410889391242304205ac027006b001c6598f868037009c00382c7051e091c05a80090566006400d803503b604a429985770c4504a61a08325089a04a431185850132234a159c027000e0a3c1238241058e0acc2998ecf0b820d1c10a8f49013e112414582f58232049c5de42b3848e0482094c44d02523012147c027000e3e1c00482470482242c128c5c10979091e12380090a66468a123c027036a030400380bb1e9202d40038241058e08548f985c10a6908560c98bee836b001c16380b51f0e05940b681b5088d06260b2843c830f05bc26884d311f23e1a013c1872226061c01380091801061e00480271fd635ec48541438ad6061a090c009121501b60c4802280bf24f48119272804f017c013806d024214cc75b85bb042a112449e927304c2408a090c009180a017c013832d1a3a11341969205091e41bc128811f0b0a17c2036c05f00da14cc75b85bb042a01fe5e1844880db0024602805f004e0cb468e82b30899017e036813300be0b1c120807f024214c42998eb7068a) (ReplayFast.packedGroup 6 0xb441fa412b8b3a1052094c3c906363554191831b117d0486125860a81c73f9431883c9087e05146aa80c2814b1c1423c875280e3450c3bb405b828a24f2023d1af05422912014c36b09fd003616382c90052003402385cb02523e1a023c2c1008e00a400289af09e5011e023802900b6038c00682410ba204ac18c8321024203140528d5500e21142095d12d041241e2023c02901c61744023800d089a053c464812a82433e1c01440e3a442011a038c321076e01ec275838d20220dd202dc00d0052016c00285d100c2011c00680291f0e14f409082770b9a06740a3844d035d011e160800d000a011c5d38730808f00342e88005029a003c023807102c21b1406d83b70cf6038a0b0c005131105360068029029a053c2e88241000a1b1406d83b709d64044071414fa4163e1a0a6c005243d01c600285d100123e6c06d826b1109016e2e884ad0b9a04847c340478ba2002400289a108f221ca006c04721ba030405d800c808f0b0402380290b96133445b824112323e1a023c0290636052445b8241008e24f40a6805b054a235202dc0050ba2016c4c588d280b700147cd86df1d3621ac4c7922d0ac63f3c1b8847f1eea0582023c029000a018445b8ff70636052412085d1099e0d04809853d1f0e0fb41f7814f0aae161402d82a50f721c343a687bb11de01c4023405b800a174402d898b0e61016e0028e9d08fe12e402d414fa436053c7ed864c82c3199c462414fa0663dfa0a6c4eb202505262e88009000a44ec3e7414783b629820a1c73d054a1f1209fc95108e2253a039c07312fd04ee6ce89ee826b2624152830681af09dc0ce400981ae0022095c2a50d4504a62668b4d09e504862678b4d001d043e00286ec821705a407cc19d23e503de76f91f281e321c44c8807112a50026160800881b3472404ed1c523f901ce5fd8b9917f60272035cd311fc500261648008805300a41529162805300147554009801201cc014849f202d00a6002806b005102d62db8185241e421a039c07301e1027611089e480e701cc004808d0ade1ba2039c2c7001200140358c59011a01cc50b8af7166a26ec5cc86871962087c0fb4073801201ac62c808d000a02bc0398b9102162792039c005001201ac62c808d015e023405a80f905320364578406b80e601ac004809d074a323a04ec07300d63012039c009178e3c34035c073001235ec035892c80e70014004806b1af601ca004c2c70011020650c847b035501ce06d829d0785002600291c9011a00242e180730286358a039c0090ade170c03980050a7d01ce1218f7e80b7217c23e4009858e01cc004805b000a368429b405b8012016c12f859f11c5016e004825f00b6002404083df0b3e05842794081800a368429e405b80b6097c004405b80121a042cf800500b602344d588d509e6058404e405b8b3e0204007400981ee002402d80f700123b32085c0d9172903de00480f7000a47240029273011a0dac8e28be881f32bd414c8b9481ef00240028f0d239103c600291c880130024002853a816b302c4f240098012001405a8263116e09dc01488b7099e003c8f2838501c711345b940b580e600240458a47016a40cc131800e81bb11a443240db90c211bc23c899281b308842ac85810d961b3435d86b5042645b454440d588e6305a068cbc510b502d62b5814c815f26cc23a8870813b027414c846b15b902765618299133d00260028009013a1454014409d84ca0014004809d015e00a405a836b24e216748f640b58c1e444a057c005015e27a401440af800a02bc5a991c8815f46447ca409d84ca0014004809d0142444c014836b20090276002802904ca00240fc848f1efa04ec2788f948013002404e40a182d205cc754409d9e1a323a045c0050a7900260048073800a00a604691c8801300141328009099e13740bc8045007a00a456f85188053001429b4009800a099427a853c800f230413240058582001429580050052001c120819701ba383a003c00700521a14164808b001201cc02d408b800e00a40048d7b013901ce0038029001235ec05a406b9e9e047c71d4029800a14ac0028029115a001a014c02904820df400240298592002405782c70142022c30780a1079600142e1806b052200a404580bb018249cc03991e30c8a2c32035c0a1011601ac00240b58592323a057c08b00b5028616480090116323a04ec2c91259022e04582410f52001204ace0f0b963c9a045c2c9000a001c004808b116a24b2045c005000e170c45c800912a901ce002906b0b8622c42d181651de900a629280058592001200dc0730dc61e1a002c0050052001c120808b00363fac06a889e8117001476c801a80e7027417580fc8053001400d8feb1db21a1444f40278f7a11c43e1401b85820b2405080270052006c06c4029800a170412082c70129009e00d800501421704039808b01b1006e039800501420b1c2e0824103be14cc298801b034a3b3c2138345088a02bc06d80b1005203dc13b80b5004e06fc0e081bb0b5a0efc01d8391071e12dc1b08aa3030207440788efb11ce038c2d88b6501a22d8a078c57101c6285451d82eb1aca381c71e8d0b01fe3e8a071c31307ce1a3c355900f01c5036e002824104a23e1a057cd45014300140038eb7014211240398007000a14cc5b6848f17ce02860398007000a))) (q (q (ReplayFast.packedGroup 6 0x14152826b16c20a940028737048610cc398424381d60014152826b02923e6c370847b08de1aec1408739000a1c9c160872d060649cc3a083611615071e3a6872f210e1f1a07ac021000a02c4135892b054a03b623a873a81630b2401040718b8e0b74001402180e2008405885d1206a442423d847906fe36d421f86311fca038c0e280c323c247fa058c0b10ba2008481a807101d611e42378db50f82351413e832907961d342e986e1008e1daa058c5d100e2351413e82a10ee616ac2e986e70d6e1744010903508f236d4237877508f60dfc88491d101ea1da412480b1035641dc88087a902dd02c61e5836b01d900860588db5038e008403885d108ee11ac1bf87c11f3206ac6a291d10ba2169c92a914a8163071c01080710ba210fc3188fe510ba02c405c830b04361f0412182b188da0dfa121c0eb0e9a07144be81ab058a1dac3d0823d2215086e7f28631087e12ac7ac862f12f9071e01080710ba2071c6da846b0f820f5c6da846b0f82174423b837f23be03ac3a691d106520b8437082b1058a1aec2e891df01d61d34513824303560ce426381d30616152410d8361211e2cca121c68d0d4e17448ef80eb22120dac12183078b96135415b91e485630f9418341c78ba209f4010876b01d61d340e387bf0dc242220e3c6a70ba244240ad80471f6616642d0845902dd011e3538399184a4122010c07101d60a843a480211b6a011c15085d108ee11ac1bf87751f323dec7ac81ab114a0d840e9832f2295011e6da82a10ba2011c23b846b06fe1dd415982a106aa03d62e8910905a63b7407a81ab1152158c599852902dd008607582a10e9201c42e881c71fca35ec42e80b923a20c2c01081ab095640343ba86a5058a3a6c78488a51f26115c65d40218c6210fc4be8021038a274c47e41c78ba209f415087730b5601c42e885d30dc21b7c74d81c705620acc15087750ee626141aa42b18ba20ac4159cd4523a10ac61e586bb0ba2442415981ab058a3714452816f11520ac2159c5d1167e03d416988a4838f17441bf914b05421dcc2d585d30dce17ec37086a701d61d242e89109144205bc2948a0d166501c693380710ba242aa038c1c700e2499c23485670f810ac62948b3281cf0f247bc8f8501d2039c4be4071a4ce0a84450926705f2071c93385d100e211cc1bf407187a203ac15087490ba23de403882b1058a3d841d289d1114a0d840d58437098e074c0b78f6d0a910ac615087490ba247441628f9b114a1b8416986590dde03d423f81ab20de03847c941c7a4ce1744855926705f2499c15982b1038d0ace93382a111420ac62e89267056211cc1bf91090b8e0adc1e58f79089e0a6a158d26705f2499c2e891d105620b8437086df1d360d6c93385d108e611a41bf87c124ce03ac2e883cb0c1e0b147bc80b101720acc1cc874c856717448e89109146609d42ab836d166614a4159890086db12148ac8cc902de06ac8358c5116d10d6e1508773072a0d561628768868f0b24351433d85921b12157d149055d094653a847114bd07f600288850ba61b8435380eb11ae07f423c887b144a3fc20fec5d30dc21a9c00280eb09c2277c843918d1fe22d8c128830b09aa400c0fe8ee31f0d07f680181fd00b90c1e2e986e10d4e1a34183424384860cf41a38a38867b0cf41898307860e13a21a7c0e905050d1e3018a30867b06248b589de8673174c37086a718fe41243be432d96ca11c45c043298b4e441a191ca3508e228c2183c30709c50c8623a886886330e6c36643078b220a840ad825b07ce277a17ec4fd059e10240c0918a85f311c46da42b1a4ce44f42188a1081d70b1c075914684a32d94152899a81d702ac16580ea806b00d401140eb800a17448a5816d01d614a40cb8b331b4e0be46a291d105c21b8437386df0bf63a6c158825103550bee23c8db48563156c15842518b4e172c2e8914b02da40d41ad91f30aae16842ef8e9d0b0211fc1728f7d110103ae00285d1229605b42708535028e05bc262825105f203ac2ab8d4523a23e6c76e8e9d0dce0b3c23f86b71b3a13ec0c08117050d0be600285d1206a11d493342e1a3522f6a16dc31706d22aca168c6a3054207c215bc24b032647ca159cf49198d03a60748c50855f2d742348b5e855b0f2c59f836b1ef23e147be80e71e92331c2f28c60855322344948a5284f7172400283d104f50a6e0e291d8851f02c455442858ab63eb454982a90de508b60e586151e2e0e3a072c36b01ca119207acedd01ea1bba0ffd0e301ea425a075c3b7045900fe1db836b1d8a0e3401f81ff072e03ac1c94069879601a4762428386d6178a06eca2b08ea0372128c2511b4e0014140c7bb054a1cca13ec16d22950946128800508f609ae6ab870c84c3001409a42518ba23652121cb43145e45ac4de422b89aa2da2108c46f0e7108262629090840f2a7c56c871283ef1ca43bd90870e9100c63f3803083e73a6c86940b5898a02d20f0c01f07a9048626c812083a314bc57241c98b3a07ca0e2c3cd1a3506ee0208206836b02e419c41af821e1baa02dc3cb00b631da0a6d01107a205320d5c77d05421f220c4d0d914ad060e23b837e82ff15cc48a417988f60dfa0b7cd230f8d05b621988ef05421dca0b2c3331ae105860708662829f0f04908414d84fa10920a3c5ab0b5231d451441458b3a) (ReplayFast.packedGroup 6 0x11c441640678016170429980670bae14ac22287d310061fec40387bd06de202a033c00b0a5614cc066806701c7039c071414986de203a073c0e702631f5c23487d881cf209472781490a36474c19983af101d038e4168469104103363e988030ffe1fec40382811015019e005852b0a660c0c02dc03f00b61f4423987d880b7016c2398a210d4e1b2c0338b87244e2e0a033c835071220c202dc05b169e2d545ac82811695016e3fa87e906de1fe201fc82d08e61fc2005c00500420334005880900b600fc071884b0d9e019c2ab80050261038e0718808807f016c01080050016202406691d1007e212c07388450ac605d20c1c3131ff9039e01080cd0016202402d852901cd00fe010800b10121b3c01080cd0016202402d803f01cf00148e88021109e039c425855b0042001442581758d9e04c62638f5906c2151435e86a9201e452a073c021000a038e3678f990305016e010800b101203340738021000a038c4228819001620248e8805b1096452c07ac5b5201e3ebc880405b8042002c40486cf00420334005880900b600fe270800508ee11e41bf9035007e0d3a071c52900b700840058809019a016c07180e787ae1b3a071c021000a213c8e88845101220641e0914b095a0c4c104837d06f21aca02dc021109e002c066819700b6212c0108005101220648a5844d201e1a942358e9b104e2ebc8e885b101c63eb202dc0e700b5038e167806997260a1a02dc021000a002c404847708d60dfc23c882706d640d4165830680170334002802109c2016c7f2800b109612ac41380690a52038c1cd90c1058a0cda071c0051af6474401088450ac6217418580e306c643bc7fe837f03a60d841db90270ec501a6010800500b6033400584ab104e212c6bd91d110ba0c2c3188fe5087e213c03488451b763ffc352845503e501a60108005109e156c26383c901ea452c061922906fe10dc18f400b819a016c3188fe5087e001403485290156038c0f082c512fa18bc0054069819a016c42e830b000a35ec8e8843f0042213c0348845098a16bc2af8dbb0d4a3a6c34590a921a63d4c1f182cf08fe0cc2034c021000a016c06686311fca0f2421f80f50456086c0e282b1104d016e0668d4500b6008400280cd23a2039c0988069000a212c422881902ea209c237829a82eb158c2d8800502ea11fc2ee86f50d6a44048a54069800a1384162903508de11ec413837f076e01a2098c05b0732039e12487a880f3156c11485de80b703346a28021000a206406691d100f22114073884b0ac60e6402d8827090e11b444d837f02131bcc1db88f480b700144258563098a16c41cd83cb02121d8c165914b00b644041db83828213074c2a390af0d7a0b4c51f823d222d039e262800523a216c4010839b01ce213c0848827090e11bc23683c5206a0dfc1db81312296130419984270806165434b823d0df22cc451f4109800a0f2c18b83b706d600fc08482cc862f0f2c002837f08f6079c81a40e7800a474401080e7104e121c28d83332295039e00291d10abe131418b80e706fd0c5e1e591d11efa452c23f83330a3501e62948021000a01e442584c70b960adc0cb881923a216c4427855b062e0dfc1ce8827090e11bc1e285dd206a1bcc18f86d5084e08e4202439d800a4744010884b109e065c40c85b107960a1c1678284850f189c1434317800a039e914914a80f3172c15b8197000a13548f9862b0b42039c413846f08da40d41bf8f790456180418b836900f1039e0cb85cb23e6168424885751792118a066c0210702008407380cd10890e6e4528b0886230c443098a20819b0084002883308ea11a481a88270ace0084002883308d2209c1e58475206a033400291d1004220cc2348827079611cc1bf913f061636ec35282f71d361ac46e2884a8733138429a431f838a476418f80bd07ed039e01083810a520084002883301ce11d414dc2c52069039e14d8021000a213c3c0802110661ed43e686db08e611a43fb882705961d8c073815b0446316c425429b8a52008414d8380872f29cc2388a5c870320cc238880885370014010844f026e172c15b8197072e3a641f980f50536030a07ac24d013e03d214dc29b21ea0dfc88c83b9075a3a2458983811ae50e5e54583938b4247ca1c4c6a50d4e3a6c36582a4870b095c319438391ea1aca1beca3f14fa0dbc53c4139847a04e2197c32f0d590de6353868d09d2096c1f3434f876e0d3a1bac15b1de10dc67f3915686df08241b6c6b70d6a1bdc36682a485c30b844e5435d877a3b121adc4850a35096612c869a867336ec35386cb0d4a3a6c19c8b6f054a31a219ccdbb0d5a1a44352868b098a0f0421585b504121a6c1f3825914e90cbe34883e686533d2c306838e854b157c15242e786ba36ea170d15509910a964e690a885030ebc24291d284fb0ebc915426b85ce3c62130c15b22e9090e1e5804684231ffc235881c83fb11a423a8716829320a4234883481eb065c70740eb88e20eca05dc36b23c902c66ae89b4804308440108005016209ac07a80eb1dce3f9405d821b110103ae075800504d605242d385d1048609848ef81fc84871efc0028241048610cc3dc42438e9a1cbc2d38f9b231a1b843e4846f0d4e1f040e383cb0b96194a108c021000a02c413580f5054a090c5b080051fca02ec10d82108487)) (q (ReplayFast.packedGroup 6 0xebc394872708d23a5c39c816184861b2a098c00b0e5d01b604b8ed900161a7c11b815d09c205dc098806d044e0a7c3b683af077a380a036c00b0d3e0574036846908e61f0418187ba8263002c0ae847308d204c439983030e71057644a873a82971c3414f870681d721f43dc40d1826608dc5908dc708ea034204bc5c10016054404b85d70a4e052c7c382c902a6110407586c502ae1d62075c6c502ae03aa0a9c2410b82175c22480f981f2103c76b91f2812f025c164814b801603520a4c27701f1025e00581510b8213840a4809702a9052600581510b8213840a4809784823e1c2eb80970a722b6c0a58ee3077a0e44889414d8b820a2c1448507082d052e47c840f086d052627083208283056c4ac41398e761cdc39f873106221cca098c7430e761d1c398827d0e81039e0738ae918fa339207acd9f1c29039e0d981a9036e33ca06ac2610e4e05643a4406b8ab201aa066c36b1efa11942cc85a1023a34ec1454039877200e46f4407f993a11cc60a407183c20a0a033c4451d9d016e12581930282052c470403f992e11cc608401581aa3282005c00b002a3fac01f853309c214ac02d8ed901de378402584c700ce20b43ff855908d60c4c40e83b11ff9019e2388469075e200c3fe85591ec20d8486b405b801600fc00a852b1fd614cc0388de100ce0014368807f0626016a038cfeb0a660f24894830b02c61a9474d86b100e201fc09887df0fca37143ee407f82c61a9c36586a51d3601fc066838921a612bc25287c2819b20d44e5884c80ff211c4168841075e142a038c851104a21246e2884280cf09243e9405b95221ffc38983af00ce2f7a025c80508e220ba00ac05b0016005401f8b3d09c203bc2958eb7084e01c42998005019a039c07a84c500961dc43fd88050f4a01fc3fe40f58a6614ac0bf40e7900611ac0bf8820819b13843bf8817100e212442187b317aa16d41e0813880ff0f1411e85590b6a2432023c6b509910056005805b1d6e1124299803f0a560d1427080ef084e170415b807103c60014066804701ce01fc07a800505c200543bb407f901e11a4406401585c201fc00a40e7905e11a4411404788a60f2c073804701eb03d43e34047808e1ddc1708772808f0054407847513961c5436582cb008e1d5200ac559098e16d417084c9030e1bfc37e86b30d6a095c0a9815d0d4e1aec36a86cd02c60c341e3801505e503d6416877b0f5e11d438e82cb0eba056c33440e7902a1df4420882f0f620ccc2628475075e1c7c17382cb06161d7c1478f94819b13843bf88171062209442488430f660ccc23a872105960dcc3b0815b03a637da02dc03f00161704299800500b6175c29584450199038e1698370819b03343de87c90f721f3c3df80f50f8d033606680e301ce052440982290ff505262d8814906de0e243e9876d1f6611e40ad870f05961d3a0a4c4c70fba200c3bd900f08f20f04352871d242233f2073c81510820dbc3ef40e38fc2205c403884901ea210a066c84d0fca21444058847029a403a02dc00b00b614cc29580e2812717041c9406782b60b2c3a9405b801614cc002805b0a56039c066405b801614cc01f806700b601b63e487b90f861f3c03687be80b70f2c002805b0fbe1f643ea87e50eda131c2ad84750b62121413a870f200e1bcc16283610cb21e8c0b0846680b714cc2e082b70a56016c049814d1b760c2c01a819708ea052441a40359f2a0f2c7bc80b90069065e392836f0e29053635283890d162134264881a8127211c420882d102601b624283af0b6246ca033c3cb000a21443bf87cb102e20c44248475098e1c8416287b3047a0e5437a864f02b60b2c3b0403f8016019c01f8ed91fd61384077852b0a6600143688de100da2f9c15782cb0c42056c0498fb30d4e1b2c74b83af0421024e614882c80db170424c83a51ec242747408fa9029900fe00580671d6e00fc1ee8d450891012e1898dbb08d61a94262880d0eea0f042da825903e500fe03381971a8a002c0338eb7089214ac1a285c1056e109c2998005007e012c3bb806d103a01fe40783c50b6a11bc38c82c505961eac3ac823d06e901b603f8eb68097138407783af08e611d4234804b0eea1c5c165875702b63ecc35487c10d9a3a5a025c4e101de0f2c036830b01260b9c2ab833317ca3b243f487151a7a012c7c2406d80da0d74388406d9f2a02f405c8f4900d900fe4168469104220b401f847502ea1c720cbc067001614cc4038b3d1062209423984750fea1c840bac2cb0559019e005853300ce3fac2958ed9032e086c6f0817504560c4c124c4710fb108ae6dd847107121f0a10dc7ff0fa6201c40583af095e474c23487e708fe0e843fe4197905a11c4401406780161704299800500ce175c2958427032d07ce1978dba83c312c47be4197832e07840f9822904361dac1b7876c84531efc3ea83890c05086e2af85af098a0f0423c821b0f720c4c1c2818684370dbc1c4870f1f660b2c5da41f3898a0f743f2878310360c4c1e085b51b763bf435282c524221eda0f0c4c507ba13843f08bd510a21dfc40b85af078211e43198721047a0b143d9419787ba13843ee87c70ef6204c4218313078211ac1bc847708f2208436587f10e3a0b2c1628c510eba17d414140e781ce065c23887d906260ce20cbc3dd1bc105d6238883481cf) (ReplayFast.packedGroup 6 0x24e00580931076002c41580a50fb6204441b82e110710296005882b08e6029418187ee814b20ac234881e8127002c299852d0cf100ee01d80270a62057201dc03b010311d4098407182c61c9a01dc531004f002c752402189aa22ba005c071059201c41638027004201c405285cb0126090400584e10102202401d81c323e6012479f803d020211dc3fb403b8042009c005807109c209047c38095019a00ec021890b02032b7c29f40cd80e23e1c2e585071125020601380210016033405285cb00e2090427082c103be04040e18bcb0bfa47cc0248f3f007a44cc040410184823e1c09080eb95b623e2066c4e10016009c0388241014a172c8f98199058e0b040ed8d630a7d029600584e1004e14ea049c0710592009c01086da812326cc238899e80e3002c88480278b82002c01385d7088a061c03880930096149c06682c705920b0423c80a502ae0242066c027030e170400585d7088a024c025852700e2201c16382c9058213843a987bd0f4a055c3348805019a081a049c071004e17042eb8445001604e40498071004e17042eb8445027203ac18981010a4e109c7f584a30016058c7f886a50d5a1abc348866f0c8611e40a582c50282351407f4141862605043b9876b0ed20f0410f82d31ff20f9c176847700e9050614f87c70f7e1e8426285af029d040603880270b82175c222800b09c214e409c80eb0626040416580270b82175c0388445027211e40a541018016138434f817702c608dc0ab82211fe237fc35380610d96039c67485131c020d442c1409189c2081c382870b0e4203341108c5b0e3d01c600585c1004e3fac2eb844500e2149c21382670e6a1cc439f8313098a36ec35286ad0d261a2c33f873707820ccc2da8e8b06be101c27e85ff01220402066c645019901c60c385c1004e175c2228feb0016138429c80710482035448a84e105920b0439a898908f2191442d887310de218c42c80cd0b620b4c142886c81ab170428691f280e3009c2e085d7088a002c0388735012711e40a04071804e17042eb84e1001614e40c384450d3e1cd423c847702621ccc16280710e4e1d0439780d50cd21cb2038c5c10bae111426a836b01d201c48f281990125033606684b10505061e2e080270bae11140c382c917cd061e005818708d605620c3c0270b82175c0c384450271061e00580270b82175c22280db059205640bfc46b0e6904e63b8829f0f79009e01382c7027105860b0899508d626a20b0c46908e2264a09cc139001605720acc7390eea0a7c3e04141859604c209fc7330ede0a7c3dd4139801611d409882cb004d04c60a587028203086431c40ff8e8e46ec3c140f794e211c452d40dd96c611c45bf40d182c22e0a04bc97708e225ea036c4e102aa11c40368157028101b609f81590f11012e12082c9029200c607b8264804f025c2e0800b004e090401885d70a4e034402584490ffe11ac40e90110cee04aa025c06d0a4e002c1648ed90266012c3e187d90eb2203c38c882d106a087c19985b5030e131423d818d0aae158c3f6810101fe20bc44383411b0a098c6e440d1804e0344164847518b9034604b8027006201b42e0800b05923b6402580dd01a21b5a025c5270482012c76f854c81bb090409886f3032a087c06e923504d648da06ec241026219ac17682cf04820a2c32581fc81a300c4013809700da3b642e085d7084e149c00584e102720d140bf84690bfa1f02036c00b067a3b6416485270b82002c27080dd0bfa012e0a98f868063009c04b800b09c201b406880310f861f6441887ff0eb2089c189917709d21abc3218e8f039a012c41a80bf0a71012e2ab81bd0ab620b47b7882e80630d1c6f0803108e21f4a018c22709c20ebc8b9858300620c4c36587530d4e18fc22e84e51d1e012c26181cd08d201743fe416188e22d9a068c06d004e002c19e406d804e025c2e0800b09c20b240368539017e138407782410db204c436584750e4244d4382406d8016025c013806d059209042e084e101a21c6441888350eb206f4416846f103a17f41e58f87086e3ef447c40d1801601b416482410b8203442ed8195043e04c433586cb226a214434482ed05a60b043d941318d4e1394234847509862bec38b40d185921b62036c73b05921704270847501ba21bc2fe80d0804f025c005806d004e170429385d7001613840bb8ed90262058c0b080ef068a064c14f821f0ee61dec0fb85b5098a0ccc3528e010d160cd482384fc832713840bb817f89c203bc3df81c70f8e16d435284c506661a2c27e81b100ca33b20b1c74d053e1d220b0c00b02ba058414f877303ee1e0c3528e9b08ea0e541aa814a82c3109c00587b902731efc3e781c70f8e16c424286a5098a0ccc74d86930d160bf478c41319db2138409880ef0b82149c2eb842700161cdc394873f0b6a13147d9818706661a942ab8f090d261a2c8188be509fa0b3c16e847f0e5a102490a86e51e0904c6005815d1db2149c00587370e621d1c09c873f0b6211a40c387390ac60f2c17b874080db002c03680278262009c14f86d082630574238873480db002c34f815d09c208dc0bb809700da03bc1d7813102c2089c14f91730b06380c18586cb077211a435387751fc60d743be41618d3e0ebc3b5874d08d208843e081610b0504c6036800b0d3e057427080ef0262)))) (q (q (q (ReplayFast.packedGroup 6 0x11c1594003800600d2023d0a921b61bd440c8047109500ee0b78844806b0a2414581bf013e06ec0614027801e0b2c00580150cda019c69f4015801e0b2c00a8027005b14c46d24027802a002c53d4015804e14c422781370242005417c9266802b031c09988330e0202f46c382b9147d003e0078d45005a1744005866100d2472c0168b33005a1744884800b0cc200d4292816f002a0dfc8e8855f0b4e003c8a58d190872034c6da4015805a17448e880551f361b7c74d86e70bf61adc37086bb001e002c3308035015e36d401d9109034a099c15290db002a06ac7cc8082806b01a401685d1001619848e5802d0ba200d41bf91d100e23e6c37385fb166641dc00586610ba24424913805c806b01a4016800b0cc217448e5802d16661744005866100e2442401a8db50a4a0294041c46b01050296016803b1666002c33085d123a23e6c36f8e9b0dce17ec35b86e10d7601a488481a504ce05bc2af82a521b6434c893858108fe0e8c10e82c512ba005485387991eee06ac0b3836b042a08b201ac02d0016198403880690ba247442d3910902420c740a2914d1f0605c429291f502de0d1405c8035036a059c1b481aa80d300b42e8903500d205e2038c16d20ed01a601685d10016198488480690a5e2cca034c055005a002c33085d1206a47442d3910908de11e40418db5063a0bc40d5803500b90156016800b0cc217448848427024236d421c914a80771d341508748805b0154016800f02520444052802d001e442407f80710b82175c033852d084e148c01d869f197e02ec0958141090e056403483a3027d01a62af85af097e15fc16786cd00d21ad409c41418e6e1dcc14f87be827f44242e085d7084e019c01d852d0d3e32fc29180bb025611fc7b9412b8abe434c37a86f70d2a17ec822915f22ae25e2094cfeb22110446016800f221204c4033810588f200ea05dc73f0f8e0a7c3bd40a5805a002c33c402d814a14940078d45014a14bc00780a50a6200b42e680bb06fe2a9c069c43f0252217205dc84f108a47442af85af0ec602bc4048479206a11ac4138f7b1f3238ec7ac8c3307a20e6c1488571109603841b384cb03a642640b38db7147e095c6fd40af887e0212016c0a50a5e0294292802c80a73c6c869402d814a14c402988190ec6213c422914b089a12b41998345046600b472d4053814a14bc052852500a601566a2800e80a7003c0338819229647444278763108a41ec2af805522ae0dc436686c9059e0b4c35a8e9b0736034c869818108fe2ad402982bb20dd01560078067108a02948a5884f23a2206483d80af00aa2d5c23688270796079a02ac0f300ce0f742518377063a05148a68f8302e247d474c80b902ce0bbc16d8b95220201543598489090e1aec1b28ffa815f2114427907b23a240d4237847b104e0dfc02d8b9522020154359847f0d76459c7ba40a5801e02947f5813e814b02bc052813f0016003c2e085330a56204415b88010176351441f40bb8782002c41d85b108ee11ac40f80bb146e271453b855f06e20b4c1628a2c817716c400580bb0eb620dc2af837105a60b143d640bb8b622d045c48b510666157c1628b03047a1a7426184cb01762e2a057c0a5001634fa052c00b001e019c41e4059889a1c0425680c700b1016e267802880b3164c2b88d96802b15f48a080150c6a3ba201ac5d30dce17ec20e4015842645040e782d8801f003c01a914a801f044400a852f001d005600586610029003e0078b33002b016c052801480ab16c444d90f3220100560078035001600544dd89b7239602ba00ac00b006a003c095847108ea005401a800b107a472c81a4015994e016400a8c5311060c7402a84831f2a47ec1b3858d020a3d12095cc3b1902472c5354111806a442205ec43508a220240999035018e427c3e640a5806a01fa020c0411e7501fe0d29108801f01fc007926680ff003c02dc035106500fe1858e8a801f00d488483af006a11a423a847108e6003c21d805b007e01fc6da803506fe335c18e9035017a45344e880838f820a843ba407fa3a2453c02ec52502dd016e239803506fe016c007803500aa1494168843b08e20ebc2bd81470312174c37086e70d7617ec2bf85830106155c05282c5019a280c89a831480b7003c01fc00b0cc1003e01a800b08ea003c41e847306fe057c1c08cd7206a02e405e81110b1a22fa007c1410a4a11c423980350282003c02d8055007e01fc1708bf880b7308c62782e1189101562278120801f00d40958141099e171c0078bf3223230141e58afb058a220c89f805b049a13c4642400f88d211d4239814b099e11c41d780551d2e1b2c366863f0cfa057c02e81cd1d1e05440078f83061610a46118e8b1891015602a89c1055a281a0a5c8e513022dec1568b56828300d409f412b827e4744292812a827f002c41e41398302034a095c47308e211a41d786370272024c641803f0256312209cc1f5090a2fe4611812b87960c7489f4121838a275c6f89260820338040db81a91a0638840198fdb1ac207ac71c40cd899e331a052c2af04461882049c55f1d8500d6049815d006a11c401dc1390e6900d600580930cf2148c00580930cf2057401d85c108d211cc0ac864b0796220c09585a323c2092c18d8035027d024e298852b0016029476c800b0126029641584711001) (ReplayFast.packedGroup 6 0x2ac162806d005202e40558051017601bc0578925044a0aac066865d0aae17ec8ab80a50d4101be05d806d00a2035c037852f0a4a016a028c0bb005201b405c836b00a215a406080af124a03fc155865b0d520a4c8438251000a02c2057c36b05ae02bc2ab8c790aa611fc0e68ecb1e3e493a060c02903b201bc00280d880a300a402880050186031406040d985261a0a062c029018a24941498250818b00a403680af0aae157c4ed80dd052629ba061c02900da077406886a105563c7c0ff4051805201bc02880d105322672037c02903b20a64075405180520144492829901610146014806d015e155c2af89db01ba0a644cc40298156000c0788003018a0a8414f80290186014429885f880a3000c062829f01860a8401480b902b60144295810080a302e40628003020a236411180ab00da27ec16280d91f66131402886a7031a2afc365806f06d6454c2c14105800602ac062810501860a7c078c2c901e1031600180c4820b000c00280f1054214cc014410180062af42388ae081ff32642388c4a81f3256c4ac406d815601b41648a4a80db243c0018293155900ee05c81e500da0554238803a81e3287c2388a1c81d725c4238896e81b32a042388a8281af07b458d40d58cb20aaa060c0c10d05031654784711529030e4b2847112cd030614981d881770abc05d8003052627ea05ec4c7215e163c10640bb855200140b08003053227ea05cc0ab059602e400189c2817302ac16589e301560b2c16482930f1102be2d982d70bbe1bcc32c924f031e3c52055c6a3000621d4055829303e102ae0018875000a0a6436240358a6200d2052c52d23950286001878f0e6e0a643df4095800a011a007c00f18e1022e3bf82930f95020e1f780c880330064924408181de1f9203bc0770f72000c5d640778006001403b827f12c501de002807705321cc203bc003000a09fc4ba40719c3a06c467f4069879211042df912906360d0420d406780060b8a02ec76706f61ca202cc10d0599015e001913880ab0024151404780060362020c2c100120b1c29182650472011c02085570ade012639587410e5e1cb43938aa10e79011e004803d058e149c11b806501cd01064d68ec8807b0ba4005403b93fe244c52a4039871a0e2c03b832a806b0014018c00320ad00a6561847115cd00868e4800520ad005600a80210e99009e08c811b21390086113821f0ec10056110821f0f95003e1fd83fe801b257c4b5400b9d92049c5f24007803a005c0be4003801a001c2e680030482002c29084cd11760ed47c38523006a003a005c015000600340058005004e149c0038feb0482461c2e682c9058e2bbc09981c31db2175c09687db21762f3c0a680fd077200847078677082e1354018906a80430b0400285090a0e1434010803d04f644ca00ac003001a002c00280270a4e001c7f585cd04823e1c1648d2115de04cc2eb8f030fb609c45e783bd01f9003600180070b9a09041188003000e00a400680050592035c00685cd048200141e4901301823b5c00a400d84820014132816902e600545df4007800e00e4290800c8073002c0018005000e00342938026801f001479d400d80060904003800f012a00340cc8523099a172c79080a31d7a00d416480050082031201ac2c91699003e00680070006090426685cb23e6148c2d1826502e605a474c82c900760904132817305820b2426682c70b9613c4010800f060a015a007c24104ca168c0fc817305920b1c03d9132801b000c164800b0006001401380070b9609040068eb701aa00d404a800f15b6141c22485a3122a3aea01ac00d0016000c0028027000e090406a80ef202a0b0475b85cb04ca0b1c0e18eaf03f62f2c8f980490a12141c289803d0b4607241c78b05006a019c48a83da806b2bbc09980fc801b002c0068d3f001f001c0018241012a0664075400d8016000c0028027000e172c12082c104ca0b1c5e581c30bae47cc28385131d5e142402485a3007a003422483db001e0bd4123828a801f0e441c784b708be1c6c00087da801b002c01385cb1d5e2f2c2fe8e9f0016019c289802115de04cc25091330072279c097400780060b24003800304c6001c0018029006a003c006890b058e49b40068005174a1d8c27983ef2342011c3e6821f0fc620644228333045e0402023c9871372269c078898b02c900d60018029001e22dc0068005089a14f44648380800f00d40018241005209940b98169001e001c635808b119200ee0018005026a1fdc23d8722800f003c22680030482001c0144035800600a40078035048209940b480050a7a13c45d9812d0852112c01d819d03721cd4238873a80771624558403584820284132400f8052000c00780050b8200d41208148801f17040078002806b001403381530b820904132816902e62f0427785d6806300f489940298052000a016c0050a7100a6002800b0046009e0a1883c8047090400285c1009603e4007c241000a00c2001c0032212003c165802300ce000c08281308047003c16580030102057200ac59d09a217348f08d910045000e00780ab000614bc0134003801e0b2c013802d001e0b2c00a80270a62452c0018d45206a149401482fb00b100a629284cf005222744964003802a14c459b800f0a4a00ec0b5831d024223347c181d1084e167c2cb8003059e)) (q (ReplayFast.packedGroup 6 0x111446440238a4e008a052c52d0e85027600191bc8127000c13f4081800644c203cc00301390086001802080df01145a3404d8a5a03ba024c4c50abe1bcc37a86f70d4e1ad42fd8dbb1ea60d242bf403f9f8a0992000c03100de123c80b80010a5608d2000c06f000214ac032400180de009c6d7848f202e085c08f8465005645e41b0923307b2347c01f8d451a5e083c2ab800100920b247e08b8d0a1a02c2024c06f091e085c68f820f0aae34bc6a282df023e48cc23280271b5e00fc80b836122f200ac00085230246031c05c8277000a0b1c28681e301ce21540f4804904da1caa000c52301de047c013804d00021c6c38981830e3d01be247806f00624274040811f00f102060379205091e00c484e8b6d023e2ce41dd4079891e291c09d406f891e045408c888b24650096018802500b61de2012c055012e1e04012877f00d714cc028405b8a62014202ac05b2212014e0298ed900de1dfc02a806b18ce1dda035c0550746014c2228b7280ab1e0c3b985b100a601bc3bf806b0ef2015429184a701261dea035c05b0e52014c037877f0f0601e43be806b0ef6182425791cf094e0c2c22d407980de1dfc3c187730b62014c2ad84c72366435c23f89ed239d01ae03c806f0efe1e0c3b985b100d61ddc2538ec30aae276c450406b8b7a01aa03cc4e1010202f202dc0bb00b614ac3bd405b8176014c76c87830b5e1db4037877f00b61ddc1d784a70125016e05d876d00a601bc3bf8783088a016c3bc852b0ef601e42cc85bf07e21dcc1858c9a80f302ec035d08b00a5016e02980bb088a1db4037877f0f06015409083ab0edd014e3b8806b01761e0c06087730ee201bc3bf876d00a61de4189846b12ae1dd41628769059601e43a4405381821dc43b68db10ee60f04291877b00b61dcc037877f0f061dd48e7805323b5016e3b6877300de016c3bd878300de1dfc2d8877d014a132426586b30daa000c1348766818302ec3b88957005211ac22181030ee902ee04b878081031dbc0358771088a11ec47e81070e0d015622280550102148c3bd40818ee616c404092610796473c04940818ee616c42bd809308fe17ca02ac5bf07922174318831b09d6148c618877b0ed2184416b80d30ecd009604b878100aa009424b8b3a804b025c3c0844508861db43b889570ee611dc23583130ede1dd4162876905961d2403c8783004a123c07240798b621dac169837100f2155c2af877d249a331a02ac777005202ec3bb80550ed20b143634055804a01543bd80970f021ddc00187670b7608fc2eb84c5012e1e04220876d0ee6268c23a80c080ab025c3c080030ade093c76482b5135900963b5877d00061d9c01287770eda11d438382cb058a1d243b4913520b23c2436440258efa00943bd8559010100963b580970f022cf4012805481831c1c0ba8774817b1ddc05dc4730edd02e613180ca808f14bc2968046816f3b6401440b181ce46f2057c533006102ae2228030814b42a487984c8812f17440184095814200143b9405180060142047c003011d00c604a8030811f1dec046c79701170a4c3e3408781161e6a040c003010e1c1c23a87770a82021c4ab870708de1dd43b584ab0ee61d9c04685b90f0234bc3c182d50101021e16582c50ed61d243b48d430d761b2c8ab806f0efd02060408777050a177c084877e810311d438382cb058a1dac3a4876903a60b4c05e406f80061d9c01886470a661ca2012c771004a155c2b7877d0eda403c35386cb22ae1d24165895680d711dc3b740558efe15b4012c5bb0ee200a42358d2b0ee90036037806b00ba003405b80470e560204591400d80d60154160806f001a00947818d12804b01ac02e8055058201bc0068e2b004a39340478dcd0e5d0096037806b00ba009408b8b230e55009604e806f00aa0b04006806b04aa01747158dd5004a35ac04386050caa025c59182a6812f0154006806b1ad604747ef86d303ca08ba012c1d71dc638340f2802515ad023e047820b022e3d046d44091858e08da040cf9f01bd01be781805d00de33ec0db82631be901be0d481b104c633c2035c05500d501b616282e280d7265c028405d808e3ac40d040559d6e0152028d13900b9010e2f48578807f0bfc87e83871fa60ca201dc0431eaa032201cc4130816143a014c0ab059200ec01c802904ce023401f832313020a542998096807f00ec0148299052600fc299802905260a6407c403b815602e401c82c5005201440358299052600fc34180f70efa088c82c865d0c821ae40f7821314de148c295803a80d7014405580b900720b140148267011a07640688323065a260414a81d3012e14c429589f101ba056c0354051859202aa01fc02904ce00e40468397000a024201cc0ab00720b24014803f06460a5c14a89810a62025a01fc03f007202ac03680bb01720b140668557059200a414991570d060354365403f815601b402880b903ca02ec16281d5059200fc0144039815601b402880b903ca02ec16281d5059200a401c803f81ee0a4c0684039815601b405c81e501760b14164836b01d200a401f82930d060aac01c865d0746271a01fc0ab00da014405c81e501760b140ea82c9074a15842ec802903b203744f8823f0b6e1314191815b04ba0a5c7d98ef107c226043568b5f16b63adc33f8081084e0d741d7803e80a3) (ReplayFast.packedGroup 6 0x176400182e304aa00f47f58095034a175c2cc85bd001a0fc48d0804f0f2e0ccc0d08044801b00f42eb85bd0b3609547f58095034a000c01f842b00ba00340dc826500360b1c1a28f290131011668781b11c5101060018041008700ec012404180121e7a01fc0030f1900f601e81a5000600fc028403d80061e4a01dc1a500ad00de3e0800322dd00b62069160804f00240284023822e049425d401395d62ddc1ac83531c59002e2eb80308013000c0138263058e00140138f030046002c11b80e7002600140048b3d00020b2406d40278046002c002802d0082099429c859f058e009c11b809a805b00240098b3d001600140a88eaf00d201dc1638237002a01bc01b401b858e01ba009c005010a0014005809100060014005803b0016004c16380148027002400d80130a4603bc1d78003004600f40058005077a00b201fc47505921c22011c023001100f60028eaf1e06010201dc74300731e6c14c87ca8027002c00280130a7100b603d8d0480270b2400180050342002c009859f004e019c12f80050122039a013c00500c23abc27940138012001400181a10026002c1638237004e11241a2802d04ca22dc78183ef0772039c01d8730805b00242dd816902e613b45d44027801202940094023800a00f200dc00b000a024400d80670026002400280230482148c0138265059200b478180e6805b00242dd8005033a3b5c1f58276804f002429182410b76001408540238012017c00dc0bf001600b2009ceb70011002e01382c90012149c002801300460684005801b167a010c04d401b801216ec29680131d6e0014005802907d20b1c03480e7008a06ba009c013074600242938eb7009a16ec002803900060684005855d00360c2401dc0030aba04cc00d4039807200242938eb7000a0d14044840b088247ac03487bd05321e3201cc0091d6e149c2dd800500760d14205803920c2002c034825f01cd00ee1ee80090a5a149c2dd8005007600fc005804303420272021c0090a5a001403a403f848209c47e28f868017161c005403b800a002429380130746013400181a107ba16ec01d800113e61b8c1e1403b800a002429380130746013400181a11d6e04cc22480fd164206b42c386e88027004c00485850015009e0028064802700140328009009a3adc01d8527004e3edc0018125000a068429686e3007e2cf43c687950f0e0c4c009403f859204cc80d80fc804f000c013403980720d12013c0050012149c0d08be50b0e427401d804d004e048c01f8ed900ca0d1400d403f80120134293803b17ca161c00281a1005200240028b3d1fd601941a281ad00f100ee004852d00864274013812300762cf46ce83248077002402185271d4e14b475b85bb008e2784224803b20a600fa021c04300123adc0258047089212641224075858e2bf2025c0030086002475b8005008e112424c807905321e4c2348790808f002475b800500c2149c00181a10a5a16ec16483e9058e011c5eb8045021d010e004852d0a4e16ec0028b3d00c2012c16381a115fa2f5c034401380123adc293804d0b76001400181a100863edc0098e7d066627cc7f987968087002484e8be50b0e395417581191bb9004e0048eb70a4e3edc2bd80050bb239f400181a11c5e004c741856b0086161c73182e51ca9004e1cf821909ee159436186751e260cec00981910532062a01bcfeb006e175c2de83451cae321a01bcfeb000a00dc03a8dff069a3804100809b81ce01a203dce230362021203acfeb0006001403481b100ea2f2c19f8ee1161d01d600281690a46067c1a28b0e806f175401b84451fd6128c0028d0519d2340425b84b119b2342404d817309da0b24449807b1996330403a80fb061e1c4a04dc0031796070c19f80df199e028201bcfeb000a026c01b80b119d202b41a240b186ae37fc058825f22d102c601b8005015b148c2898505179618a2052c4410051028e052802501461e82052c005010a1e8400182990f09028e00182930f09023e0128067800a021202fc7930a62195a024c0570146012416180670596000402f40498146012424b909c80930b0c295800304aa01dc027808f009245f43e74049809242a2051c0a501463fac3aa40a380ee028c3b080ad0ea60c4c235875700021d9464d852b0eb902b603b80a30ec211142958ecf0eba1d2c11d80ad0d4a36ec1858fa6815b16d4262868b04121d94000919b0ead02960428003052a1d2a051c25500d502760738084812f13ac051408580d2027203cc735005211ac05c406985922dac023c0790e8a1c0c034804708ea1cec2228eb280d31c0c05880ec808f00c403480470e8e000439c8b3d02fd011e04287370b62011c3a185230e7e157c04e80470e860b1c16087270e5e038c396408580d2011c3a180a5079210fc0428d7b10ba18c439887330e8e0c6c1d580970e8a16fc29184eb0e7e30c4308872d05ae034c39540a5806201a4221873516d611ac081873880d300a4018873b015a1cec034874700621cc405282810a461cfa034c03100d21cdc05d80a480d3148c03440bb8062148c06082cb0e621cec23487390e7e0b843a082ad01750306018873b017a110439b80a508d21ce405d80310e621cec18e82f10a461d04170873e817b3adc01840ad8e6e02b405dc4730e6502e6000873881631c0c23d8b6b0e66))) (q (q (ReplayFast.packedGroup 6 0x48f4195811301c2485432d865f0d521bec824883b0f2a20fc4df8836800b013400d8067068a0b2c010800900aa013401a803d00020084004800b00aa013400d8035015e00141d180ab002200643a5878d0f0e004c89240198042002402a804d0036022c010800900aa013400d8035015e003c149825b12221f3a007c0010156019c004842700420062002c0010156019c0048021001a01b4002801700aa003c01e80131cbe00546864019800a0154007803d0782004c0f9808c8017002430a800b002f0b14027400b8002008402680350012015401e801b015602bc0338005001e004c0e083351d5e0d1478b800b0c3a0172005c0f300020024259806d005d0006026800300ae00043df8017001600d400d80bd0f8e1f143e78049098a157c18c857e8003015c00b800b003602f40108001004a020401980190f3e12143c740018016006c00b8001017a12ec23f801980661e7c8e98796802f0084057804680230084023400b804202bc1d18001098200e2002c0050016004c03140058f7e0044002800b1b760e24022400f80d20182005c7bf15960a4c53140058f7e00ec567400180ae000c00081190236006c1a2811700950006162800116e604ca000c01b015e02f4010800b0b32166c2cb806f00020fc41f9802b022a13fc02c810d0232006454d40018232006c05783bd00b601c405e81150016166c01183a3006a008400782bf1d26005c0028b23008e00043cb4005a36e46e416a800500861e3a00bc0bd16f9003e0578eb5077a016c011801b068a003c05e80710aee01bc005859b006a00841198115057e3a4c00b861519be48bc0e540178036004405780bd002e3abc01b4071815e0ef402d80bd05c6008c75a801b068a012a037c0af077a016c0118eb500360d141618119009702f40108025009e003c8b887be806f00dc8dc806f1cde012c733406f8042157c023404595a60a4c534403b8526299a01cc047004a0114040402f807638247248e27005e359a018c039006101ae2ae803080b73b3c01840579f3e00c2029c4430061009e2ea8030803714ac018400d8062008402885330062008401280510006011c02d803d0a56015c14987970002014c3c7804900363adc0068a8700d61e7a00dc03100420144001852b004a015c1498797008e016c01e800100a61e3c02484450baa02041a284750e1211cc234878b004e0b2c7bc81af0036385a000c0030f1a004c25780010f3d015e018802100a214ac023802500b600f43e380570f7a004c25780010f9d015e018802100a214ac3e380470006014c3df804900ae3adc0068a870f9e01ae7428db307fa474a02bc0310042014429587c700a61efc02480030f0e16dc012805b007a131411d84450baa015c3e783450aba36cc13984fd1c661acc8d6828c80b700c4010805a807b000c01e406581060af401885d5012d003602991a1060100160328005001a00844ac406580060192034c7bd00d20a4c52d8a5714aa012482a84c50a2d01a63de8ac1157a2aec02484c506da3d4a002c005000646c43de40679fd600c2032c7bd05261e32031c0310f7a000c0108feb13f1018601080032331017e018802100d50176200825b01e90136010805080371d2c0ad8794802f006c0268d0f002e39aa026c04b009a344a00dce651a1a006c72f402980a600a202bc7bf0f861f2c1ad87c48003000401440539db200c2026c34d00ed012e1a5807680930ccc03b40478006021a019c293006501161d78076806f39ec7328e0d1c9a38ac0d38e6a8013002401840278796009a000c001006d010e21580768083141c28885a2807f02cc12d891080133adc0008009004d00f63ca82930f8900262358008807739241758dd08013111400487bc80731d6c0248760806f11ac0134033801a023a013c021006e0092010c005001a01a200dc35300ed005e1ac8076802b0d4403b4013862601da004c009000646c2008c01316e200140088a64802700344d2401180060a4c566400d834a000c009819b00860b1c009813d034a000c00992390086005c4cb82c1007a00440068299009e1d3400a8dfd1c6e06dc6af803319fd005e0d280268027004c001801b0085004e00b8021001a0a643868ee7001a0a6401d85230f8e069401387cf0022000c01c807700261f0c1408ed90f7d004e01d852300ee004c00682991fd60d148528c7a8077003414c81a500421c3400885390b7a00ec23a908b0f8500ee00682991dce1c32010c00d0592191a009c0170086004c0d280270022003414c80030072037c16082351fd6013c3e18011034a01dc03283bd075e32247254017801a0a7401040138076029c04f801304ca0092009c0a9014e005c00e80cf034a004c16182c702f63c1c006803b034a009c0088299221216942de8a3d147229045138185137e08fc16b82788027069405480a7003e00347b481c3058213b427885a3007e010429185d50b7e0d0c0098076808306940088237004e003414e8003153a01cc038403f834a018a01ec011007a069411b403d80760b1c0124011801a0a7401080430022003414c85270f8a01dc01e8feb016d00f63e390a5016a0b1c3a6401b8012265a009c01304de01f2008c00d053a14b4010400d812601042ec800d002200ec029401180fe00360188011058200f4006844500060b24779400d8082) (ReplayFast.packedGroup 3 0x6c00280df003e048c19f8117246201ac08e8021000e072c1618205001500360048021059608cc0288007804200d400381ca80170c9c6a680250e120a4c3864009800a0004010861900a60022002c04d015e0084002800980720ef400640058042001400d8050800b001400080ab00120084028800b00aa00d40578d7f04a6448c01f803c801700840288035015e003a002c0010156019c0048021009a006c0058005234200d40328cdf059648bc00884b7001a046400b800900420154009801519d6096c66640139b16096c7054011809a006c00080ab000a00d41658021015e009c185800900aa00c4162804f0146)) (q (ReplayFast.packedGroup 1 0xa2002c005000200b406f801d014e001c02081a2800f001403580df003e048c08b9231023a0024010800d067e013400d80070466080c161800a800f) (ReplayFast.packedGroup 0 0x6017c000800500a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27558 : (runProg 6 (evenMask 217) (s27558,get4 s27558 0) p27558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h79 h94 h96 h100 h116
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s27558 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4862 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1114,Z5272,Z1114,Z1114⟩,⟨Z2207,Z5730,Z2207,Z2207⟩,⟨Z3352,Z7515,Z3352,Z3352⟩⟩,⟨⟨(R Z298 u69 69),Z4927,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1385,Z5421,Z1385,Z1385⟩,⟨Z2402,Z5826,Z2402,Z2402⟩,⟨Z3661,Z7808,Z3661,Z3661⟩⟩,⟨⟨(R u46 Z670 46),Z5005,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u65 Z1700 65),(R Z5514 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2639,Z6831,Z2639,Z2639⟩,(R Z4139 u96 96)⟩,⟨⟨Z917,(R Z5126 u96 96),Z917,Z917⟩,⟨(R u46 Z1933 46),(R Z5634 u96 96),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7073,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4797 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4878 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1195,Z5322,Z1195,Z1195⟩,⟨Z2239,Z5757,Z2239,Z2239⟩,⟨Z3428,Z7581,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z418 65),Z4950,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1407 28),(R Z5444 u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2448 u103 103),Z5850,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3756⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5021,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1757,Z5550,Z1757,Z1757⟩,⟨(R u116 Z2693 116),Z6865,(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5156,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R u7 Z1997 7),(R Z5655 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z7220,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4813 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4894 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1265 121),(R Z5351 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2271,Z5777,Z2271,Z2271⟩,⟨Z3531,Z7656,Z3531,Z3531⟩⟩,⟨⟨Z486,(R Z4966 u96 96),Z486,Z486⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5470,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6720,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3818⟩,⟨⟨(R u65 Z845 65),Z5046,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R Z5592 u96 96) u100 100),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2719,Z6897,Z2719,Z2719⟩,(R (R Z4764 u12 12) u76 76)⟩,⟨⟨(R u116 Z1006 116),Z5200,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u57 Z2086 57),(R Z5680 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),Z7366,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4830 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z4911,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u94 Z1320 94),Z5382,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5796,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3606,Z7770,Z3606,Z3606⟩⟩,⟨⟨Z599,(R Z4986 u96 96),Z599,Z599⟩,⟨(R u79 Z1598 79),Z5489,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2560,Z6789,Z2560,Z2560⟩,Z3859⟩,⟨⟨Z888,(R Z5089 u96 96),Z888,Z888⟩,⟨Z1871,(R Z5611 u96 96),Z1871,Z1871⟩,⟨Z2833,Z6985,Z2833,Z2833⟩,(R (R Z4781 u12 12) u76 76)⟩,⟨⟨(R Z1074 u69 69),(R Z5239 u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u46 Z2143 46),(R Z5705 u100 100),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7469,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R (R Z4846 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4866 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1132 7),Z5276,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2214,Z5734,Z2214,Z2214⟩,⟨Z3359,Z7531,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z336 7),Z4935,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1389 u92 92),Z5429,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2418,Z5836,Z2418,Z2418⟩,⟨Z3691,Z7833,Z3691,Z3691⟩⟩,⟨⟨(R u94 Z686 94),Z5009,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1706,(R Z5519 u96 96),Z1706,Z1706⟩,⟨(R u116 Z2644 116),Z6836,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z938,Z5138,Z938,Z938⟩,⟨Z1963,(R Z5638 u96 96),Z1963,Z1963⟩,⟨(R u116 Z2923 116),Z7137,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R (R (R Z4801 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4882 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1203,Z5330,Z1203,Z1203⟩,⟨Z2243,Z5763,Z2243,Z2243⟩,⟨Z3471,Z7598,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z428 65),(R Z4954 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R Z5452 u100 100),Z1447,Z1447⟩,⟨Z2461,Z5863,Z2461,Z2461⟩,Z3778⟩,⟨⟨Z774,Z5032,Z774,Z774⟩,⟨(R Z1761 u100 100),Z5561,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2699 116),Z6884,(R u116 Z2699 116),(R u116 Z2699 116)⟩,(R (R Z4752 u12 12) u76 76)⟩,⟨⟨(R u28 Z972 28),Z5165,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2041,(R Z5663 u100 100),Z2041,Z2041⟩,⟨(R u57 Z3020 57),Z7261,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4818 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4898 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1274 121),(R Z5357 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5781,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3547,Z7697,Z3547,Z3547⟩⟩,⟨⟨(R Z490 u76 76),Z4970,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5474,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u57 Z2515 57),Z6733,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3826⟩,⟨⟨(R u65 Z853 65),Z5054,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,(R Z5598 u96 96),Z1819,Z1819⟩,⟨(R (R Z2744 u54 54) u61 61),Z6905,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R u116 Z1015 116),(R Z5209 u96 96),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u121 Z2112 121),(R Z5688 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),Z7404,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R (R Z4834 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4915,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1342 28),Z5389,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5801,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3614,Z7777,Z3614,Z3614⟩⟩,⟨⟨Z635,(R Z4991 u100 100),Z635,Z635⟩,⟨Z1614,Z5494,Z1614,Z1614⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6795,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3866⟩,⟨⟨Z899,Z5100,Z899,Z899⟩,⟨Z1903,(R Z5615 u96 96),Z1903,Z1903⟩,⟨Z2852,Z7004,Z2852,Z2852⟩,(R (R Z4785 u12 12) u76 76)⟩,⟨⟨Z1079,(R Z5248 u100 100),Z1079,Z1079⟩,⟨Z2164,Z5710,Z2164,Z2164⟩,⟨Z3257,Z7480,Z3257,Z3257⟩,(R (R Z4850 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4870 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1141 7),Z5292,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2222,Z5745,Z2222,Z2222⟩,⟨Z3384,Z7538,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z341 7),Z4941,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1393,(R Z5434 u96 96),Z1393,Z1393⟩,⟨(R u79 Z2431 79),Z5842,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3713⟩,⟨⟨(R u94 Z695 94),Z5013,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1724,Z5537,Z1724,Z1724⟩,⟨(R u116 Z2648 116),Z6851,(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨Z943,Z5146,Z943,Z943⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5645 u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2945 57),Z7145,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4805 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4886 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1231 u72 72) u87 87),(R Z5342 u96 96),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2248,Z5768,Z2248,Z2248⟩,⟨Z3498,Z7608,Z3498,Z3498⟩⟩,⟨⟨Z440,Z4958,Z440,Z440⟩,⟨(R (R Z1471 u30 30) u61 61),Z5457,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2485,Z5869,Z2485,Z2485⟩,Z3784⟩,⟨⟨(R u79 Z788 79),Z5036,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1765,Z5576,Z1765,Z1765⟩,⟨(R u116 Z2707 116),Z6888,(R u116 Z2707 116),(R u116 Z2707 116)⟩,(R (R (R Z4756 u12 12) u76 76) u100 100)⟩,⟨⟨(R u28 Z978 28),Z5175,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2052,(R Z5667 u100 100),Z2052,Z2052⟩,⟨(R u57 Z3030 57),Z7267,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4822 u12 12) u76 76)⟩⟩,⟨⟨⟨Z160,(R (R Z4902 u12 12) u76 76),Z160,Z160⟩,⟨(R u121 Z1280 121),Z5374,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5785,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3568,Z7704,Z3568,Z3568⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z4978,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1554,Z5479,Z1554,Z1554⟩,⟨(R u121 Z2541 121),Z6756,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3830⟩,⟨⟨Z864,Z5066,Z864,Z864⟩,⟨Z1825,(R Z5602 u96 96),Z1825,Z1825⟩,⟨(R (R Z2767 u118 118) u125 125),Z6925,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z4773 u12 12) u76 76)⟩,⟨⟨Z1030,Z5215,Z1030,Z1030⟩,⟨(R u121 Z2121 121),(R Z5696 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3071,Z7453,Z3071,Z3071⟩,(R (R (R Z4838 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨Z267,Z4919,Z267,Z267⟩,⟨(R u28 Z1347 28),Z5400,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5815,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3620,Z7783,Z3620,Z3620⟩⟩,⟨⟨(R Z650 u69 69),(R Z4995 u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1663 1),Z5501,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2602 116),Z6802,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3881⟩,⟨⟨Z906,Z5108,Z906,Z906⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5620 u96 96),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R Z2872 u103 103),Z7018,(R Z2872 u103 103),(R Z2872 u103 103)⟩,(R (R Z4789 u12 12) u76 76)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5258,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5714,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7492,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,(R (R Z4854 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4874 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1148 7),(R Z5314 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2228,Z5752,Z2228,Z2228⟩,⟨Z3415,Z7561,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z389 1),Z4945,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1399 28),(R Z5438 u96 96),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2439,Z5846,Z2439,Z2439⟩,Z3729⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5017,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1744,Z5544,Z1744,Z1744⟩,⟨Z2656,Z6856,Z2656,Z2656⟩,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z958,Z5152,Z958,Z958⟩,⟨(R u7 Z1992 7),(R Z5650 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z7203,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4809 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4890 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1235,(R Z5347 u96 96),Z1235,Z1235⟩,⟨Z2256,Z5772,Z2256,Z2256⟩,⟨Z3505,Z7636,Z3505,Z3505⟩⟩,⟨⟨Z473,Z4962,Z473,Z473⟩,⟨(R u94 Z1479 94),Z5466,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6715,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3801⟩,⟨⟨(R u1 Z817 1),Z5040,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R (R Z5587 u96 96) u100 100),Z1790,Z1790⟩,⟨(R u116 (R Z2715 u100 100) 116),Z6893,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,(R (R Z4760 u12 12) u76 76)⟩,⟨⟨(R u28 Z987 28),Z5185,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5673 u100 100),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u57 Z3034 57),Z7299,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R (R Z4826 u12 12) u76 76) u96 96) u100 100)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4907,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u28 Z1291 28),Z5378,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u46 Z2304 46),Z5790,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3591,Z7713,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z531 79),(R Z4982 u96 96),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R Z1574 u15 15),Z5483,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u121 Z2548 121),Z6782,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3839⟩,⟨⟨Z879,Z5078,Z879,Z879⟩,⟨Z1833,(R Z5607 u96 96),Z1833,Z1833⟩,⟨Z2826,Z6950,Z2826,Z2826⟩,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨Z1067,Z5225,Z1067,Z1067⟩,⟨(R u121 Z2128 121),(R Z5701 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3211,Z7460,Z3211,Z3211⟩,(R (R (R Z4842 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨Z293,Z4923,Z293,Z293⟩,⟨Z1367,Z5410,Z1367,Z1367⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5819,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3649,Z7791,Z3649,Z3649⟩⟩,⟨⟨Z657,(R Z5000 u100 100),Z657,Z657⟩,⟨(R u65 Z1692 65),Z5508,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),Z6813,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3885⟩,⟨⟨Z913,(R Z5118 u96 96),Z913,Z913⟩,⟨Z1925,(R Z5628 u96 96),Z1925,Z1925⟩,⟨(R (R Z2877 u87 87) u103 103),Z7045,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,(R (R Z4793 u12 12) u76 76)⟩,⟨⟨(R u94 Z1104 94),Z5268,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2189,Z5723,Z2189,Z2189⟩,⟨Z3327,Z7508,Z3327,Z3327⟩,(R (R Z4858 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4863 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u94 Z1116 94),Z5273,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2210,Z5731,Z2210,Z2210⟩,⟨Z3353,Z7517,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z309 7),Z4929,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1386,Z5424,Z1386,Z1386⟩,⟨Z2404,Z5830,Z2404,Z2404⟩,⟨Z3666,Z7811,Z3666,Z3666⟩⟩,⟨⟨(R u94 Z681 94),Z5006,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u65 Z1701 65),(R Z5515 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2640 116),Z6832,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R (R Z4733 u12 12) u76 76)⟩,⟨⟨Z924,(R Z5128 u100 100),Z924,Z924⟩,⟨Z1937,(R Z5635 u96 96),Z1937,Z1937⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7074,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4798 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4879 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1197,Z5323,Z1197,Z1197⟩,⟨Z2240,Z5759,Z2240,Z2240⟩,⟨Z3430,Z7583,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z421 65),Z4951,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1409 28),(R Z5445 u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2454,Z5851,Z2454,Z2454⟩,Z3763⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5029,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1758,Z5551,Z1758,Z1758⟩,⟨(R u116 Z2694 116),Z6874,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5157,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2030,(R Z5656 u100 100),Z2030,Z2030⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7223,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R (R Z4814 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4895 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1268 121),(R Z5352 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2274,Z5778,Z2274,Z2274⟩,⟨Z3534,Z7657,Z3534,Z3534⟩⟩,⟨⟨(R Z487 u76 76),(R Z4967 u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5471,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2507,Z6722,Z2507,Z2507⟩,Z3821⟩,⟨⟨(R u65 Z847 65),Z5047,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5593 u96 96) u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2735,Z6898,Z2735,Z2735⟩,(R (R Z4765 u12 12) u76 76)⟩,⟨⟨Z1008,Z5201,Z1008,Z1008⟩,⟨(R u57 Z2089 57),(R Z5685 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),Z7367,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R (R Z4831 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),Z4912,(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R u94 Z1331 94),Z5384,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5797,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3609,Z7771,Z3609,Z3609⟩⟩,⟨⟨Z609,(R Z4987 u96 96),Z609,Z609⟩,⟨(R (R Z1601 u87 87) u96 96),Z5490,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6792,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3860⟩,⟨⟨Z890,(R Z5090 u100 100),Z890,Z890⟩,⟨Z1879,(R Z5612 u96 96),Z1879,Z1879⟩,⟨Z2836,Z6988,Z2836,Z2836⟩,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z5240 u96 96),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u46 Z2147 46),(R Z5706 u100 100),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7470,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R (R (R Z4847 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4867 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1135 7),Z5285,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2217,Z5736,Z2217,Z2217⟩,⟨Z3373,Z7532,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z337 7),Z4937,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1390 u92 92),(R (R Z5431 u96 96) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2425 u15 15),Z5837,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3696⟩,⟨⟨Z689,Z5010,Z689,Z689⟩,⟨Z1712,(R Z5524 u100 100),Z1712,Z1712⟩,⟨(R u116 Z2645 116),Z6838,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨Z940,Z5141,Z940,Z940⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5639 u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7138,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R (R Z4802 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4883 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1207,Z5333,Z1207,Z1207⟩,⟨Z2244,Z5764,Z2244,Z2244⟩,⟨Z3472,Z7601,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z430 65),Z4955,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R Z5453 u100 100),Z1461,Z1461⟩,⟨Z2463,Z5864,Z2463,Z2463⟩,Z3780⟩,⟨⟨(R (R Z779 u12 12) u15 15),Z5033,(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨(R Z1762 u100 100),Z5565,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2701 116),Z6885,(R u116 Z2701 116),(R u116 Z2701 116)⟩,(R (R Z4753 u12 12) u76 76)⟩,⟨⟨Z973,Z5170,Z973,Z973⟩,⟨Z2042,(R Z5664 u100 100),Z2042,Z2042⟩,⟨(R u57 Z3021 57),Z7262,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4819 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4899 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1276 121),Z5363,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2291 u76 76),Z5782,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3550,Z7700,Z3550,Z3550⟩⟩,⟨⟨Z491,Z4971,Z491,Z491⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5475,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u57 Z2518 57),Z6737,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3827⟩,⟨⟨(R u65 Z854 65),Z5056,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,(R Z5599 u96 96),Z1820,Z1820⟩,⟨Z2757,Z6906,Z2757,Z2757⟩,(R (R Z4769 u12 12) u76 76)⟩,⟨⟨(R Z1017 u92 92),(R Z5210 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u121 Z2115 121),(R Z5689 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),Z7419,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4835 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4916,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z1343 28),Z5390,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5809,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3615,Z7778,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z638 79),(R Z4992 u100 100),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u28 Z1623 28),Z5495,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u116 Z2589 116),Z6797,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3868⟩,⟨⟨Z903,Z5101,Z903,Z903⟩,⟨Z1905,(R Z5616 u96 96),Z1905,Z1905⟩,⟨Z2853,Z7005,Z2853,Z2853⟩,(R (R (R Z4786 u12 12) u76 76) u96 96)⟩,⟨⟨Z1082,(R Z5249 u100 100),Z1082,Z1082⟩,⟨Z2166,Z5711,Z2166,Z2166⟩,⟨(R (R Z3258 u125 125) u128 128),Z7483,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R (R Z4851 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4871 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1143 7),Z5296,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2223,Z5746,Z2223,Z2223⟩,⟨Z3385,Z7539,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z342 7),Z4942,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1395 28),(R Z5435 u96 96),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2433,Z5843,Z2433,Z2433⟩,Z3716⟩,⟨⟨(R Z700 u110 110),Z5014,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1726,Z5538,Z1726,Z1726⟩,⟨(R u116 Z2649 116),Z6852,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z945,Z5149,Z945,Z945⟩,⟨(R u7 Z1981 7),(R Z5646 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),Z7149,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4806 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4887 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z5343 u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2250,Z5769,Z2250,Z2250⟩,⟨Z3500,Z7613,Z3500,Z3500⟩⟩,⟨⟨Z459,Z4959,Z459,Z459⟩,⟨(R (R Z1472 u30 30) u61 61),Z5458,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2487,Z5871,Z2487,Z2487⟩,Z3786⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),Z5037,(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z1773,Z5580,Z1773,Z1773⟩,⟨(R u116 Z2710 116),Z6889,(R u116 Z2710 116),(R u116 Z2710 116)⟩,(R (R Z4757 u12 12) u76 76)⟩,⟨⟨(R u28 Z981 28),Z5176,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2053,(R Z5668 u100 100),Z2053,Z2053⟩,⟨(R u57 Z3031 57),Z7273,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4823 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4903 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1282,Z5375,Z1282,Z1282⟩,⟨Z2295,Z5786,Z2295,Z2295⟩,⟨Z3575,Z7705,Z3575,Z3575⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z4979 u96 96) u100 100),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1557,Z5480,Z1557,Z1557⟩,⟨(R u121 Z2542 121),Z6757,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3833⟩,⟨⟨Z873,Z5071,Z873,Z873⟩,⟨Z1827,(R Z5604 u96 96),Z1827,Z1827⟩,⟨(R (R Z2769 u118 118) u125 125),Z6937,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z1032,Z5220,Z1032,Z1032⟩,⟨(R u121 Z2123 121),(R Z5697 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7456,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R (R Z4839 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨Z268,Z4920,Z268,Z268⟩,⟨(R u28 Z1349 28),Z5401,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5816,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3642,Z7787,Z3642,Z3642⟩⟩,⟨⟨Z652,(R Z4996 u100 100),Z652,Z652⟩,⟨(R u1 Z1666 1),Z5502,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6807,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3882⟩,⟨⟨Z910,Z5114,Z910,Z910⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5624 u96 96),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R (R Z2874 u87 87) u103 103),Z7027,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R (R Z4790 u12 12) u76 76)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5260,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5715,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3318,Z7496,Z3318,Z3318⟩,(R (R Z4855 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4875 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1149 7),(R Z5315 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2236,Z5753,Z2236,Z2236⟩,⟨Z3422,Z7563,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z392 1),Z4946,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1401 28),(R Z5439 u96 96),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u79 Z2440 79),Z5847,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3742⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5018,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1746,Z5545,Z1746,Z1746⟩,⟨Z2658,Z6858,Z2658,Z2658⟩,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5153,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u7 Z1993 7),(R Z5652 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z7204,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4810 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4891 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1239 57),(R Z5348 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,Z5773,Z2259,Z2259⟩,⟨Z3519,Z7639,Z3519,Z3519⟩⟩,⟨⟨Z476,Z4963,Z476,Z476⟩,⟨(R u94 Z1481 94),Z5467,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6716,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3803⟩,⟨⟨(R u1 Z823 1),Z5041,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,(R (R Z5588 u96 96) u100 100),Z1791,Z1791⟩,⟨(R u116 (R Z2716 u100 100) 116),Z6894,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩,(R (R Z4761 u12 12) u76 76)⟩,⟨⟨(R u116 Z1000 116),Z5190,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5676 u100 100),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u121 Z3045 121),Z7300,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R (R Z4827 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4908 u96 96),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u28 Z1302 28),Z5379,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2310,Z5791,Z2310,Z2310⟩,⟨Z3593,Z7714,Z3593,Z3593⟩⟩,⟨⟨Z535,(R Z4983 u96 96),Z535,Z535⟩,⟨(R Z1578 u15 15),Z5485,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u121 Z2550 121),Z6785,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3840⟩,⟨⟨Z882,Z5081,Z882,Z882⟩,⟨Z1836,(R Z5608 u96 96),Z1836,Z1836⟩,⟨Z2827,Z6955,Z2827,Z2827⟩,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5234,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2131,(R Z5702 u100 100),Z2131,Z2131⟩,⟨Z3231,Z7461,Z3231,Z3231⟩,(R (R (R Z4843 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4924 u96 96),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1378,Z5413,Z1378,Z1378⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5820,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3651,Z7793,Z3651,Z3651⟩⟩,⟨⟨Z663,(R Z5001 u100 100),Z663,Z663⟩,⟨(R u65 Z1694 65),(R (R Z5509 u96 96) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),Z6814,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3886⟩,⟨⟨Z914,(R Z5120 u96 96),Z914,Z914⟩,⟨Z1928,(R Z5630 u96 96),Z1928,Z1928⟩,⟨Z2878,Z7059,Z2878,Z2878⟩,(R (R Z4794 u12 12) u76 76)⟩,⟨⟨(R u94 Z1107 94),Z5269,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2194,Z5726,Z2194,Z2194⟩,⟨Z3335,Z7511,Z3335,Z3335⟩,(R (R Z4859 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4864 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u94 Z1119 94),Z5274,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2212,Z5732,Z2212,Z2212⟩,⟨Z3355,Z7518,Z3355,Z3355⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4930,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1387,Z5425,Z1387,Z1387⟩,⟨Z2407,Z5831,Z2407,Z2407⟩,⟨Z3670,Z7823,Z3670,Z3670⟩⟩,⟨⟨Z683,Z5007,Z683,Z683⟩,⟨(R u65 Z1703 65),(R Z5516 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2642 116),Z6834,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z926,(R Z5131 u100 100),Z926,Z926⟩,⟨Z1951,(R Z5636 u96 96),Z1951,Z1951⟩,⟨(R u116 Z2910 116),Z7075,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R (R Z4799 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4880 u12 12) u76 76),Z35,Z35⟩,⟨Z1198,Z5325,Z1198,Z1198⟩,⟨Z2241,Z5761,Z2241,Z2241⟩,⟨Z3469,Z7584,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z422 65),Z4952,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1412 28),(R Z5449 u100 100),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u46 Z2456 46),Z5852,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3775⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5030,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R Z1759 u100 100),Z5558,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2696 116),Z6878,(R u116 Z2696 116),(R u116 Z2696 116)⟩,(R (R Z4750 u12 12) u76 76)⟩,⟨⟨Z970,Z5160,Z970,Z970⟩,⟨Z2035,(R Z5661 u100 100),Z2035,Z2035⟩,⟨Z3018,Z7227,Z3018,Z3018⟩,(R (R Z4816 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4896 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1270 121),(R Z5353 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2280,Z5779,Z2280,Z2280⟩,⟨Z3545,Z7659,Z3545,Z3545⟩⟩,⟨⟨(R Z488 u76 76),Z4968,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5472,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u57 Z2509 57),Z6727,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3823⟩,⟨⟨(R u65 Z849 65),Z5049,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R Z5596 u96 96) u100 100),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6900,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4766 u12 12) u76 76)⟩,⟨⟨(R u116 Z1009 116),Z5202,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u57 Z2095 57),(R Z5686 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3056 121),Z7392,(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R (R (R Z4832 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),Z4913,(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5385,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5799,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3611,Z7772,Z3611,Z3611⟩⟩,⟨⟨(R u79 Z629 79),(R Z4989 u96 96),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u28 Z1611 28),Z5491,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6793,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3861⟩,⟨⟨Z892,Z5092,Z892,Z892⟩,⟨Z1893,(R Z5613 u96 96),Z1893,Z1893⟩,⟨Z2850,Z6991,Z2850,Z2850⟩,(R (R Z4783 u12 12) u76 76)⟩,⟨⟨Z1076,(R Z5245 u96 96),Z1076,Z1076⟩,⟨(R u46 Z2154 46),Z5708,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3254,Z7473,Z3254,Z3254⟩,(R (R (R Z4848 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4868 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1137 7),Z5286,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2219,Z5737,Z2219,Z2219⟩,⟨Z3375,Z7535,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z339 7),(R Z4939 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1391 u92 92),(R Z5432 u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2428,Z5839,Z2428,Z2428⟩,Z3708⟩,⟨⟨(R u94 Z690 94),Z5011,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1715,(R Z5531 u100 100),Z1715,Z1715⟩,⟨(R u116 Z2646 116),Z6848,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R (R Z4738 u12 12) u76 76) u96 96)⟩,⟨⟨Z941,Z5143,Z941,Z941⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5642 u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2939 57),Z7140,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4803 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4884 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1221,Z5334,Z1221,Z1221⟩,⟨Z2245,Z5766,Z2245,Z2245⟩,⟨Z3489,Z7605,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z431 65),Z4956,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5454,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2469 46),Z5866,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3782⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z5034,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1763,Z5566,Z1763,Z1763⟩,⟨(R u116 Z2703 116),Z6886,(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R (R Z4754 u12 12) u76 76)⟩,⟨⟨(R u28 Z975 28),Z5172,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2044,(R Z5665 u100 100),Z2044,Z2044⟩,⟨(R u57 Z3022 57),Z7264,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4820 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4900 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1277 121),Z5366,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5783,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3564,Z7701,Z3564,Z3564⟩⟩,⟨⟨(R Z492 u76 76),Z4972,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5476,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u121 Z2535 121),Z6739,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3828⟩,⟨⟨(R u65 Z856 65),(R Z5060 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,(R Z5600 u96 96),Z1822,Z1822⟩,⟨Z2761,Z6923,Z2761,Z2761⟩,(R (R (R Z4771 u12 12) u76 76) u96 96)⟩,⟨⟨Z1023,Z5212,Z1023,Z1023⟩,⟨(R u121 Z2117 121),(R Z5691 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),Z7440,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R (R Z4836 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4917,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z1344 28),Z5397,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5810,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3617,Z7779,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z641 79),(R Z4993 u100 100),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5496,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2590 116),Z6799,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3875⟩,⟨⟨Z904,(R Z5102 u96 96),Z904,Z904⟩,⟨Z1914,(R Z5617 u96 96),Z1914,Z1914⟩,⟨Z2856,Z7006,Z2856,Z2856⟩,(R (R (R Z4787 u12 12) u76 76) u100 100)⟩,⟨⟨Z1088,(R Z5251 u100 100),Z1088,Z1088⟩,⟨Z2171,Z5712,Z2171,Z2171⟩,⟨(R (R Z3259 u125 125) u128 128),Z7487,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R (R Z4852 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4872 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1145 7),Z5303,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2224,Z5748,Z2224,Z2224⟩,⟨Z3386,Z7543,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z343 7),Z4943,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1396 28),(R Z5436 u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u79 Z2434 79),Z5844,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3719⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5015,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1729,Z5541,Z1729,Z1729⟩,⟨Z2651,Z6853,Z2651,Z2651⟩,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z947,Z5150,Z947,Z947⟩,⟨(R u7 Z1984 7),(R Z5648 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7158,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4807 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4888 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),(R Z5345 u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨Z2253,Z5770,Z2253,Z2253⟩,⟨Z3501,Z7614,Z3501,Z3501⟩⟩,⟨⟨(R Z461 u12 12),Z4960,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u94 Z1475 94),Z5464,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2489,Z5872,Z2489,Z2489⟩,Z3787⟩,⟨⟨Z811,Z5038,Z811,Z811⟩,⟨Z1787,Z5584,Z1787,Z1787⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6890,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,(R (R Z4758 u12 12) u76 76)⟩,⟨⟨Z982,Z5177,Z982,Z982⟩,⟨Z2055,(R Z5670 u100 100),Z2055,Z2055⟩,⟨(R u57 Z3032 57),Z7287,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4824 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4904,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1288,Z5376,Z1288,Z1288⟩,⟨(R u46 Z2297 46),Z5787,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3585,Z7707,Z3585,Z3585⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z4980 u96 96),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1560,Z5481,Z1560,Z1560⟩,⟨(R u121 Z2544 121),Z6759,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3835⟩,⟨⟨Z875,Z5073,Z875,Z875⟩,⟨Z1829,(R Z5605 u96 96),Z1829,Z1829⟩,⟨(R (R Z2770 u118 118) u125 125),Z6938,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4775 u12 12) u76 76)⟩,⟨⟨Z1044,Z5221,Z1044,Z1044⟩,⟨(R u121 Z2125 121),(R Z5698 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 Z3105 116),Z7457,(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R (R (R Z4840 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨Z269,Z4921,Z269,Z269⟩,⟨Z1355,Z5402,Z1355,Z1355⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5817,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3645,Z7788,Z3645,Z3645⟩⟩,⟨⟨Z653,(R Z4997 u100 100),Z653,Z653⟩,⟨(R u1 Z1672 1),Z5504,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6810,Z2613,Z2613⟩,Z3883⟩,⟨⟨Z911,(R (R Z5115 u96 96) u100 100),Z911,Z911⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5625 u96 96),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R (R Z2875 u87 87) u103 103),Z7031,(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,(R (R Z4791 u12 12) u76 76)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5263,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5716,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3322,Z7497,Z3322,Z3322⟩,(R (R Z4856 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4876 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,Z5317,Z1182,Z1182⟩,⟨Z2237,Z5754,Z2237,Z2237⟩,⟨Z3425,Z7579,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z398 1),Z4947,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1403 28),(R Z5441 u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u79 Z2443 79),Z5848,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3746⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5019,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1755,Z5548,Z1755,Z1755⟩,⟨Z2659,Z6859,Z2659,Z2659⟩,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5154,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u7 Z1995 7),(R Z5653 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z7206,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4811 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4892 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1242 57),(R Z5349 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2268 u12 12),Z5775,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3527,Z7642,Z3527,Z3527⟩⟩,⟨⟨Z484,Z4964,Z484,Z484⟩,⟨Z1487,Z5468,Z1487,Z1487⟩,⟨(R (R Z2504 u110 110) u128 128),Z6717,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3805⟩,⟨⟨(R u65 Z840 65),Z5043,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R (R Z5590 u96 96) u100 100),Z1805,Z1805⟩,⟨(R u116 (R Z2717 u100 100) 116),Z6895,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩,(R (R Z4762 u12 12) u76 76)⟩,⟨⟨Z1002,(R Z5196 u100 100),Z1002,Z1002⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z5678 u100 100),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u121 Z3046 121),Z7303,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4828 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R Z4909 u100 100),(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5380,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2332,Z5793,Z2332,Z2332⟩,⟨Z3594,Z7731,Z3594,Z3594⟩⟩,⟨⟨(R u79 Z538 79),(R Z4984 u96 96),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1592,Z5486,Z1592,Z1592⟩,⟨(R u121 Z2551 121),Z6786,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3854⟩,⟨⟨Z884,Z5086,Z884,Z884⟩,⟨(R Z1839 u52 52),(R Z5609 u96 96),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2828,Z6978,Z2828,Z2828⟩,(R (R Z4779 u12 12) u76 76)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R (R Z5235 u96 96) u100 100),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2136,(R Z5703 u100 100),Z2136,Z2136⟩,⟨(R (R Z3232 u61 61) u64 64),Z7463,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R (R Z4844 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z4925 u100 100),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1379,Z5417,Z1379,Z1379⟩,⟨(R u46 Z2370 46),Z5821,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3654,Z7798,Z3654,Z3654⟩⟩,⟨⟨(R u46 Z665 46),Z5002,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u65 Z1695 65),(R Z5510 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2637 u52 52),Z6818,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z4021 u12 12) u76 76)⟩,⟨⟨Z915,(R Z5121 u96 96),Z915,Z915⟩,⟨(R u46 Z1929 46),(R Z5632 u96 96),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2888,Z7060,Z2888,Z2888⟩,(R (R Z4795 u12 12) u76 76)⟩,⟨⟨Z1108,Z5270,Z1108,Z1108⟩,⟨Z2196,Z5727,Z2196,Z2196⟩,⟨Z3341,Z7513,Z3341,Z3341⟩,(R (R Z4860 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4865 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1125 u118 118),Z5275,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2213,Z5733,Z2213,Z2213⟩,⟨Z3357,Z7521,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z335 7),Z4931,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1388 u92 92),Z5426,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2413,Z5835,Z2413,Z2413⟩,⟨Z3689,Z7826,Z3689,Z3689⟩⟩,⟨⟨(R u94 Z684 94),Z5008,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u65 Z1704 65),(R Z5517 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2643 116),Z6835,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R Z4735 u12 12) u76 76)⟩,⟨⟨Z935,(R Z5136 u100 100),Z935,Z935⟩,⟨Z1954,(R Z5637 u96 96),Z1954,Z1954⟩,⟨(R u116 Z2911 116),Z7078,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R (R Z4800 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4881 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1200,(R Z5327 u96 96),Z1200,Z1200⟩,⟨Z2242,Z5762,Z2242,Z2242⟩,⟨Z3470,Z7597,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z427 65),(R Z4953 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5451 u100 100),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2459,Z5860,Z2459,Z2459⟩,Z3776⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5031,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R Z1760 u100 100),Z5559,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2697 116),Z6880,(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R (R Z4751 u12 12) u76 76)⟩,⟨⟨Z971,Z5163,Z971,Z971⟩,⟨Z2036,(R Z5662 u100 100),Z2036,Z2036⟩,⟨(R u57 Z3019 57),Z7258,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4817 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,(R (R Z4897 u12 12) u76 76),Z87,Z87⟩,⟨(R u121 Z1271 121),(R Z5356 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2289 u100 100),Z5780,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3546,Z7684,Z3546,Z3546⟩⟩,⟨⟨(R Z489 u76 76),Z4969,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5473,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u57 Z2512 57),Z6732,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3824⟩,⟨⟨(R u65 Z851 65),Z5052,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5597 u96 96) u100 100),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6903,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4767 u12 12) u76 76)⟩,⟨⟨(R u116 Z1012 116),Z5208,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u57 Z2099 57),(R Z5687 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3057 121),Z7400,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R (R Z4833 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4914,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1341,Z5387,Z1341,Z1341⟩,⟨(R (R Z2346 u110 110) u125 125),Z5800,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3613,Z7775,Z3613,Z3613⟩⟩,⟨⟨Z632,(R Z4990 u96 96),Z632,Z632⟩,⟨(R u28 Z1612 28),Z5492,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6794,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3862⟩,⟨⟨Z894,Z5095,Z894,Z894⟩,⟨Z1902,(R Z5614 u96 96),Z1902,Z1902⟩,⟨Z2851,Z7001,Z2851,Z2851⟩,(R (R Z4784 u12 12) u76 76)⟩,⟨⟨Z1077,(R Z5246 u96 96),Z1077,Z1077⟩,⟨(R Z2160 u58 58),Z5709,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3255,Z7479,Z3255,Z3255⟩,(R (R Z4849 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4869 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1139 7),Z5290,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2220,Z5740,Z2220,Z2220⟩,⟨Z3382,Z7536,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z340 7),(R Z4940 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1392 u92 92),(R Z5433 u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2430,Z5841,Z2430,Z2430⟩,Z3712⟩,⟨⟨(R u94 Z692 94),Z5012,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1723,Z5534,Z1723,Z1723⟩,⟨(R u116 Z2647 116),Z6849,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R (R (R Z4739 u12 12) u76 76) u100 100)⟩,⟨⟨Z942,Z5144,Z942,Z942⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5643 u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2941 57),Z7141,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4804 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4885 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R Z5340 u96 96) u100 100),(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z2247,Z5767,Z2247,Z2247⟩,⟨Z3495,Z7607,Z3495,Z3495⟩⟩,⟨⟨Z436,Z4957,Z436,Z436⟩,⟨(R (R Z1470 u30 30) u61 61),Z5456,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2472,Z5868,Z2472,Z2472⟩,Z3783⟩,⟨⟨(R (R Z783 u12 12) u15 15),Z5035,(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨(R Z1764 u100 100),Z5569,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2705 116),Z6887,(R u116 Z2705 116),(R u116 Z2705 116)⟩,(R (R (R Z4755 u12 12) u76 76) u96 96)⟩,⟨⟨Z976,Z5173,Z976,Z976⟩,⟨Z2047,(R Z5666 u100 100),Z2047,Z2047⟩,⟨(R u57 Z3029 57),Z7265,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4821 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4901 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1279 121),Z5373,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5784,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3566,Z7702,Z3566,Z3566⟩⟩,⟨⟨Z493,Z4974,Z493,Z493⟩,⟨Z1553,Z5478,Z1553,Z1553⟩,⟨(R u121 Z2538 121),Z6753,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3829⟩,⟨⟨Z859,Z5063,Z859,Z859⟩,⟨Z1823,(R Z5601 u96 96),Z1823,Z1823⟩,⟨(R (R Z2766 u118 118) u125 125),Z6924,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R (R Z4772 u12 12) u76 76) u100 100)⟩,⟨⟨Z1027,Z5213,Z1027,Z1027⟩,⟨(R u121 Z2119 121),(R Z5692 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3069,Z7441,Z3069,Z3069⟩,(R (R (R Z4837 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨Z247,Z4918,Z247,Z247⟩,⟨(R u28 Z1346 28),Z5398,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5812,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3619,Z7781,Z3619,Z3619⟩⟩,⟨⟨Z644,(R Z4994 u100 100),Z644,Z644⟩,⟨Z1659,Z5498,Z1659,Z1659⟩,⟨Z2596,Z6801,Z2596,Z2596⟩,Z3880⟩,⟨⟨Z905,Z5105,Z905,Z905⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5618 u96 96),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2862,Z7008,Z2862,Z2862⟩,(R (R Z4788 u12 12) u76 76)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5256 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2177,Z5713,Z2177,Z2177⟩,⟨(R (R Z3260 u125 125) u128 128),Z7490,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R (R Z4853 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4873 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1146 7),Z5310,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2225,Z5750,Z2225,Z2225⟩,⟨Z3388,Z7547,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z344 7),Z4944,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1398 28),(R Z5437 u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u79 Z2437 79),Z5845,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3722⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5016,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1743,Z5543,Z1743,Z1743⟩,⟨Z2655,Z6855,Z2655,Z2655⟩,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨Z952,Z5151,Z952,Z952⟩,⟨(R u7 Z1986 7),(R Z5649 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z7169,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4808 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4889 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1234 u72 72) u96 96),(R Z5346 u96 96),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2254,Z5771,Z2254,Z2254⟩,⟨Z3503,Z7634,Z3503,Z3503⟩⟩,⟨⟨Z472,Z4961,Z472,Z472⟩,⟨(R u94 Z1476 94),Z5465,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2498,Z6713,Z2498,Z2498⟩,Z3789⟩,⟨⟨(R u1 Z814 1),Z5039,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z5586,Z1788,Z1788⟩,⟨(R u116 Z2714 116),Z6892,(R u116 Z2714 116),(R u116 Z2714 116)⟩,(R (R Z4759 u12 12) u76 76)⟩,⟨⟨(R u28 Z984 28),Z5181,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2070,(R Z5672 u100 100),Z2070,Z2070⟩,⟨(R u57 Z3033 57),Z7298,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4825 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,Z4905,Z164,Z164⟩,⟨(R u28 Z1290 28),Z5377,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u46 Z2299 46),Z5788,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3589,Z7708,Z3589,Z3589⟩⟩,⟨⟨(R Z519 u15 15),(R Z4981 u96 96),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1566,Z5482,Z1566,Z1566⟩,⟨(R u121 Z2547 121),Z6764,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3837⟩,⟨⟨Z877,(R Z5075 u96 96),Z877,Z877⟩,⟨Z1831,(R Z5606 u96 96),Z1831,Z1831⟩,⟨Z2825,Z6939,Z2825,Z2825⟩,(R (R Z4776 u12 12) u76 76)⟩,⟨⟨Z1046,(R Z5222 u96 96),Z1046,Z1046⟩,⟨(R u121 Z2126 121),(R Z5699 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7458,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,(R (R (R Z4841 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨Z291,Z4922,Z291,Z291⟩,⟨Z1358,Z5403,Z1358,Z1358⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5818,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3647,Z7790,Z3647,Z3647⟩⟩,⟨⟨Z654,(R Z4998 u100 100),Z654,Z654⟩,⟨(R u65 Z1689 65),Z5506,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z6811,Z2632,Z2632⟩,Z3884⟩,⟨⟨Z912,(R Z5117 u96 96),Z912,Z912⟩,⟨Z1924,(R Z5626 u96 96),Z1924,Z1924⟩,⟨(R (R Z2876 u87 87) u103 103),Z7033,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,(R (R Z4792 u12 12) u76 76)⟩,⟨⟨Z1103,Z5267,Z1103,Z1103⟩,⟨(R (R Z2188 u110 110) u122 122),Z5717,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3326,Z7505,Z3326,Z3326⟩,(R (R Z4857 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4877 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1193,Z5320,Z1193,Z1193⟩,⟨Z2238,Z5756,Z2238,Z2238⟩,⟨Z3427,Z7580,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z415 65),Z4948,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1405 28),(R Z5442 u96 96),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u79 Z2446 79),Z5849,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3754⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5020,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1756,Z5549,Z1756,Z1756⟩,⟨Z2665,Z6864,Z2665,Z2665⟩,(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R Z967 u67 67),Z5155,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u7 Z1996 7),(R Z5654 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),Z7207,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4812 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4893 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1248 57),(R Z5350 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2269,Z5776,Z2269,Z2269⟩,⟨Z3528,Z7652,Z3528,Z3528⟩⟩,⟨⟨Z485,Z4965,Z485,Z485⟩,⟨(R Z1499 u125 125),Z5469,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2505 u128 128),Z6719,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3806⟩,⟨⟨(R u65 Z843 65),Z5045,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R Z5591 u96 96) u100 100),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u116 (R Z2718 u100 100) 116),Z6896,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩,(R (R Z4763 u12 12) u76 76)⟩,⟨⟨(R u116 Z1003 116),Z5198,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2083,(R Z5679 u100 100),Z2083,Z2083⟩,⟨(R u121 Z3047 121),Z7362,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R (R Z4829 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),Z4910,(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u94 Z1319 94),Z5381,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2339,Z5794,Z2339,Z2339⟩,⟨Z3596,Z7769,Z3596,Z3596⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4985 u96 96),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u79 Z1595 79),Z5488,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2556,Z6788,Z2556,Z2556⟩,Z3858⟩,⟨⟨Z885,Z5088,Z885,Z885⟩,⟨(R Z1842 u52 52),(R Z5610 u96 96),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2830,Z6983,Z2830,Z2830⟩,(R (R Z4780 u12 12) u76 76)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5237 u96 96),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u46 Z2141 46),(R Z5704 u100 100),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7467,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R (R Z4845 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4926,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1381,(R Z5419 u100 100),Z1381,Z1381⟩,⟨Z2401,Z5822,Z2401,Z2401⟩,⟨Z3658,Z7799,Z3658,Z3658⟩⟩,⟨⟨(R u46 Z667 46),Z5003,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u65 Z1698 65),(R Z5511 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2638 u52 52),Z6830,(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨Z916,(R Z5125 u96 96),Z916,Z916⟩,⟨Z1931,(R Z5633 u96 96),Z1931,Z1931⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7061,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4796 u12 12) u76 76)⟩,⟨⟨(R u94 Z1110 94),Z5271,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2198,Z5729,Z2198,Z2198⟩,⟨Z3351,Z7514,Z3351,Z3351⟩,(R (R Z4861 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27558 ok27558)
