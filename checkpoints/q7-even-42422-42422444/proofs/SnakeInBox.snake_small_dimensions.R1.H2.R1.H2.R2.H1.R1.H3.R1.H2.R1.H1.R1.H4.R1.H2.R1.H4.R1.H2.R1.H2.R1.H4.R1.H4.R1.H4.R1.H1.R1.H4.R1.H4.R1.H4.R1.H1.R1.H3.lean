import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def s24369 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 810733703289798684) (lf 286725) (lf 286725)) (node (lf 1062952877763674276) (lf 1117021358905032810) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16711950549) (lf 720657307461222420) (lf 16711950549) (lf 16711950549)) (lf 3359031)) (node (node (lf 106505) (lf 8412697176895033917484) (lf 106505) (lf 106505)) (node (lf 12416639157) (lf 1130514567479771162) (lf 12416639157) (lf 12416639157)) (node (lf 15772459235) (lf 7010528444612839030810) (lf 15772459235) (lf 15772459235)) (lf 3391859)) (node (node (lf 10330320810210796666888) (lf 8486421108292781178934) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11953940561512599404548) (lf 7674476113383164837896) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943823) (lf 909828284765110320) (lf 16040943823) (lf 16040943823)) (lf 918834388870463542)) (node (node (lf 15235063971) (lf 1035940072937799756) (lf 15235063971) (lf 15235063971)) (node (lf 8707800064226900869260) (lf 675616916899020812) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007261) (lf 7822194189957278826520))) (node (node (node (lf 1597603) (lf 9150539909450900865052) (lf 1597603) (lf 1597603)) (node (lf 3959840787) (lf 1130512367248523272) (lf 3959840787) (lf 3959840787)) (node (lf 1558295504352788506) (lf 909808493555744788) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293511)) (node (node (lf 14161191059) (lf 8264961099116549947444) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629418) (lf 1130507971215212582) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1099008066820260004) (lf 7453340377673756033056) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3441023)) (node (node (lf 50031738724379) (lf 8634085132875273601078) (lf 50031738724379) (lf 50031738724379)) (node (lf 1468229559387742274) (lf 7453205256490795139080) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1666396739890462770) (lf 999900279326097464) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1053944576446644282)) (node (node (lf 12148056197) (lf 9150611997831264501844) (lf 12148056197) (lf 12148056197)) (node (lf 15101206735) (lf 6272631652368769122316) (lf 15101206735) (lf 15101206735)) (lf 3318163) (lf 8633913979596758794264))) (node (node (node (lf 13221798021) (lf 7822230229749414133804) (lf 13221798021) (lf 13221798021)) (node (lf 1387139475112755220) (lf 1130507969470382092) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14832804045) (lf 6789095455934860443670) (lf 14832804045) (lf 14832804045)) (lf 3539285)) (node (node (lf 117108525703317) (lf 9150539922645040398388) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548461) (lf 138001997414448) (lf 1548461) (lf 1548461)) (node (lf 1108016365720617126) (lf 909817289648767012) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 819740903416971292)) (node (node (lf 18143888187405) (lf 9150548933142830039098) (lf 18143888187405) (lf 18143888187405)) (node (lf 1712265) (lf 7305739390291907379208) (lf 1712265) (lf 1712265)) (lf 2040053) (lf 117657073336406)) (node (node (lf 12416508069) (lf 9150621006130030886998) (lf 12416508069) (lf 12416508069)) (node (lf 14430134467) (lf 999876089398820876) (lf 14430134467) (lf 14430134467)) (lf 3473689) (lf 963853891597418520))) (node (node (node (lf 5167751181) (lf 8633913990591875072044) (lf 5167751181) (lf 5167751181)) (node (lf 105015642742935) (lf 137998776008726) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610177982670) (lf 7674755344256643710998) (lf 122610177982670) (lf 122610177982670)) (lf 3457381)) (node (node (lf 118209782145171) (lf 1026919679543509044) (lf 118209782145171) (lf 118209782145171)) (node (lf 104466222612640) (lf 1130517868967493702) (lf 104466222612640) (lf 104466222612640)) (node (lf 9224444023324234301610) (lf 7453376409769309945894) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 981879286095626284)) (node (node (lf 8117414157133615939732) (lf 8265105227498765598796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8634058124478159274122) (lf 6272559594774731063308) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16712130775) (lf 1117021359777448042)) (node (node (lf 129205167055019) (lf 8634103170363527299168) (lf 129205167055019) (lf 129205167055019)) (node (lf 12618104422856248672278) (lf 6124994653782087483412) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309863) (lf 6641602571436743295004)))) (node (node (node (node (lf 1138821) (lf 8264961085922410414108) (lf 1138821) (lf 1138821)) (node (lf 11745452199) (lf 1130488177992351752) (lf 11745452199) (lf 11745452199)) (node (lf 16711852185) (lf 7674566191972782178324) (lf 16711852185) (lf 16711852185)) (lf 3359035)) (node (node (lf 270345) (lf 8634085127377715462188) (lf 270345) (lf 270345)) (node (lf 16711622839) (lf 1130534358689366042) (lf 16711622839) (lf 16711622839)) (node (lf 15504007363) (lf 7453313352777456877594) (lf 15504007363) (lf 15504007363)) (lf 3539315)) (node (node (lf 101715094462613) (lf 8043735279319965663286) (lf 101715094462613) (lf 101715094462613)) (node (lf 14295867589) (lf 7453151213295266594824) (lf 14295867589) (lf 14295867589)) (node (lf 1076488969238724782) (lf 909835981346619440) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1035927979182309430)) (node (node (lf 8338730055520019054755) (lf 8043744303011894837332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027448523) (lf 6272586616372495335436) (lf 14027448523) (lf 14027448523)) (lf 1810621) (lf 8264952076524132401176))) (node (node (node (lf 4630585349) (lf 8634085118581622439964) (lf 4630585349) (lf 4630585349)) (node (lf 12148170899) (lf 1103503963624030216) (lf 12148170899) (lf 12148170899)) (node (lf 9224371956933029675210) (lf 828743702276407316) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293515)) (node (node (lf 12013756563) (lf 819754096684089396) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559987) (lf 138000118186026) (lf 105016045559987) (lf 105016045559987)) (node (lf 1892455) (lf 7674755349754201849888) (lf 1892455) (lf 1892455)) (lf 819738704393715736)) (node (node (lf 120407060603027) (lf 1026920779055136822) (lf 120407060603027) (lf 120407060603027)) (node (lf 15503909063) (lf 8191093033839028895752) (lf 15503909063) (lf 15503909063)) (node (lf 2007251) (lf 7453376422963449479230) (lf 2007251) (lf 2007251)) (lf 963882479772155980)) (node (node (lf 1368103) (lf 9150639019429028773972) (lf 1368103) (lf 1368103)) (node (lf 1712333) (lf 8191093036038052151308) (lf 1712333) (lf 1712333)) (lf 3383707) (lf 9150503878454858579992))) (node (node (node (lf 1368199) (lf 9150395803058917769260) (lf 1368199) (lf 1368199)) (node (lf 9002857884217955877012) (lf 1130517865075179532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826911) (lf 6272613643467817746454) (lf 1826911) (lf 1826911)) (lf 3359067)) (node (node (lf 117110136348821) (lf 9150548929844295155764) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992669) (lf 134705073340464) (lf 12684992669) (lf 12684992669)) (node (lf 197920146923622) (lf 7674728330355460833316) (lf 197920146923622) (lf 197920146923622)) (lf 963856091493089308)) (node (node (lf 1279039888305586188) (lf 1008908579568877626) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1486237360156401730) (lf 8781505937789120135176) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 2023543) (lf 1026943869671735392)) (node (node (lf 12349391012) (lf 1117010363788755030) (lf 12349391012) (lf 12349391012)) (node (lf 186922681647172) (lf 8191183108030599725068) (lf 186922681647172) (lf 186922681647172)) (lf 3277083) (lf 8412724187497681911832))) (node (node (node (lf 112711552966797) (lf 8043699245025388494892) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651925158) (lf 134700241584150) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321425) (lf 6051252716781923729434) (lf 15101321425) (lf 15101321425)) (lf 3260777)) (node (node (lf 963870386017198214) (lf 1053941277307781172) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4765294659) (lf 1130525565817438282) (lf 4765294659) (lf 4765294659)) (node (lf 15906726093) (lf 909820588183650346) (lf 15906726093) (lf 15906726093)) (lf 1116987274916986924)) (node (node (lf 1318945) (lf 8265123241897275113548) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 7231790286609372577804) (lf 42336231399437) (lf 42336231399437)) (lf 16577650871) (lf 136348771008632)) (node (node (lf 8633913990596238000266) (lf 1035951068054077536) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 118211661586583) (lf 7674521155976508391444) (lf 118211661586583) (lf 118211661586583)) (lf 3244331) (lf 7895981168451274506268)))) (node (node (node (node (lf 1204359) (lf 8265060165114212745244) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 1130496974085505032) (lf 16040452263) (lf 16040452263)) (node (lf 2039961) (lf 6272640663966070390804) (lf 2039961) (lf 2039961)) (lf 3244351)) (node (node (lf 663585) (lf 9150611975841031946284) (lf 663585) (lf 663585)) (node (lf 16711622837) (lf 1130496975964553252) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 7453367395972985421850) (lf 1876069) (lf 1876069)) (lf 3449251)) (node (node (lf 12416393367) (lf 8265105215404137693238) (lf 12416393367) (lf 12416393367)) (node (lf 15369543813) (lf 7231799291609604079624) (lf 15369543813) (lf 15369543813)) (node (lf 1949904) (lf 7453340390867895566392) (lf 1949904) (lf 1949904)) (lf 100064887291958)) (node (node (lf 10773348923200854310916) (lf 8265123246295321624660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14966972619) (lf 7453178237092054122508) (lf 14966972619) (lf 14966972619)) (lf 8523604031) (lf 9150395792063801491480))) (node (node (node (lf 9463472261) (lf 1026906485403975708) (lf 9463472261) (lf 9463472261)) (node (lf 12550824099) (lf 1130485979237498892) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956382669815962) (lf 882786897804951572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490125)) (node (node (lf 46731190542357) (lf 837768495193604148) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150619963546) (lf 1130514568553513002) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731273252903) (lf 8191102056431446442020) (lf 57731273252903) (lf 57731273252903)) (lf 981868290979348504)) (node (node (lf 981870491076804746) (lf 1053942376819408950) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14027382981) (lf 7453232278088559411208) (lf 14027382981) (lf 14027382981)) (node (lf 2023635) (lf 7674755370644922777670) (lf 2023635) (lf 2023635)) (lf 1053954472319729740)) (node (node (lf 1324114369164140578) (lf 9150566962934502342742) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 5839167571) (lf 765688905688498188) (lf 5839167571) (lf 5839167571)) (lf 3178773) (lf 8412670144302153367576))) (node (node (node (lf 1122437) (lf 8043600165833586163756) (lf 1122437) (lf 1122437)) (node (lf 34638441930775) (lf 1130488178797658132) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825364451415) (lf 8191120063133374562326) (lf 69825364451415) (lf 69825364451415)) (lf 3490139)) (node (node (lf 7822230218758660702340) (lf 9150566944242804670516) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819325111) (lf 138004682096688) (lf 12819325111) (lf 12819325111)) (node (lf 1630363545429098538) (lf 7453250308979743342630) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1053928084040663068)) (node (node (lf 86322065875085) (lf 9150620990736868098106) (lf 86322065875085) (lf 86322065875085)) (node (lf 129206375243971) (lf 7453376393276635529224) (lf 129206375243971) (lf 129206375243971)) (lf 8121147447) (lf 123154363039840)) (node (node (lf 1400875) (lf 9150612001129799385178) (lf 1400875) (lf 1400875)) (node (lf 14832804037) (lf 7453367388276404027404) (lf 14832804037) (lf 14832804037)) (lf 3440925) (lf 1008889887871205400))) (node (node (node (lf 918828892453707914) (lf 918828890439909420) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9076653868811560468630) (lf 1130496975293464602) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890896033) (lf 7453205266386399789082) (lf 123709890896033) (lf 123709890896033)) (lf 3441003)) (node (node (lf 13745439023113) (lf 8264979114614571089974) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161584323) (lf 5534653800828964536328) (lf 14161584323) (lf 14161584323)) (node (lf 1941677) (lf 828755796904312874) (lf 1941677) (lf 1941677)) (lf 918833289358835764)) (node (node (lf 15100813465) (lf 8486511192379956658252) (lf 15100813465) (lf 15100813465)) (node (lf 1495237412451287052) (lf 8191020978444014092300) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 136905708437688) (lf 8412417942723020161048)) (node (node (lf 26941055131661) (lf 9150621013826612281444) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711868629) (lf 6272586620770541846548) (lf 16711868629) (lf 16711868629)) (lf 3522861) (lf 774704906270769180)))) (node (node (node (node (lf 1335435) (lf 8265096193911231774748) (lf 1335435) (lf 1335435)) (node (lf 3691421747) (lf 1103486371437723656) (lf 3691421747) (lf 3691421747)) (node (lf 50033349713947) (lf 765693303735009300) (lf 50033349713947) (lf 50033349713947)) (lf 3162439)) (node (node (lf 1812111379) (lf 9150638997438796218412) (lf 1812111379) (lf 1812111379)) (node (lf 2039993) (lf 1130514568150859812) (lf 2039993) (lf 2039993)) (node (lf 1603338648727339044) (lf 7231862355198526914592) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3219847)) (node (node (lf 12416393365) (lf 8634058111277509328950) (lf 12416393365) (lf 12416393365)) (node (lf 1630279) (lf 6272586614173472079880) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 8781541992974418231352) (lf 974899) (lf 974899)) (lf 981886982408585274)) (node (node (lf 125905692565667) (lf 8486511196778003169364) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712209) (lf 7010483400919983849484) (lf 1712209) (lf 1712209)) (lf 1040481) (lf 8412535036313332006936))) (node (node (node (lf 11074117765) (lf 1053928083168247836) (lf 11074117765) (lf 11074117765)) (node (lf 1387139475112869924) (lf 1130496974353940492) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14832853149) (lf 909808495569223700) (lf 14832853149) (lf 14832853149)) (lf 3391829)) (node (node (lf 99516071190675) (lf 918833288486420532) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685107381) (lf 134702925594672) (lf 12685107381) (lf 12685107381)) (node (lf 1108016365720846534) (lf 765702103586127908) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1116976279800709144)) (node (node (lf 1286173) (lf 8265096210403906191418) (lf 1286173) (lf 1286173)) (node (lf 1630345) (lf 7010528434717234380808) (lf 1630345) (lf 1630345)) (lf 1859795) (lf 1117009265149542484)) (node (node (lf 15503581351) (lf 9150593984532266614870) (lf 15503581351) (lf 15503581351)) (node (lf 14698586323) (lf 7674611223571009454092) (lf 14698586323) (lf 14698586323)) (lf 3293463) (lf 954846692342661144))) (node (node (node (lf 1400971) (lf 9150404810258172526636) (lf 1400971) (lf 1400971)) (node (lf 93696104730989123407855638) (lf 1130507970007253012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008928926708973774) (lf 7453367393773962166294) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3514795)) (node (node (lf 47832447000599) (lf 8634085131775761973300) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819341473) (lf 1130511271360757822) (lf 12819341473) (lf 12819341473)) (node (lf 131407411962059) (lf 8781478932684030279718) (lf 131407411962059) (lf 131407411962059)) (lf 819749699509993516)) (node (node (lf 121506840682637) (lf 1116994970625966138) (lf 121506840682637) (lf 121506840682637)) (node (lf 8043708269824413548682) (lf 8191264170624869285896) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7986798679) (lf 125353654730852)) (node (node (lf 1342130966965346338) (lf 9150639022727563657306) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1761367) (lf 909804097522712588) (lf 1761367) (lf 1761367)) (lf 3162407) (lf 1035911485635477528))) (node (node (node (lf 1433735) (lf 8265105209906579554348) (lf 1433735) (lf 1433735)) (node (lf 66524279136281) (lf 1130507970409906202) (lf 66524279136281) (lf 66524279136281)) (node (lf 6913040483) (lf 6272640667264605274138) (lf 6913040483) (lf 6913040483)) (lf 3285391)) (node (node (lf 31337759301641) (lf 7822338321638029361206) (lf 31337759301641) (lf 31337759301641)) (node (lf 15235375299) (lf 6272523563778688778248) (lf 15235375299) (lf 15235375299)) (node (lf 1957999) (lf 7453376411968333201450) (lf 1957999) (lf 1957999)) (lf 1026919680415924276)) (node (node (lf 2886000675) (lf 8486529206778466173004) (lf 2886000675) (lf 2886000675)) (node (lf 121510062301325) (lf 6789077436038792790028) (lf 121510062301325) (lf 121510062301325)) (lf 2056429) (lf 702645113209454616)) (node (node (lf 1351104630041640972) (lf 1117018060370149476) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 2040023) (lf 7453178241490100633620) (lf 2040023) (lf 2040023)) (lf 3424565) (lf 8264952078723155656732))))) (node (node (node (node (node (lf 548899) (lf 7527091322972686172188) (lf 548899) (lf 548899)) (node (lf 1062944631225090188) (lf 1130480481410842632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101239449) (lf 7010483405318030360596) (lf 15101239449) (lf 15101239449)) (lf 3408183)) (node (node (lf 270349) (lf 9150566939844758159404) (lf 270349) (lf 270349)) (node (lf 101717107974297) (lf 1130517866014703642) (lf 101717107974297) (lf 101717107974297)) (node (lf 15369789635) (lf 8191120065332397817882) (lf 15369789635) (lf 15369789635)) (lf 3424627)) (node (node (lf 10330428900450345598996) (lf 8633995060882726027318) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 14295802051) (lf 8190984947447971807240) (lf 14295802051) (lf 14295802051)) (node (lf 16040943791) (lf 101162049536048) (lf 16040943791) (lf 16040943791)) (lf 981884783653765174)) (node (node (lf 11476983971) (lf 9150639015030982262860) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898132620) (lf 5903651734897633214476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007229) (lf 8633850929201975492632))) (node (node (node (lf 7158066364012550996100) (lf 954848891365916700) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282405043) (lf 1103492968507588616) (lf 12282405043) (lf 12282405043)) (node (lf 121510733373595) (lf 7305739396888977145876) (lf 121510733373595) (lf 121510733373595)) (lf 3342663)) (node (node (lf 10403111059) (lf 8412535051706494795828) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629402) (lf 1103492970520854566) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1099004218327990436) (lf 7453367399271520305184) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 702645114081869848)) (node (node (lf 1270046982634954770) (lf 9150593966940080570422) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 14430036163) (lf 6272631650169745866760) (lf 14430036163) (lf 14430036163)) (node (lf 2023669) (lf 8781650079365475319864) (lf 2023669) (lf 2023669)) (lf 1053944576715079738)) (node (node (lf 15369412773) (lf 1026937271729553492) (lf 15369412773) (lf 15369412773)) (node (lf 1712335) (lf 6789140486433576091660) (lf 1712335) (lf 1712335)) (lf 3416479) (lf 9150422813661565763608))) (node (node (node (lf 7231862348606289805445) (lf 8264952087519248678956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517816152213) (lf 1130511268005314572) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832803997) (lf 7453178242589612261398) (lf 14832803997) (lf 14832803997)) (lf 3359063)) (node (node (lf 99516071190661) (lf 954862085505450036) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548445) (lf 134703730999344) (lf 1548445) (lf 1548445)) (node (lf 9076870067985174806694) (lf 90166933192740) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 837755301926486044)) (node (node (lf 1279039888305635348) (lf 9150566947541339553850) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 114362498449544) (lf 7453313342881852227592) (lf 114362498449544) (lf 114362498449544)) (lf 2007269) (lf 1008926172627337306)) (node (node (lf 11208532105) (lf 1035945570495938646) (lf 11208532105) (lf 11208532105)) (node (lf 14430134419) (lf 76972793659404) (lf 14430134419) (lf 14430134419)) (lf 3522841) (lf 8265123213309972791320))) (node (node (node (lf 42334217805837) (lf 9150422824656682041388) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505322663) (lf 1130507970141470742) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 8191264178321450680342) (lf 1843297) (lf 1843297)) (lf 3506533)) (node (node (lf 819738705199775878) (lf 9150620987438333214772) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12752224416) (lf 134703462809670) (lf 12752224416) (lf 12752224416)) (node (lf 9224435015574619766954) (lf 7674755353052736733222) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 1008900883859898412)) (node (node (lf 8117414157133615939724) (lf 8412679180088710447180) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1679437) (lf 666609713886167052) (lf 1679437) (lf 1679437)) (lf 16712130743) (lf 128651921178730)) (node (node (lf 6862972516324592599178) (lf 9150612004428334268512) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12618104419007622332438) (lf 6272568606372032331796) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3326247) (lf 6715389547731715719196)))) (node (node (node (node (lf 1204357) (lf 9150404801462079504412) (lf 1204357) (lf 1204357)) (node (lf 12819226795) (lf 1130491476527284232) (lf 12819226795) (lf 12819226795)) (node (lf 2040033) (lf 6272631656766815633428) (lf 2040033) (lf 2040033)) (lf 3440955)) (node (node (lf 401417) (lf 9150593961442522431532) (lf 401417) (lf 401417)) (node (lf 12416639129) (lf 134700912214048) (lf 12416639129) (lf 12416639129)) (node (lf 15504007331) (lf 7674674281662374150170) (lf 15504007331) (lf 15504007331)) (lf 3252619)) (node (node (lf 88520954929289) (lf 8265096208204882935862) (lf 88520954929289) (lf 88520954929289)) (node (lf 15369609413) (lf 5682272789415183171592) (lf 15369609413) (lf 15369609413)) (node (lf 15973843152) (lf 936859778536783920) (lf 15973843152) (lf 15973843152)) (lf 1053942377423388726)) (node (node (lf 1351717) (lf 8265105231896812109908) (lf 1351717) (lf 1351717)) (node (lf 14966989007) (lf 693631311650439180) (lf 14966989007) (lf 14966989007)) (lf 1126034063100707004) (lf 8412526029114077249560))) (node (node (node (lf 2483200005) (lf 9150593952646429409308) (lf 2483200005) (lf 2483200005)) (node (lf 12550856883) (lf 1130525561388253192) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675162) (lf 7453340371076686266388) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3375437)) (node (node (lf 14161240211) (lf 8264979113515059462196) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 1130504672948715562) (lf 105015911276699) (lf 105015911276699)) (node (lf 57731273482311) (lf 909815092638990368) (lf 57731273482311) (lf 57731273482311)) (lf 837753102903230488)) (node (node (lf 120409073885339) (lf 9150620988537844842550) (lf 120409073885339) (lf 120409073885339)) (node (lf 127008023044291) (lf 6272640657369000624136) (lf 127008023044291) (lf 127008023044291)) (node (lf 2007219) (lf 7674755366246876266558) (lf 2007219) (lf 2007219)) (lf 1008918476045942860)) (node (node (lf 161631833481250) (lf 1053958869493825620) (lf 161631833481250) (lf 161631833481250)) (node (lf 15101206733) (lf 738667311682322444) (lf 15101206733) (lf 15101206733)) (lf 3178761) (lf 918817895323631640))) (node (node (node (lf 1630343) (lf 810742499382820908) (lf 1630343) (lf 1630343)) (node (lf 9002857885867424645268) (lf 1103503963892465676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332690034775) (lf 8191093041535610290198) (lf 53332690034775) (lf 53332690034775)) (lf 3391835)) (node (node (lf 6641530511650192507012) (lf 963869284760207412) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564735) (lf 138003608223792) (lf 1564735) (lf 1564735)) (node (lf 1925227) (lf 7674755351953225105444) (lf 1925227) (lf 1925227)) (lf 981870490002604060)) (node (node (lf 88521223397525) (lf 8634103149472806371386) (lf 88521223397525) (lf 88521223397525)) (node (lf 1486246156249423938) (lf 7305793433487435923464) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 8523817079) (lf 1053965467436007520)) (node (node (lf 11141415048) (lf 8412724223781565628506) (lf 11141415048) (lf 11141415048)) (node (lf 186922681647124) (lf 828739304229896204) (lf 186922681647124) (lf 186922681647124)) (lf 3293467) (lf 8486511163792654336024))) (node (node (node (lf 774704907278172292) (lf 8265060173910305767468) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076653869361651925142) (lf 1130491477735243802) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321377) (lf 6272613645666841002010) (lf 15101321377) (lf 15101321377)) (lf 3309929)) (node (node (lf 963870385950048390) (lf 1116991672091082804) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5033730115) (lf 1130525566220091472) (lf 5033730115) (lf 5033730115)) (node (lf 15906726061) (lf 93465468076074) (lf 15906726061) (lf 15906726061)) (lf 94567329153068)) (node (node (lf 53328528777241) (lf 9150566957436944203852) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535388872717) (lf 7305577262904345001996) (lf 44535388872717) (lf 44535388872717)) (lf 2039929) (lf 6346382606463792283672)) (node (node (lf 8633913991695749628042) (lf 9150639026026098540640) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076798001593970114710) (lf 675621314945531924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260715) (lf 8264916049926136627228)))) (node (node (node (node (lf 1335431) (lf 9150503880653881835548) (lf 1335431) (lf 1335431)) (node (lf 16040583343) (lf 137997836484616) (lf 16040583343) (lf 16040583343)) (node (lf 1117015867253227672) (lf 7453232284685629177876) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3350935)) (node (node (lf 663601) (lf 1026915281496997932) (lf 663601) (lf 663601)) (node (lf 12416622745) (lf 137999715532836) (lf 12416622745) (lf 12416622745)) (node (lf 57731139264581) (lf 7453376403172240179226) (lf 57731139264581) (lf 57731139264581)) (lf 3473785)) (node (node (lf 88520954912905) (lf 9150548930943806783542) (lf 88520954912905) (lf 88520954912905)) (node (lf 125908377247941) (lf 7453160220494521352200) (lf 125908377247941) (lf 125908377247941)) (node (lf 1933520) (lf 8191210153817619808312) (lf 1933520) (lf 1933520)) (lf 918836587893719098)) (node (node (lf 11611185315) (lf 9150566961834990714964) (lf 11611185315) (lf 11611185315)) (node (lf 16040714443) (lf 693631315408535564) (lf 16040714443) (lf 16040714443)) (lf 69826438225983) (lf 810731504266543128))) (node (node (node (lf 10000343173) (lf 9150620974244193681436) (lf 10000343173) (lf 10000343173)) (node (lf 12550824083) (lf 1130488178260787212) (lf 12550824083) (lf 12550824083)) (node (lf 15101305051) (lf 7674737328758622568468) (lf 15101305051) (lf 15101305051)) (lf 3539277)) (node (node (lf 46732801155093) (lf 8265060178308352278580) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224218816401005428890) (lf 1130517867088445482) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 61029808136231) (lf 765702099828031524) (lf 61029808136231) (lf 61029808136231)) (lf 1008889888743620632)) (node (node (lf 981886983818403978) (lf 1116992771602710582) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1630405) (lf 8191102041038283653128) (lf 1630405) (lf 1630405)) (node (lf 2023603) (lf 8781560015069509140550) (lf 2023603) (lf 2023603)) (lf 1117004867103031372)) (node (node (lf 12282290339) (lf 981902374967394390) (lf 12282290339) (lf 12282290339)) (node (lf 6107603027) (lf 6789167508031340363788) (lf 6107603027) (lf 6107603027)) (lf 3195157) (lf 8486457120597125791768))) (node (node (node (lf 1253513) (lf 8264961094718503436332) (lf 1253513) (lf 1253513)) (node (lf 31339772698647) (lf 1103475377126588436) (lf 31339772698647) (lf 31339772698647)) (node (lf 123710025195735) (lf 909809593067372566) (lf 123710025195735) (lf 123710025195735)) (lf 3539291)) (node (node (lf 7822230220957683957892) (lf 981883683269722164) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819325103) (lf 1130507972423172152) (lf 12819325103) (lf 12819325103)) (node (lf 1630363545428901930) (lf 909818389160394790) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1116978478823964700)) (node (node (lf 88521223348365) (lf 1035930177333149754) (lf 88521223348365) (lf 88521223348365)) (node (lf 129207314784459) (lf 8191246156226359771144) (lf 129207314784459) (lf 129207314784459)) (lf 8523800679) (lf 123154631475296)) (node (node (lf 58827831877675) (lf 1026940570264436826) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832803989) (lf 7453376395475658784780) (lf 14832803989) (lf 14832803989)) (lf 3490077) (lf 9150611964845915668504))) (node (node (node (lf 7527046286980775231620) (lf 8265096202707324796972) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515577) (lf 134700509560858) (lf 1515577) (lf 1515577)) (node (lf 15101206689) (lf 6272631660065350516762) (lf 15101206689) (lf 15101206689)) (lf 3457387)) (node (node (lf 31337759301653) (lf 8633913996089433210934) (lf 31337759301653) (lf 31337759301653)) (node (lf 15235326147) (lf 5682227753418909384712) (lf 15235326147) (lf 15235326147)) (node (lf 15906676941) (lf 7453340383171314171946) (lf 15906676941) (lf 15906676941)) (lf 954862086377865268)) (node (node (lf 123156108116120) (lf 8634085144969901506636) (lf 123156108116120) (lf 123156108116120)) (node (lf 114912724082829) (lf 666609717644263436) (lf 114912724082829) (lf 114912724082829)) (lf 2056427) (lf 8486204919017992585240)) (node (node (lf 24741897609229) (lf 1035953267077333092) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843415) (lf 693635709696950292) (lf 1843415) (lf 1843415)) (lf 3178801) (lf 6715425576528734748700)))) (node (node (node (node (lf 1597579) (lf 8412670146501176623132) (lf 1597579) (lf 1597579)) (node (lf 3959857203) (lf 1130507969201946632) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275530) (lf 7010528441314304147476) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211591)) (node (node (lf 1812127763) (lf 1053936879261270060) (lf 1812127763) (lf 1812127763)) (node (lf 16711622809) (lf 1103503965503078436) (lf 16711622809) (lf 16711622809)) (node (lf 1603336999258325028) (lf 7453232291282698944544) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3416479)) (node (node (lf 10805780617) (lf 9150566945342316298294) (lf 10805780617) (lf 10805780617)) (node (lf 179226167271490) (lf 7305604282303086018568) (lf 179226167271490) (lf 179226167271490)) (node (lf 811091) (lf 7674755362948341383224) (lf 811091) (lf 811091)) (lf 981886982677020730)) (node (node (lf 12148121765) (lf 8634085149367948017748) (lf 12148121765) (lf 12148121765)) (node (lf 184724396580940) (lf 7231844329804901122060) (lf 184724396580940) (lf 184724396580940)) (lf 991329) (lf 9150404799263056248856))) (node (node (node (lf 13221601413) (lf 1116978477951549468) (lf 13221601413) (lf 13221601413)) (node (lf 1387139475112869908) (lf 134699570036748) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 15101305045) (lf 936830093333495828) (lf 15101305045) (lf 15101305045)) (lf 3424597)) (node (node (lf 99516339626131) (lf 8265096207105371308084) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685107373) (lf 138001460478000) (lf 12685107373) (lf 12685107373)) (node (lf 1108016365720846502) (lf 8781415881189735350308) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 83572212875288)) (node (node (lf 18143888236565) (lf 9150539925943575281722) (lf 18143888236565) (lf 18143888236565)) (node (lf 1712325) (lf 7453250292487068925960) (lf 1712325) (lf 1712325)) (lf 1859763) (lf 116557561708628)) (node (node (lf 15503646887) (lf 1008923972731666518) (lf 15503646887) (lf 15503646887)) (node (lf 14295916739) (lf 765688909446594572) (lf 14295916739) (lf 14295916739)) (lf 3375385) (lf 8043744270026546003992))) (node (node (node (lf 1663115) (lf 819749698637578284) (lf 1663115) (lf 1663115)) (node (lf 105015777091735) (lf 1103492969312894996) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160269373654) (lf 7674728322658879438870) (lf 123160269373654) (lf 123160269373654)) (lf 3375461)) (node (node (lf 1252030384833749010) (lf 9150593965840568942644) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 12819308705) (lf 1130514569895690302) (lf 12819308705) (lf 12819308705)) (node (lf 131407411765419) (lf 7453340380972290916390) (lf 131407411765419) (lf 131407411765419)) (lf 837764098019508268)) (node (node (lf 121506572181645) (lf 8265096220299510841420) (lf 121506572181645) (lf 121506572181645)) (node (lf 8634004080183119200394) (lf 5534689831825006821388) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7986798647) (lf 1053968765970890854)) (node (node (lf 102816082665643) (lf 1053962168028708954) (lf 102816082665643) (lf 102816082665643)) (node (lf 65427317907527) (lf 8781559983183671934988) (lf 65427317907527) (lf 65427317907527)) (lf 3211559) (lf 9150638986443679940632))) (node (node (node (lf 1695879) (lf 9150548925446248644652) (lf 1695879) (lf 1695879)) (node (lf 66524279119897) (lf 1130511268944838682) (lf 66524279119897) (lf 66524279119897)) (node (lf 7181475939) (lf 7453232287984164061210) (lf 7181475939) (lf 7181475939)) (lf 3342703)) (node (node (lf 31337759285257) (lf 8043699250522946633782) (lf 31337759285257) (lf 31337759285257)) (node (lf 1613893) (lf 630578717843881992) (lf 1613893) (lf 1613893)) (node (lf 69826438324327) (lf 7674755355251759988778) (lf 69826438324327) (lf 69826438324327)) (lf 1116991672963498036)) (node (node (lf 11208532131) (lf 9150611993433217990732) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323533) (lf 7231799293808627335180) (lf 130306155323533) (lf 130306155323533)) (lf 2056413) (lf 6641602569237720039448)) (node (node (lf 103915460010125) (lf 9150639029324633423974) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761433) (lf 7674539170375017906196) (lf 1761433) (lf 1761433)) (lf 3473717) (lf 8412526031313100505116))))) (node (node (node (node (node (lf 1161964990027153412) (lf 7822239228152575868956) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1062952877763674252) (lf 1103463281693196296) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 2040021) (lf 7305631310497920057364) (lf 2040021) (lf 2040021)) (lf 3424567)) (node (node (lf 401421) (lf 981879285223211052) (lf 401421) (lf 401421)) (node (lf 1515703) (lf 1130525562596212762) (lf 1515703) (lf 1515703)) (node (lf 15369789603) (lf 909811792090628122) (lf 15369789603) (lf 15369789603)) (lf 3473779)) (node (node (lf 10330428900450345598984) (lf 9150503894947532996662) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 15369543875) (lf 7010429355525432049672) (lf 15369543875) (lf 15369543875)) (node (lf 16040911055) (lf 909831583300042800) (lf 16040911055) (lf 16040911055)) (lf 1008906381418037302)) (node (node (lf 12013887651) (lf 1053954471447314508) (lf 12013887651) (lf 12013887651)) (node (lf 8707854107422429315212) (lf 6051225687487578062860) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1941725) (lf 9150359763266782461976))) (node (node (node (lf 1089541) (lf 9150566931048665137180) (lf 1089541) (lf 1089541)) (node (lf 12550840499) (lf 1130514566271811592) (lf 12550840499) (lf 12550840499)) (node (lf 122610245001371) (lf 7453313349478921994260) (lf 122610245001371) (lf 122610245001371)) (lf 3195211)) (node (node (lf 12013723795) (lf 8633895980591412068404) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814563866) (lf 1130517866820010022) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9003074083391570215076) (lf 8191237162221244547104) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 774702708119928856)) (node (node (lf 1270064576834265106) (lf 1008906380545622070) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 15503777987) (lf 738665108900970504) (lf 15503777987) (lf 15503777987)) (node (lf 2056437) (lf 1071957873766760504) (lf 2056437) (lf 2056437)) (lf 1116994971498381370)) (node (node (lf 15369281669) (lf 9150621005030519259220) (lf 15369281669) (lf 15369281669)) (node (lf 15101206735) (lf 7010501415318493364236) (lf 15101206735) (lf 15101206735)) (lf 3449251) (lf 837753102030815256))) (node (node (node (lf 1122439) (lf 8412526040109193527340) (lf 1122439) (lf 1122439)) (node (lf 9002857885867424759972) (lf 1103492968776024076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832738461) (lf 8191048005539336503318) (lf 14832738461) (lf 14832738461)) (lf 3408215)) (node (node (lf 99516339626117) (lf 8043744285419708792884) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058221) (lf 138002265882672) (lf 12685058221) (lf 12685058221)) (node (lf 66527500755045) (lf 828752498369429540) (lf 66527500755045) (lf 66527500755045)) (lf 918820095219302428)) (node (node (lf 1279039888305635340) (lf 981886981804605498) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1663051) (lf 7305766411889671651336) (lf 1663051) (lf 1663051)) (lf 2007253) (lf 1117012563684425818)) (node (node (lf 12416508041) (lf 9150639020528540401750) (lf 12416508041) (lf 12416508041)) (node (lf 14698569923) (lf 7010591487311040937996) (lf 14698569923) (lf 14698569923)) (lf 3195163) (lf 9150566928849641881624))) (node (node (node (lf 9887797121271134789636) (lf 837764097147093036) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 135802505322647) (lf 1103492969447112726) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510223393) (lf 909809595080851478) (lf 6510223393) (lf 6510223393)) (lf 3539301)) (node (node (lf 963853893275631750) (lf 1035926878798266420) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12752191648) (lf 1103496271471706186) (lf 12752191648) (lf 12752191648)) (node (lf 1941739) (lf 8781559997477323096102) (lf 1941739) (lf 1941739)) (lf 1035922481624170540)) (node (node (lf 8117414155484147122316) (lf 9150548943038434689100) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535388921925) (lf 6789068428839538032652) (lf 44535388921925) (lf 44535388921925)) (lf 16577781975) (lf 128652189614186)) (node (node (lf 8633859947400709554314) (lf 1026943868799320160) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14967038103) (lf 7010438369321756573716) (lf 14967038103) (lf 14967038103)) (lf 3162411) (lf 7527046286976412385308)))) (node (node (node (node (lf 1335429) (lf 819740902544556060) (lf 1335429) (lf 1335429)) (node (lf 16040452267) (lf 1130493675550572552) (lf 16040452267) (lf 16040452267)) (node (lf 1843353) (lf 7010501419716539875348) (lf 1843353) (lf 1843353)) (lf 3473723)) (node (node (lf 663561) (lf 1008900882987483180) (lf 663561) (lf 663561)) (node (lf 1515701) (lf 137999447097376) (lf 1515701) (lf 1515701)) (node (lf 15772442819) (lf 8191183115727181119514) (lf 15772442819) (lf 15772442819)) (lf 3375481)) (node (node (lf 101715631349911) (lf 9150539923744552026166) (lf 101715631349911) (lf 101715631349911)) (node (lf 15369674949) (lf 6051207670890045292552) (lf 15369674949) (lf 15369674949)) (node (lf 1949932) (lf 111057654333488) (lf 1949932) (lf 1949932)) (lf 1053942377691824182)) (node (node (lf 55528894341157) (lf 9150548947436481200212) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040730831) (lf 6789095450437302304780) (lf 16040730831) (lf 16040730831)) (lf 8523735135) (lf 8486313005409049673752))) (node (node (node (lf 4630683653) (lf 1008892086894460956) (lf 4630683653) (lf 4630683653)) (node (lf 12282388643) (lf 134699302060040) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029609626) (lf 7674701299961603538964) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440973)) (node (node (lf 1220629) (lf 8633913994989921583156) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 1130507971483648042) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 61029942616135) (lf 8781559994178788212768) (lf 61029942616135) (lf 61029942616135)) (lf 918817896196046872)) (node (node (lf 120409073868947) (lf 1035927978309894198) (lf 120409073868947) (lf 120409073868947)) (node (lf 127008023109831) (lf 7010510420318724866056) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056439) (lf 8191264200311683235902) (lf 2056439) (lf 2056439)) (lf 1026932874555457612)) (node (node (lf 161635054706722) (lf 1117009264277127252) (lf 161635054706722) (lf 161635054706722)) (node (lf 1843409) (lf 6272640659568023879692) (lf 1843409) (lf 1843409)) (lf 3293449) (lf 8043735262827291246616))) (node (node (node (lf 1122313) (lf 7527091331768779194412) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 1130525561656688652) (lf 1499191) (lf 1499191)) (node (lf 69825498701915) (lf 765694403246637078) (lf 69825498701915) (lf 69825498701915)) (lf 3440987)) (node (node (lf 7822122132367603810436) (lf 8265123228703135580212) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 69823216705591) (lf 16442523696) (lf 69823216705591) (lf 69823216705591)) (node (lf 61030076604459) (lf 765703199339659302) (lf 61030076604459) (lf 61030076604459)) (lf 1008892087766876188)) (node (node (lf 88521223397517) (lf 9150611983537613340730) (lf 88521223397517) (lf 88521223397517)) (node (lf 1486246157188948034) (lf 7453367386077380771848) (lf 1486246157188948034) (lf 1486246157188948034)) (lf 8121147495) (lf 1117015861950873696)) (node (node (lf 12349390984) (lf 9150593986731289870426) (lf 12349390984) (lf 12349390984)) (node (lf 1531270608053633044) (lf 7231979437793722482700) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3375389) (lf 8634085116382599184408))) (node (node (node (lf 918820095354028164) (lf 8633995055385167888428) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076626847213796245654) (lf 1130493676758532122) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025113761) (lf 720660605996105754) (lf 123710025113761) (lf 123710025113761)) (lf 3342697)) (node (node (lf 1253401) (lf 7527109351664846848054) (lf 1253401) (lf 1253401)) (node (lf 5033746499) (lf 134705073422430) (lf 5033746499) (lf 5033746499)) (node (lf 1941733) (lf 7010591503803715354666) (lf 1941733) (lf 1941733)) (lf 819754097556504628)) (node (node (lf 10805813401) (lf 981896877409255500) (lf 10805813401) (lf 10805813401)) (node (lf 1495239061920104516) (lf 7453151215494289850380) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 8121032761) (lf 6715317487938654404632)) (node (node (lf 1417261) (lf 1053965466563592288) (lf 1417261) (lf 1417261)) (node (lf 15101255893) (lf 6051225691885624573972) (lf 15101255893) (lf 15101255893)) (lf 3309867) (lf 8486276978811053899804)))) (node (node (node (node (lf 1597575) (lf 918820094346887196) (lf 1597575) (lf 1597575)) (node (lf 20401496108) (lf 1103483072902791176) (lf 20401496108) (lf 20401496108)) (node (lf 1794139) (lf 8191102047635353419796) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 1204243) (lf 9150620983040286703660) (lf 1204243) (lf 1204243)) (node (lf 136901614280857) (lf 1130507971080994852) (lf 136901614280857) (lf 136901614280857)) (node (lf 57731139018789) (lf 7674755346455666966554) (lf 57731139018789) (lf 57731139018789)) (lf 3539321)) (node (node (lf 101715631349909) (lf 963870384271835190) (lf 101715631349909) (lf 101715631349909)) (node (lf 125908377182341) (lf 8191029983444245594120) (lf 125908377182341) (lf 125908377182341)) (node (lf 974947) (lf 8191237175415384080440) (lf 974947) (lf 974947)) (lf 954865384912748602)) (node (node (lf 12148056227) (lf 981901275455766612) (lf 12148056227) (lf 12148056227)) (node (lf 16040714439) (lf 6051252709085342334988) (lf 16040714439) (lf 16040714439)) (lf 14093884494345342271550) (lf 7527091320773662916632))) (node (node (node (lf 11074084997) (lf 1035913684658733084) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 1130493675819008012) (lf 1482805) (lf 1482805)) (node (lf 14832853205) (lf 7674755343157132083220) (lf 14832853205) (lf 14832853205)) (lf 3244369)) (node (node (lf 46732801187861) (lf 8486421107193269551156) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227823600260169882) (lf 1130525563669954602) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563297027211302) (lf 6789167521225479897124) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 1026904287253135384)) (node (node (lf 8043618171440365453450) (lf 8043699252721969889338) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1712327) (lf 8781397851398063046664) (lf 1712327) (lf 1712327)) (node (lf 2056419) (lf 936859780147445834) (lf 2056419) (lf 2056419)) (lf 112159515197516)) (node (node (lf 15503515811) (lf 8412724221582542372950) (lf 15503515811) (lf 15503515811)) (node (lf 6107619411) (lf 7010528436916257636364) (lf 6107619411) (lf 6107619411)) (lf 3162391) (lf 8634031073187070640152))) (node (node (node (lf 1155211) (lf 8412535047308448284716) (lf 1155211) (lf 1155211)) (node (lf 34638307581975) (lf 134700106907668) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195727) (lf 7453340372176197894166) (lf 123710025195727) (lf 123710025195727)) (lf 3318163)) (node (node (lf 7822230220957885309060) (lf 8412724202890844700724) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819292335) (lf 1103489673193881656) (lf 12819292335) (lf 12819292335)) (node (lf 1630361895557480490) (lf 7305739406784581795878) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 85771236130844)) (node (node (lf 121506840682645) (lf 9150639005135377612858) (lf 121506840682645) (lf 121506840682645)) (node (lf 120410416439491) (lf 8781541966586139164680) (lf 120410416439491) (lf 120410416439491)) (lf 8523800663) (lf 1117018060974129252)) (node (node (lf 1342130966025822242) (lf 9150621008329054142554) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 14295802005) (lf 7674755338759085572108) (lf 14295802005) (lf 14295802005)) (lf 3522845) (lf 1026904286380720152))) (node (node (node (lf 1433739) (lf 9150539918246993887276) (lf 1433739) (lf 1433739)) (node (lf 31339772813337) (lf 137999044444186) (lf 31339772813337) (lf 31339772813337)) (node (lf 1013431976714698912) (lf 738675004505620506) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3506539)) (node (node (lf 18143619768329) (lf 9150422830154240180278) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624729795) (lf 6051162634893771505672) (lf 13624729795) (lf 13624729795)) (node (lf 15906676909) (lf 7305793452179133595690) (lf 15906676909) (lf 15906676909)) (lf 981883684142137396)) (node (node (lf 2617548835) (lf 9150593979034708475980) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 5682272791614206427148) (lf 112713566560397) (lf 112713566560397)) (lf 2056411) (lf 8633778871607937433624)) (node (node (lf 26941055082509) (lf 9150639028225121796196) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711950551) (lf 7010456383720266088468) (lf 16711950551) (lf 16711950551)) (lf 3375413) (lf 7527082315773431414812)))) (node (node (node (node (lf 1335443) (lf 8486457122796149047324) (lf 1335443) (lf 1335443)) (node (lf 3959873587) (lf 1103489669972656136) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275482) (lf 828743699055116308) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227975)) (node (node (lf 10134659219) (lf 1116987274044571692) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 134701314867238) (lf 1531963) (lf 1531963)) (node (lf 1603338648727093284) (lf 7453250305681208459296) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359103)) (node (node (lf 12416458905) (lf 981884782781349942) (lf 12416458905) (lf 12416458905)) (node (lf 179227241013314) (lf 7453178234893030866952) (lf 179227241013314) (lf 179227241013314)) (node (lf 811059) (lf 8191264197013148352568) (lf 811059) (lf 811059)) (lf 1008908580441292858)) (node (node (lf 11611185285) (lf 9150593983432754987092) (lf 11611185285) (lf 11611185285)) (node (lf 14027448525) (lf 7453205258689818394636) (lf 14027448525) (lf 14027448525)) (lf 3187075) (lf 819738703521300504))) (node (node (node (lf 11074183301) (lf 6862999537914772619308) (lf 11074183301) (lf 11074183301)) (node (lf 11363446580124630417428) (lf 137998104920076) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 15101305037) (lf 6051225692985136201750) (lf 15101305037) (lf 15101305037)) (lf 3473749)) (node (node (lf 117108525670547) (lf 8412670159695316156468) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107357) (lf 134703328297008) (lf 12685107357) (lf 12685107357)) (node (lf 1071983720075411622) (lf 828752495148138532) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 774704907143184412)) (node (node (lf 18143888236557) (lf 954865384040333370) (lf 18143888236557) (lf 18143888236557)) (node (lf 14027366537) (lf 8191120055436793167880) (lf 14027366537) (lf 14027366537)) (lf 1728691) (lf 1008923973604081750)) (node (node (lf 127005875298467) (lf 9150611998930776129622) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916691) (lf 855760899175481356) (lf 14295916691) (lf 14295916691)) (lf 3408153) (lf 8265105198911463276568))) (node (node (node (lf 1155085) (lf 7527109346167288709164) (lf 1155085) (lf 1155085)) (node (lf 105015642841255) (lf 1130488178931875862) (lf 105015642841255) (lf 105015642841255)) (node (lf 123160269373646) (lf 882787997316579350) (lf 123160269373646) (lf 123160269373646)) (lf 3391845)) (node (node (lf 1252047977019793426) (lf 1008905281033994292) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12685090977) (lf 1130525565012131902) (lf 12685090977) (lf 12685090977)) (node (lf 9224444023324234498250) (lf 8191210143922015158310) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 954857688331354156)) (node (node (lf 6936696433977169445004) (lf 9150539935839179931724) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8634058124478226456714) (lf 5682263784414951669772) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7986667575) (lf 1117019160754192486)) (node (node (lf 129204361732267) (lf 1117012562812010586) (lf 129204361732267) (lf 129204361732267)) (node (lf 52232641372183) (lf 5682272796012252938260) (lf 52232641372183) (lf 52232641372183)) (lf 3227943) (lf 1053925884144992280))) (node (node (node (lf 1695919) (lf 963864886713696300) (lf 1695919) (lf 1695919)) (node (lf 1405189058262908980) (lf 1130512368456482842) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 7181492323) (lf 8191102050933888303130) (lf 7181492323) (lf 7181492323)) (lf 3482023)) (node (node (lf 31338296188937) (lf 8265060179407863906358) (lf 31338296188937) (lf 31338296188937)) (node (lf 46734412128323) (lf 7231754255613330292744) (lf 46734412128323) (lf 46734412128323)) (node (lf 201218077835366) (lf 8191264189316566958122) (lf 201218077835366) (lf 201218077835366)) (lf 98965375664180)) (node (node (lf 11476967587) (lf 1026932873683042380) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898132676) (lf 7453160222693544607756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056381) (lf 6862963498122637312024)) (node (node (lf 130303739076749) (lf 1053968765098475622) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711868569) (lf 6125039689778361270292) (lf 16711868569) (lf 16711868569)) (lf 3506485) (lf 8486313007608072929308))))) (node (node (node (node (node (lf 1106053) (lf 7896026204447548293148) (lf 1106053) (lf 1106053)) (node (lf 1062952877763625100) (lf 1103464381204840456) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1745049) (lf 7453205263087864905748) (lf 1745049) (lf 1745049)) (lf 3277113)) (node (node (lf 663565) (lf 8412724198492798189612) (lf 663565) (lf 663565)) (node (lf 12416639129) (lf 137999044902938) (lf 12416639129) (lf 12416639129)) (node (lf 15772475619) (lf 7305739400187512029210) (lf 15772475619) (lf 15772475619)) (lf 3506547)) (node (node (lf 88520954929301) (lf 918834387998048310) (lf 88520954929301) (lf 88520954929301)) (node (lf 125908377182403) (lf 7305577260705321746440) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911023) (lf 909834881834975280) (lf 16040911023) (lf 16040911023)) (lf 1026920779927552054)) (node (node (lf 15235113123) (lf 1117004866230616140) (lf 15235113123) (lf 15235113123)) (node (lf 8707854109071898083468) (lf 6125012663782550487052) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941693) (lf 774702707247513624))) (node (node (node (lf 1409359877) (lf 8412724189696705167388) (lf 1409359877) (lf 1409359877)) (node (lf 12148170915) (lf 1130517864806744072) (lf 12148170915) (lf 12148170915)) (node (lf 120410684874907) (lf 7674674278363839266836) (lf 120410684874907) (lf 120410684874907)) (lf 3244363)) (node (node (lf 14161207443) (lf 9150404814656219037748) (lf 14161207443) (lf 14161207443)) (node (lf 1414162721943142426) (lf 134701583302698) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1099008066820014244) (lf 7453376406470775062560) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 810731505138958360)) (node (node (lf 102814874558611) (lf 9150611981338590085174) (lf 102814874558611) (lf 102814874558611)) (node (lf 14430101703) (lf 7453223270889304653832) (lf 14430101703) (lf 14430101703)) (node (lf 2007267) (lf 7453367415764194721854) (lf 2007267) (lf 2007267)) (lf 102263910547514)) (node (node (lf 8412526040113556504708) (lf 1035944470984310868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15101206733) (lf 7453223273088327909388) (lf 15101206733) (lf 15101206733)) (lf 3514795) (lf 8265060162915189489688))) (node (node (node (lf 1237127) (lf 8486313016404165951532) (lf 1237127) (lf 1237127)) (node (lf 9002857885867424759956) (lf 1130514566540247052) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8265136760400524181660) (lf 6051252714582900473878) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3424599)) (node (node (lf 117108525670533) (lf 8265105214304626065460) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685058205) (lf 138002668585008) (lf 12685058205) (lf 12685058205)) (node (lf 1621361843598311524) (lf 7453340379872779288612) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 954848892238331932)) (node (node (lf 1279038238836817932) (lf 9150593969139103825978) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 58829979623499) (lf 7453340364479616499720) (lf 58829979623499) (lf 58829979623499)) (lf 2007221) (lf 119856096591962)) (node (node (lf 12416491657) (lf 1053959969005453398) (lf 12416491657) (lf 12416491657)) (node (lf 14698569875) (lf 7453313345080875483148) (lf 14698569875) (lf 14698569875)) (lf 3244315) (lf 981868290106933272))) (node (node (node (lf 95118293049477) (lf 7822338316140471222316) (lf 95118293049477) (lf 95118293049477)) (node (lf 7010591510958326464662) (lf 1130514567211335702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457250336) (lf 936831192845123606) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457383)) (node (node (lf 7896026202252887867526) (lf 9150639001836842729524) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12617973920) (lf 1130517869235929162) (lf 12617973920) (lf 12617973920)) (node (lf 15906726117) (lf 855777391849898026) (lf 15906726117) (lf 15906726117)) (lf 1053936880133685292)) (node (node (lf 8117414157133615890572) (lf 963882478899740748) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 44535388921869) (lf 7010429357724455305228) (lf 44535388921869) (lf 44535388921869)) (lf 16577781943) (lf 136348502573176)) (node (node (lf 8633913991695816810634) (lf 9150621011627589025888) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14430036119) (lf 7453160227091591118868) (lf 14430036119) (lf 14430036119)) (lf 3195179) (lf 7822194192156302082076)))) (node (node (node (node (lf 1597573) (lf 9150422815860589019164) (lf 1597573) (lf 1597573)) (node (lf 12819226791) (lf 1103473177297993736) (lf 12819226791) (lf 12819226791)) (node (lf 16711950489) (lf 738671709728833556) (lf 16711950489) (lf 16711950489)) (lf 3506491)) (node (node (lf 401441) (lf 8634103141776224976940) (lf 401441) (lf 401441)) (node (lf 12416622745) (lf 1130507970812559392) (lf 12416622745) (lf 12416622745)) (node (lf 8634112179769926238370) (lf 7453340374375221149722) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408249)) (node (node (lf 10805780631) (lf 954863185017077814) (lf 10805780631) (lf 10805780631)) (node (lf 14295801989) (lf 6272568599774962565128) (lf 14295801989) (lf 14295801989)) (node (lf 15973843152) (lf 1071967769371164720) (lf 15973843152) (lf 15973843152)) (lf 1116992772475125814)) (node (node (lf 10773132750418740527108) (lf 963886876946251860) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13893198023) (lf 7010456379322219577356) (lf 13893198023) (lf 13893198023)) (lf 8523735103) (lf 8633886957998994522136))) (node (node (node (lf 4630814725) (lf 9150611967044938924060) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 137997836943368) (lf 12282388627) (lf 12282388627)) (node (lf 9224362949183415074970) (lf 7305793440084505690132) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3457357)) (node (node (lf 29139004497941) (lf 9150422829054728552500) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029082) (lf 1103492970789290026) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 61029942616103) (lf 7453232293481722200100) (lf 61029942616103) (lf 61029942616103)) (lf 954846693215076376)) (node (node (lf 837755303000948874) (lf 9150639002936354357302) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 8486466157489704943750) (lf 7305658325498614562824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023651) (lf 909831585313407038) (lf 2023651) (lf 2023651)) (lf 1035940073810214988)) (node (node (lf 161635054829607) (lf 8265123247394833252438) (lf 161635054829607) (lf 161635054829607)) (node (lf 1728595) (lf 7453232280287582666764) (lf 1728595) (lf 1728595)) (lf 3293453) (lf 8265096191712208519192))) (node (node (node (lf 145137145552900) (lf 7896026213243641315372) (lf 145137145552900) (lf 145137145552900)) (node (lf 34638441930791) (lf 137998105378828) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825498701911) (lf 7453250300183650320406) (lf 69825498701911) (lf 69825498701911)) (lf 3473755)) (node (node (lf 7822230220957885309074) (lf 8634058110177997701172) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 174826577150006) (lf 16845176880) (lf 174826577150006) (lf 174826577150006)) (node (lf 1630363545429098570) (lf 7231889380094826070054) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1026906486276390940)) (node (node (lf 121506840682651) (lf 1026922978078392378) (lf 121506840682651) (lf 121506840682651)) (node (lf 120410416455883) (lf 7674728314962298044424) (lf 120410416455883) (lf 120410416455883)) (lf 8121147479) (lf 1117015862219309152)) (node (node (lf 12349374600) (lf 1008926171754922074) (lf 12349374600) (lf 12349374600)) (node (lf 186922681532436) (lf 7453340366678639755276) (lf 186922681532436) (lf 186922681532436)) (lf 3391773) (lf 9150593950447406153752))) (node (node (node (lf 918828891447050372) (lf 9150503889449974857772) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651826838) (lf 1130494776270176282) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304993) (lf 7010483408616565243930) (lf 15101304993) (lf 15101304993)) (lf 3359083)) (node (node (lf 18143619768341) (lf 8043618185729653817398) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624713411) (lf 5460866824533992112136) (lf 13624713411) (lf 13624713411)) (node (lf 1941709) (lf 7453313361573549899818) (lf 1941709) (lf 1941709)) (lf 837768496066019380)) (node (node (lf 15100813469) (lf 8412724216084984234060) (lf 15100813469) (lf 15100813469)) (node (lf 1495239061920104460) (lf 7674512144379207122956) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1693419988264484920) (lf 8264843990133075312664)) (node (node (lf 26941055131685) (lf 1117015861346893920) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761493) (lf 6125012668180596998164) (lf 1761493) (lf 1761493)) (lf 3457325) (lf 9150359765465805717532)))) (node (node (node (node (lf 1204363) (lf 8043735265026314502172) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 1130504670667014152) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 747678908983590932) (lf 52232909840411) (lf 52232909840411)) (lf 3227973)) (node (node (lf 1543675923) (lf 1035922480751755308) (lf 1543675923) (lf 1543675923)) (node (lf 1515673) (lf 1103492970386636836) (lf 1515673) (lf 1515673)) (node (lf 1603338648727339076) (lf 909811794104107034) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3187075)) (node (node (lf 10805780629) (lf 8265123229802647207990) (lf 10805780629) (lf 10805780629)) (node (lf 8412670172895966150788) (lf 6125012661583527231496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 974931) (lf 891813888269008952) (lf 974931) (lf 974931)) (lf 963872584167505978)) (node (node (lf 15369281699) (lf 8412724220483030745172) (lf 15369281699) (lf 15369281699)) (node (lf 16040845519) (lf 6272613637970259607564) (lf 16040845519) (lf 16040845519)) (lf 1040505) (lf 8264961083723387158552))) (node (node (node (lf 10000375941) (lf 9150638988642703196188) (lf 10000375941) (lf 10000375941)) (node (lf 31339638464533) (lf 1130494775330652172) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832853197) (lf 8191264177221939052564) (lf 14832853197) (lf 14832853197)) (lf 3375445)) (node (node (lf 83417800140907063963435012) (lf 9150503893848021368884) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1548475) (lf 138000118644778) (lf 1548475) (lf 1548475)) (node (lf 131407143297191) (lf 7453250307880231714852) (lf 131407143297191) (lf 131407143297191)) (lf 1053925885017407512)) (node (node (lf 981886983751221386) (lf 9150503897146556252218) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14027382921) (lf 765686706665242632) (lf 14027382921) (lf 14027382921)) (node (lf 2056371) (lf 8781587038866296668234) (lf 2056371) (lf 2056371)) (lf 1008922874092453972)) (node (node (lf 12282355879) (lf 8634085150467459645526) (lf 12282355879) (lf 12282355879)) (node (lf 14430150867) (lf 7453250294686092181516) (lf 14430150867) (lf 14430150867)) (lf 3277079) (lf 9150539907251877609496))) (node (node (node (lf 1269899) (lf 8633895976193365557292) (lf 1269899) (lf 1269899)) (node (lf 93696104730989123407855654) (lf 137998641790996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610245099727) (lf 8191210135125922136086) (lf 122610245099727) (lf 122610245099727)) (lf 3440993)) (node (node (lf 1237015) (lf 8486511179185817124916) (lf 1237015) (lf 1237015)) (node (lf 105015844192430) (lf 1103490772705525816) (lf 105015844192430) (lf 105015844192430)) (node (lf 131407546245291) (lf 828753597881057318) (lf 131407546245291) (lf 131407546245291)) (lf 810742500255236140)) (node (node (lf 103914654638221) (lf 1053944575842664506) (lf 103914654638221) (lf 103914654638221)) (node (lf 129207314768067) (lf 7674755336560062316552) (lf 129207314768067) (lf 129207314768067)) (lf 8523800631) (lf 1117018061242564708)) (node (node (lf 1342130966965354539) (lf 1035947769519194202) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 9003002017000365523092) (lf 8191264172823892541452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227941) (lf 9150620972045170425880))) (node (node (node (lf 1695883) (lf 954857687458938924) (lf 1695883) (lf 1695883)) (node (lf 66524279136309) (lf 1130504671874973722) (lf 66524279136309) (lf 66524279136309)) (node (lf 1859683) (lf 7453223280784909303834) (lf 1859683) (lf 1859683)) (lf 3539307)) (node (node (lf 31338296188951) (lf 837769594705231926) (lf 31338296188951) (lf 31338296188951)) (node (lf 14161633475) (lf 6124949611188743929864) (lf 14161633475) (lf 14161633475)) (node (lf 15906480301) (lf 7453367404769078444074) (lf 15906480301) (lf 15906480301)) (lf 1008905281906409524)) (node (node (lf 2885984291) (lf 1008918475173527628) (lf 2885984291) (lf 2885984291)) (node (lf 114912724033677) (lf 6272568601973985820684) (lf 114912724033677) (lf 114912724033677)) (lf 2056379) (lf 9150287705672744402968)) (node (node (lf 1351106279510458404) (lf 1053967665586847844) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15101255833) (lf 7305604288900155785236) (lf 15101255833) (lf 15101255833)) (lf 3391797) (lf 7896017197248293535772)))) (node (node (node (node (lf 1597587) (lf 8634031075386093895708) (lf 1597587) (lf 1597587)) (node (lf 3959840803) (lf 1103490769484300296) (lf 3959840803) (lf 3959840803)) (node (lf 1558297154224209946) (lf 855765297221992468) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260743)) (node (node (lf 10403094675) (lf 7896026217641687826484) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 137999849750566) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099008066820260036) (lf 909815090625511456) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3383707)) (node (node (lf 1269787) (lf 8412724203990356328502) (lf 1269787) (lf 1269787)) (node (lf 179227241136199) (lf 6051252706886319079432) (lf 179227241136199) (lf 179227241136199)) (node (lf 679987) (lf 936849884542795832) (lf 679987) (lf 679987)) (lf 1035930178205564986)) (node (node (lf 15369347237) (lf 1008922873220038740) (lf 15369347237) (lf 15369347237)) (node (lf 14027448525) (lf 8191075021639542636556) (lf 14027448525) (lf 14027448525)) (lf 3293443) (lf 8264979098121896673304))) (node (node (node (lf 13221666949) (lf 7527082324569524437036) (lf 13221666949) (lf 13221666949)) (node (lf 1387137825643986964) (lf 1130504670935449612) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101304989) (lf 6272586621870053474326) (lf 15101304989) (lf 15101304989)) (lf 3490133)) (node (node (lf 99516339658901) (lf 8486457135990288580660) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548469) (lf 134703462531120) (lf 1548469) (lf 1548469)) (node (lf 1108012517094375590) (lf 855774093315014692) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 810733704162213916)) (node (node (lf 15944730714125) (lf 8265105217603160948794) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613961) (lf 909801896485978120) (lf 1613961) (lf 1613961)) (lf 9224480056518695862450) (lf 1117010364661170262)) (node (node (lf 8486322024707295297670) (lf 1026938371241181270) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698602707) (lf 909804095509233676) (lf 14698602707) (lf 14698602707)) (lf 3424537) (lf 9150548914451132366872))) (node (node (node (lf 5167620109) (lf 8043618180232095678508) (lf 5167620109) (lf 5167620109)) (node (lf 105015642841239) (lf 134700241125398) (lf 105015642841239) (lf 105015642841239)) (node (lf 123160269340878) (lf 7453376400973216923670) (lf 123160269340878) (lf 123160269340878)) (lf 3424613)) (node (node (lf 118209782161559) (lf 9150611980239078457396) (lf 118209782161559) (lf 118209782161559)) (node (lf 12752224440) (lf 138001460822078) (lf 12752224440) (lf 12752224440)) (node (lf 9224444023324234498218) (lf 7453367402570055188518) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 963864887586111532)) (node (node (lf 8117288054694580748428) (lf 954875279644983372) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8634058123378647646346) (lf 6124985642184786214924) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16712130791) (lf 126453166358630)) (node (node (lf 102816082649251) (lf 8486529217773582450784) (lf 102816082649251) (lf 102816082649251)) (node (lf 12618104422856248672326) (lf 5903633724897170210836) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3260711) (lf 1116976278928293912))) (node (node (node (lf 113261375733894) (lf 8265123224305089069100) (lf 113261375733894) (lf 113261375733894)) (node (lf 12416639157) (lf 1103492969715548186) (lf 12416639157) (lf 12416639157)) (node (lf 15504023779) (lf 765696602269892634) (lf 15504023779) (lf 15504023779)) (lf 3359091)) (node (node (lf 84626873552489231146975240) (lf 8412634131997808754742) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 55531042086981) (lf 7453115184498247565320) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040943847) (lf 909820590197129258) (lf 16040943847) (lf 16040943847)) (lf 837769595577647158)) (node (node (lf 12013838499) (lf 9150621000632472748108) (lf 12013838499) (lf 12013838499)) (node (lf 8117504253868195217548) (lf 7674521151578461880332) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007277) (lf 7527046284777389129752)) (node (node (lf 846771849111306380) (lf 1117019159881777254) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1843413) (lf 6272613642368306118676) (lf 1843413) (lf 1843413)) (lf 3522869) (lf 9150395794262824747036))))))
set_option maxRecDepth 524288 in
private def p24369 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7044528a948d2f093417581ed04422ab46d58a6304a61a5c452c1ef1575088602b85730aee088234bcad3152a071c1bbca1b01162aea175c57705d50d2e12681330aee29e4175ce0505ad087e13982e6826707b42be85730aee0b2c467821f049a0b343b28763026629c40f4801d030629bc16f8255052e038c52e4133859604ca110c1e9003a368210fc2cb0afa0b7c14285730d2e24c20f3c57304420b2c46782a7043e087410d81e71c1236ac02b857d0a4a15d429b852d0ae615dc13588a5048e027c09b41e783da15d42bc85730aee29c402c81e903ce0034010817d030601f4106836114da29bc53a8a8103ea06ac51985e100de19541b1862906960bac53d83770a1d233e16588cf151e1e3c5048e07811629d26fac28505bd37be0f78a74919f0b2c46782cd026715f416f80570afa15d42b9857705320b8c500813302de36f62cd89ec919f0b2c4674a8f8afa0b7a467c57d05be36ac2da8573050a1a5e14c8597125d16d629b852d0ae624c4152c28504d508862be85250a6e15cc15182a50442087410d85b1126223a414082471bea07b42be8a7503e228cc6d482e68b6307b470385b11bfe282434b85b5146607c453a46978f1e07b46de8a7503e228cc34b8de28f1f071c53a81ef14d91a5e2be85250a6e15cc16d8da9048e05b43c745b580aa00c40378de3008a38142be85250aea14dc2b985b514ba37dc03f839d150602445358da902de369412388d9072e233c2268a848b6b378c70285b514a236a453580f71bde29da2dac57d0af602b4079816105b629da2d8c1ed14f2286c6d58a631c1a29046f18151029a296454780ef1b56298c0a88a5901b616d42db86970cf216c42ef8e0b1b5a00ac55081c31529381e7038a7901122a3c6e38081148138360f88aba9c17015c2ba857702a2296405b81390265054602b85750aee027c0a881349c0f37fc2b98e0903da29d40f881ef146629b401c8e069c130a1414688a49c0f01542be85250a6e15cc53b82e71b5201ac528824702da03ec3c74e05842636926ffcdab0a6e14b42bb8da5042637bc6fcc2d71b3b36741364d4f9a9e28226e5c393071a0e5c0498aeb15ce105c5414aa58aee369410982d71b6637cc6fc8da50426369c29b852d0af209341368aa5039a2b8619b8512954b36ac04280931bfe380c03b8393071a0e5c6e58aa514922a0c5758ae715c236b4018806f05da105c2f083630caa18a41a44e038a6a14b42b98e01897e14226ffca39156601546fec38d00fd37ee1cb845c9bf33694109857705ae36760dd8d9c9bef15dc12d82d69beb027c6d04df39b4a084c6f7c5771bdd2a4610d8df28be72a442f98a389bdb1a2c2ee4a03811602145014a999bda2a62548c1f503e22a426f9c2391b1a0a8a6f8c69f0c1137be14282d69bdb07b40f78db3156137ae04580851b9636c45014a0b811e022c50545f383de28d22f2c5770a6e14b416d826d05ad16762cb8954842b17942ce85f3042936d62908db50cb537a60bc8ddb1bcf07542ed85e78d32179a6f2c16f05cd378e02a803100d537861d4835c9b630e246d8461d8d1618726efc2e91bb6377618e85e10caa18826edc179035936c602a85750ae636c26eccdc71519375e2578ace9bab0f9c0744dd38a6a14b425d4dab80ae36aa6e8c2ed0695373e1c4807e9b9b11b42874dcb8126022c5134dc989f6211a6d4c05502a636a26dbc5770ae6060c0f545d99b6e17626e3c14d1b81171634c85c49b8b15f42bc85770ae608141038059041605f40f546198d2e18626e1c46b08b937062bb85751b7f015c0994dbd8afa0b9a6d3c5370a5a011c024826d1b4d36ee04e80e29b7316dc33c85de9b6f1a5c2d545b38d3216ca6dac69f0cfd36ce2bb85731b5f01646d74db186e60d722d0c5a10bc136ae2bb85751b5536be10581e69b5b05e40d54dab814604da6d4c03700d5369e2bb807905ad36962bc850c9b47068c6b14da18aee15d46cfc057026d36762bc857305aa366e2868513071a14226c6cd8d0c11366606f826c9b2f04840a14d9584761a3c2fbc69b0bed364e2a38223048d364611680229b1f05fc0114295857a02fc14a46018d3e180214ac541044a0a541234d8d8d3e17d26c5c3b30795362606c82588d071a0c29048878816221a324c5d10c771a4431d45cd8c921a7c2e64d8781b2168e20e864b0b4619141f045718a8215c2328c5870a1916a62d486490835183e32886590c1d361631b8d838d3e19222d2c647083616943264d818a421934348868287bf0f7c6bfc6370c871a7c321446988d2144a6bec23b0b4f17f42d3863f079535ee14c82e69af308ec6bbc5d10bf31a442fc4d75856e11ac1714d73876a10726b8c55d1adf03641f04d4d8a6a149c6a64d6d8586162a6b5c20903c935a61d883c89acf0abc159805902fa082c0f24d65887605ca6b1c547051a0afc12242b38aee0aca6b0c2c10b15357e33c85b69abb0ae411282449ab701dc03d802282ff05fc0c0853e9ab3158422d4d57872e01fa6aac10b02e5354e20a846d1a9d35462b9857712ad353e5128417145511b6236838b08b935361618d4b888a162a26bc4d71a9308340f34d478306078a6a2c68f0cbb1a6c32e4d4389ee350621e858a9a7f0d1c21043a1874201fa34ec69f0d3934f61dd83bd004534ee0c18209037d34e622583b50835) (q (ReplayFast.packedGroup 6 0x164e23681250afa164c4678a1a8b2711b42be88cf11f60a7c3ba846d0e4215f445285b5024a284c2be85750af215dc50682010b2522960928d53114923ee2368721024a15f450888cf838a0b7a440c021062d11b62368881024a0d0450448819506024c53a471980b23522236c46d15b61dd46d285750e3215f456e841705be049450d85250a6a15e40e388a5067a2b642528881066e1ed2440ca95157615f42ba8579155a08040f78881092a2b7a42fc20d0a1111b62368da48b2707bc42f446d8ae611b402c820d0aee07ac009859300fd1a661a0851288db11b4562809315ce04941a08a248af70214523446d8af61dd446783410aea11b409286991455233e092857d0af228445548a8f119e015401881c704020ea403748cf810a28e23d0c201038e0b7a2bdc8cf0aea1dd42bd8719872e370a2bdc7a1006201542be857b0af22a3c0e382010e3201ba477c09902451e862be857b0aea15e42bb8205070623bc14f88fb0f422b1c57581f1082e217a47dc57d0af208142ba8577147a293420b885f0be6071c54747a18aea15dc1b3885d126a07c43d048ef8afa15e410285750a6e14b42bb8aa914722ad4559841706ce21a449a896d0be60b340e3826911f5233e0928a270126284a38cc33f06f91b9e1c5807e8c23079c3084699882e04942ba85770d32286a30cc46107e61172304c3ad0a25049609280890116376452e45ab84aa36b2092c1251c0d164e1c688a488d318642d541258112022c046812514ba2a3456380551b4a084c1c682db14e10496046808b011211a4092859314de233c565459388d2022c0468125011215d452e8a6f15762b445548055159618242c98a9f0dce375c4eb46e78116049452e8055155218246e94125811611a42be85750aee29641c68a5114ba2aec02a829f0e3201fc1088a9f024a2b0437388ef05be29ac3b1412594b20e340458a5d00aa15dc2ba846914a22aec14f871900fe084454f8db1158a15f417686e711de0b7c3b1829701d2038c1ec8095063604942e2861a8dcf29641c6808b14a22aec14f857708d215d452e80550e3201fc10886e694d70a5c6ea46e78a6e14b43734a519552083452848cf95762b442ba8577053e164c4a24699853e16444a246258d3218921aec05b06b911a65358575119e11742bc846894ef098416b436180b60d82538cda700fd29ae467839714d529be2ba8a8d08da2b1a536c3990a2529ae2bc838b0a1d298e23682e292330e2c23048f38732143a467cda511e6296448c807d00ea105c2ba85731bc2233a52ec08b010228f252cc08d01162b1a528c5730aee01640f5801300b201fa519c05b146524662b9891900b615d41c98a3386c2252e00a807e9233105c46748f381162b2a467c08b158922962bc851290c3084c03f47b5871a14d4296857300b218241068e008f43105c56546818d361a0429042cf853e0b3a3c7c11902c11dd62be82e28ec72aec12a8a608c47184c311472180b21822385c09b01b51a5e1da844b083918262b985770c11192e33c85ea8c7305b40b04609830608240f545bb8b7602bc059881e8b771ed405a87748b3f19542cf45b19b7a28021a5c69b0c950bae34d8638826f086c11d413384360a8a082c1330696041409b82a5957615f41718dc7010a290209bcdab0b6215f42ba85790ae615dc15282eb05c604dc6e3801d040a07ac2cec20d0a190a9629b852d05490416099834b14f21c2c1758a750afa15e416f81050402071c0458a08820b15f41a58a790e160b8c0b482df04e60a5c146859d14ea15cc0e88209041a29bc54486970e4223a43ee89310436095415386090d3e16ec04581048e4315d42c98a85012611b4541470b8b3a0d2c29b852d036e1b9e14282688d2f2a242ba85791aa2164c6e68a848c53379c6d6459d869604cc314859d14dd18a62d8857d1b6e37d453c857d0af20bac10085b583820b7a175c5730aee0bac430459d826616c41a5857d05be0b8c1428299052e16722d8c57d0af215cc02c8055040a1b9a2ceca75069629e42ba85730b3a1c2c4988919012601fc5418dcb08da2a242c98a848b3b16741a58a79026615f42bc85730aee0b3412a889b0ec6280452e80e3003a07ac53882011bd2067c54384c513ed16761a58a79026615f42bc85730aee218439088f312aa095452e80e3003a07ac53882011bd2067c54384c512950d2e6ff8a75154a371402a8da51c0a37cc6d3807f071a024c54142eb91360b3442b41e78d1617746d641338266079c54785730aee354414c859c83cf07b42b985771b6638146ff8a7114ea07bc0f88a6d146600e40f3829705b637dc3c787a114d6297407a8a0883cf369470285730aee1c8c0358a770e4215f4173816d0b621e82099c5370a5a04cc0f3834b1b56367417545b180de15ec2bc8da900fe29441c9838d01f60df419f8a08869707b40998db314e237bc0f681331b6629c40f38e05069615dc53685b105ae09845378dad0bc2195431481ed1b6629c46d38e051b4a29d40f88a3300aa00e4037807f06c60e4c1ca8a811ba229f22d8ce050a6e14b42bb8df883cf37cc0994151843608e2099c13315760d2c0998a791b56298c0f68221155a16d40f386090d3e17d40f781f11482054452c80970b62086c11c8273151d0d2e09981ed0afa09341a582eb04422ab434b8aa105be) (ReplayFast.packedGroup 6 0x1a1634385208cff1a1429045ed8cfe14822f0c0591ad50d6602d835880e70154039406f80aa01ba250c543094109262a3824886b7016c1ad435f80b60d7a26fc57309bd06fe02481be83d701640f541e380b2078a0f2c05903c9177e02c8d4683d301640f442af8aee0aba215c5750855138e2b984e2885b15d4216442f8aea10ba214c5750851135e02c84d681d3011c07440eb808e03aa036c05500d901ae02a806a80e3015403840e7808e039a072c04701c9127e2a1849e894f150c25344a38a86128a252c54309490f5e2a283d689c315cc27044dd8ae61372123c547048d092e2a3824a848b151c12242b58aee0ad2158c57705610ab62bb82ac8263015c098412f80ae04ba09ac057026910c62ba84308bbb151c6ae45cb809234ea2e3c125144916d60928a208b5f049450b42a5824a284a0ebc125145d057e01881530226000a091c37b0b1504260fd858a81b7084c6fe40018002336c06d82a481c7020c0d340db99e6341404dc0931a560cf419b8d271a5e34a404ac4b11bbd000604d80010b5e02546428cd319d22efc14f817903b217a42f6868b0caa17742e585c702be34040848047021a038a04ac0950bc2164c292804702f21dd42ef80e2812b14943b185bb008e0a7c091817903b217a4345809501c604343d0409582f2025406d808b161204fc57f4123975e304c0f88099027e075c2da81228b77011c0838dba8b5f026c2d78c8519a633a414f817903b217a42f6868b0caa17742e585c71a0216ec084cc9f114a308408488a510aa3082452c0990276048a2ddc047021a038c0058095014a027415a85ba8b5f00042d7852490ab0274428c04701c51df6274858a8bdf19f42f745af8002026c2d788550b261d8c3bac179053e21440ec85e90d1617742e3877502121df242ac5930ec6011c4288dbb0ee921460bc809901b604ec0458b208eeb022c58445af8002026c2d781790eea04343d0868b0bd220f60ec829f0ec51e862ee85c70efb022c5a1477582f2011c071800b012a029404e82b50b761d8e0458b1c8c53139428946178b1613cc14681a680070154036806b000613dc308c2c1040116ee02a829f01b604e4036806b02e613dc21e82c10b16151c2a2852714b6138c2dd88ac8b5f00042c9408389e6162a001c05500da01ac0b984f703f63502000c09b000232146698ce9053e05e40ec85ed0caa172c0018bbf02be06b40418c9e835b011c08580e282bf025404e8123027e3082001cce902f20a7c0ec85e90d1617740018c9f1bb634342588d09066e0244685400380620154023810b0006038c09c809501b5000604d8001035a16ba0aec15f0b1205722f5c5870d310b3e0498cfa835b0b3c0d645df812a027406d85c98b9204f409d8b6c8b932e7409f8c068b5702145ce41ad8b560b940bc81c718ee07bc0d681d48b5705e414f85ab03b1171e1278dac8b5705e40d6c5e90d1617740d68093011e32a4180ccab066e12c465342cf808e042c0718095014a027415a8301059e02145c842cf821605e414f80db059e093c2d58bc7027e30922d5c1c705ba0a340ff85ab0b6f07c40f78ba68b571df441e8085015e2db2180c0470216038c00580a5013a025400b801d02f2000c09c815902ae036c53f817906023224123824f1b5a177434585e903aa07b40f7806f18ee069c279830b06820df2180c1c718ee325c0f78de90962324c19b81758126325206dc29f0c22048a001cde300da0b0427b87a08003334463d829f0002023c64d4001808e042c071801d002e002c04a80a5013a1d8c55180011aaa378c03682c11a850006551813902ae048c2e385c90d1619e430b85eb03b2075c001800102ee07b4657806f038e0d8c12381a709220c2c1808cde813705d42d58cdb1a0a323c6798c550136023c650409b8136036c0428bce81b7036c68881c7198e34bc04981ef1a5637a419b84b11a51036e0bc82531b5a177c33c85dd0b6e1a2c06d85e901e6075461581ed1b5116ae2d58c8519a633a43ba8c528b5716ac3b18629010a2eda314c629010a2df2314c25502f21dd45c881f10c511dd612a81e68ec702145d745ab8b3e16ac2d74721811e32722d7c093068233ea2d5c5ab188609542d785b90bc3023c63845af82f236b42ee868b0bd207540f681ef18ee071c64480f701e616bc63845b982f236b42f085dd0caa1a2c2dc85e901b6075404b81ed0b5f36a45fc45ab82f20a7c0ec85e90d16177404985ab02f231846328337035a12c462f459f81260d046714175854a167c2d7817503ce1494674464b88d605ca197c04b065d079e14f817903b2079c2f446118b6a07622f9c45d08be0efc21745b58c9617222d7c25518a6022c589459f99a6164e0458b308af702045df452581162cea167c611059d11b62c482de854b3414110c08b168d05d658e808b190904161d4837c80cb15f416f846d00ca2b143ba8dc70af5019608f81051b5615f429b852d0af2164c0e281c704e21dd46e38dc1040e04e40a582210b3e01942f982a50a6a14942bc84a10126021451b8a49149e28d412a833d10aa125452140658af215f410385370a5a09c42ba8a9f14ae28f45498aa90ec600ac0f98175035621442f083470caa16bc032459f94c202145184005800a167c2f045938afa0b8c6e381251406284a236c1250afa11b42c988cf1411))) (q (ReplayFast.packedGroup 6 0x10a218fc2bb0b150c062e98267816a051a132c5f103f1097e10d82a6846f05f40f2422182d20b820fdc47b09a9075614c8570835f0ecc21041ab886e10ba0b3c43f02cd05fe018806c82ef115c1df842882eb028c097415f877e10cc229842882af027c0a5812e81f7139c0bb40ab825e36fc055842881c7110c2c540b7887a0df2052c0d10886058a04cc6590123193420d408f84460912017c4e909c500b6272858a8057120424f4027808e01fa012c47909350016174831a8007140403f4001800205d40178c85158a2b0c680800301da001459f80fd01f6327c61082670af500166748cd3000a00ac64f400599d2023c0768055008a33a40bc8ac3158a099c6108099067e0ce46838d0d1a120ba401681fb0009000e0178c8519a605d4680800100062cfc1108ce90b3e314c023808d0102342c5df80550122342404a8d0f0966376c01285a102a616b46108027009d025602380da804b37a46ed81ed0b4201ac2d68025009d02461988d0d1a0e07ec0148ddb0bb2013a001c02f0006327c6698ce9005702440154003805e33a46698003011f2efc043802b9a160cf468383371a1a02546844003805e33a40ba8d0119a632142cf8c5302160004022817915862b1402a803102be000c0478c210272055c0ac824d04ca097c04c82471b5a176c2f185b30bce188c01581d5198207b40718d0d003a05fc0fd80e507d20f6418f8d08805700ac11b80b6811f042c0188ac51586000c0ac815702be023a017c02f0e42164c0ba802f010a022c5db8b3b014a06ba0c7c2131aad05de24084e28213139427140a5955e2ac40af803119de09341298c4f0216000c0ab8159011f063c0e4402f810a164c0ba81ab172232240528109011e00ba084c0ed14fe2a041338bf901f62c7419f83391922325c04a8c92814b023c0d58b9118e2164c0ba800114fe2a04052815f0ec502966448a7f15022fe40bb8c770072024c0458b1d0602325c621810b0006056408480a48603094c2dc42cf84360a82101c3b101e505d6000817504062cfc16d82218112327a101c175040614920adc15b06f201b2017c02f18e1080e0478202842b15042c54203800200bc16d8c7082eb0d0400081751a160b6c0488c9e83f712bc2588d0f040634220bac2cf035605d20d6c0bb032a008a0d5c08f005d06462c38512805f022c01741238882162a08ac17f034d03ce2f685f4805f164c00080f30b56024c0428aff17aa0cf45e8802f178e2f6419b811517a6178c25882e90c460c72017c179038e16dc5d381d5005e17a42eb8191092a2f6208ac179035606b41298b7c81e7164c0798b21012632a419e8337194632ac04a8ca681e7045407685930002024c07985c714462d5c1338b0905b62d0c0bb8b27007207ec001815906f6162a079c093000201540188221042a07b403783a91b52071c69a812301e508560228214844300c4049822103da07bc32f806e844301140498055042b37a41a08d35096212bc69882031a6d048e06b8da9038e03b40524005800a376a079cd1b186a03cc63041158b2600040498085022a2f545ce8aff0246071c33e8bd9035a0cf42f18bd1066e188c33d8bd2824702140bc85b7174e07542f48ded0356093416d8bc70cfa05dc2dd8b6c822b024c2c9800100aa04545908ca9008a0c046ed85e30c2613f406d8cac822b024c2c980010442171c5118b57022a00e40fd821503da01ac03781590245045651185c702f22c9c0f781d50bd237b40d5824d0d0e2c2408a85bb07391a1e593817705b62d0a110c031012608540f681ef00de197c6f1815902ae00c4037822107522b9c572858a8cbf07b46f1815902ae197c54b81231995085610a859286f707f41bd806e842b05e410a81d4835b01140bc81ac8cfb2f1c2cf8b7c835b06ac6ed824d095e12c40d68bdb17a6005c101c213072a01fa0ffc2030b0e07fa1cecb430b3e2c4a193c3a90a2507ee01c81fb02ae01aa052c0311bc605640ab806f008a015433e8683014a06b4072824d05aa0f646d6807f0bc60e7419386231a6212c418f40a5803a029412381a68d070c2c2798d4d093d19f65338a65024631822cfc2531b5a36e438542f389d60812178c3ff019909be17982f10a7d04260fe8108844300e40fe84ef00dd045608a826683cf18042fa418f806206b400e80a5048e038c0fe858a81c7038c037417783de00ac0bb823703aa063c2eb85e881370b0c0b140018b3e0194000824d03ce026c110852484cf00dc0a980028443167c04d80650002088412681791b5a176c2f3883c8137167c0328001049a026c0f3cd05190a079c67441d984ce14cc137409b8b3e0194000824d013606be0498cfb067a0cdc67b8cff19f20ba42588ddd035d026e2cf8065000209340bc8dad0bb6178c2f3862303b2026c14f8c9706720cfc6498c910cf70ba4258831c8b3f334c2c9c5930b3e334a33cc4431ac919ce2bb8d66824b04946a7465f9532019232cc6910d05191e34886468c0b1a4430245bf8d2216fa30ac6910cbd173e34d85ce8baf1a2c2eb45ff8c2a17fa2f8c6150be1175630a85d48b8718542e1463f8cb218fa318c6590c61174e32c85d28cdf19f433946678cfa199a317c67d0c5d198633e86608bdb1a7c2f6466d8d3e19ba309c6130cf519ae309866c8cab195433546078cf2181a290c6890a41) (q (ReplayFast.packedGroup 6 0x1c54379871b07da1c5c06c83b507c22f8c5f3841714e9050602d83cb0bd20ecc38b815f0e3503be16180a502de1dd2000c29900be29845018297051a000416180a502de215414b828d0586029416d816f01de015402c81410c2e106435181f516ee09545d646a3989a09546664419838a106230bc05500b2339c0fa8bb4883310645d8808b15f110660fa8081166d050614b828d0586029416d816f01de015402c81411742021465941418b36016c02c81ed001200640d380fb0a86070416180a502de0b6c02a801700ae050430b81650e5603443798a488283111421c8a490e5503be0f6805b00aa002402c801903a6050414f8a6b01de29920a0c1d303da016c00480590032299c51e80ef941a069a000c28d052e07b414c805f14c2280c02d8055002e002402c801900ae032c00082db05ba05cc49a80ef03a6050420c8a7514ce1abc51e8545087607040d3861714e203ec03187308833005c00480cb00aa048414f841916ce07c460f414183a607b402d80550012016400c86ed0d521c3405780fb14ea069c383829f031a2992077c17305ba0b6c00b8009019607b402a80590032015c07786ed0d5202bc5298bf116c23064090806303ea1c0c3808c0b0866185a077c0170012032c02a805900ae03bc0908a6f08322d840fa814088331abc37986b1015e1bd20a0c6c71836302c12a81c1182103be5c48c3f18fe320412a81f518f207046394001802e0a5c004828d01960a6402f82731406016c02c805702821b0435f86a30aa2087435b80ef03a60a7c36880fb0d9e06340a885f50c02096412b859b01b206a436686c90002057c36584190bda11dc08440ef8d46005c00480cb00b203bc5f180d90d920fcc47d40ef8d4601dc02d80590d5e1bcc36580ef189203641f786c881df03bc627841718a20fbc1ff84588d6f016c02c80570d6e03ec36881d3187e2fc40778c6a8d6f1afc0f680090032015c0d386cf031a2fb463480ef1879050600b829700120a3406581ed1406016c02a80590032015c09d81d30e4229d40a08b75170603bc35b86a701f6069c35a818d17091c8614b828d002e0024065813b00ea015414f82d70e4105060f8814118d929d602a805716ba07c45f94a7196ea2e1c12a8b8e94df015402c8bb1027e3062535c1f303de2ef2506c0fb1419299e02a805703e607bc5c54a65974a07c465f4a2180b601541d58382943711ec24c47638276074c03a82d714361d8a09dc059144204ec09e813f17fd04ee510805500b22d8409d8b9694c301d402d82d700c9297621f816f02c5292602d80590e0a1d0c524874a94b711ec0e984d094af0d1c20d44d3868e074c2694a2f843a296a379c05b00ae10d451746c794ae296416d8be48d5f1b1c37986a7016a1aba379c0b1015e1bca363c6a30d7e02cc3634a5b8aba036452b825894b32f745ad813d17bd295e5f1829f17b928962ae8d8880bf1c9402f8a250da604843a28a570866289a52bc72500be289436981210e8a1c3c10e827300b6015c456842d085e1cfc22483af07721ce451886b9051e1bec05a823b14a317f431f85e89463157406c80b107c235fc1e54a258e1e087402a8059058628c451286e89493074c1a38cf3189e09546684a31858609cc02d8055002e002402b8297051a1ae437d80a505b601945248165015a034411d85450bf6162c3378a3109da13bc27287570e661d84527c47b03a629361a384d49493110c21c87390e8a291e1d98a43816635f251cc23b145717fc32040a580aa005c00480570149017e02f86d3051a1bec51c8a2b14861ba2052c0a502b9290e02d805500b2015c51e818d0eae03ec3b081d3171207d463f4a3d80aa016402b8b8518e607c463a4a39851a1bec387821d04e6016c00480590032062c0a885f51be20a9c51b86e9034e074c07d8760946f0b0c51ac05500b22892518c745145f0ee42174a2b80aa01640ff405f80be04e402a80170012016402b8297051a1ae406586fb015e2d745f981f117e1017e14b86e900aa01640ff86b90dd20b0409c8055002e002402c80570336081406586fb09ee02bc399805f16b9289e3a785990ed128962788204944719bc3064a2180aa016402b8b8918d605045f84a1b8e1a0b343b24a178e8e0b343814a13821e0b9a508c05b0dc2057c3714a0d8b361d2a504c59b0dc51d8e02a80570e421d8a501c01710a20444087807505ae0b92390c721180604fc5cc49358b2e1b523b1c76318dd14962a3852491f7166c36648cf889a1072456c05b00ae22961df842e90ab166c382483d8b2e1c423d0c58905cd1dd62cd871c8ec72fd40a08b8e8e4304ec09e8b66830b06140c3853e8e1714fc0c382b28d3f05f40f1437b877e0dea34dc47b09351a461b3836516d11a2e25b81be8d130164105807e8d0f0104011467d8912159c29f467b814603aa32fc223058e091a311c2d104560ab2110c2cb0441184e23c84988bd30ec41e545e7817e091a2edc43b0b1517661df842a81ab027c09740cf81aa002c06745d78a3a126a2e3c4ed0a2516ee2ff82388b73193c2dbc62f06e116ce11282b28b5b0bac32e84970a360f222d5c3b907ad092e147824a8b3f15a41f545938c760f3a2bdc66f09a9149615f858a894b0c4c25244fd9b1a04da1f4c56901be09aa1cec43906f704ac2154379890a120c01143318772) (ReplayFast.packedGroup 6 0x60c2f04a978722109422e44dd89d212341a884dc94ff10fc1648a7e952b05ec0df403b807601aa549c5290a460faa547c14d00d92a361d983c895130eac2894a878a720f5a349c6930add2a1616e858a950719042ff824095030da41a44a7f89e2162a53ec045054929ee5ab8369160129e627c850c898311fc25044bd898214bc25e4a7789ee358253ac5430dad29c61a984dc94df01ec00a84ef09ca0d6a51ec2bd147929ae276849e94cf11e424b4a6585820b9a530c563051215c2079c0f3047129762dd861294a70b0c0b94a498ac20752521c299009201140e64a3d887204ac0b04a358bee08ea517c2b705c5288621c858a942f02cc45e8a11945604da506c47f097d28260578a5891f70ec445e8d7f1ae122f605985e890ab083c53b483d85de0d6240dc2bd1a951fee17c853e820f041c07247b1886e0d3c0bb44d98726136417c835a8eeb19bc32747718cda17d2311c2b70c45124e2fa85ff0bda1a54249856e8ec71d8c3ba87710166206a3bac0af016a1ec23b1c78b0ff602c445e474388f611f44bc46db80c61b6a3a0c577056e162a39ec3b70e6315a429f471b88f6125a28bc5170a3235f238bc43f08e90a0e141865e8e2b161c2c2871382c6058401b806e8e0b11fc24f47038c62198a37fc47b0cb619b426746f7860a0c4401146db829219241e646c9807601ca361c47b093216ee2dd86648d67015402c8401833607fa0a0c6b10107020c364814108021c9222cc053039d10061d68774869733c45e581f11a050506041840100021b6c0a085710dfe280c03b80750ac2157c35987071ab21c5c38f82d70e4e1bdc391850909f61c0c1288d228283020c0a083f90e2d050604184010e3a1bfc501855d08b20b0c1a58141080a1c521a5c44908961c1438d414187621b0c0b4805500ae0f84322864705d60d2c32b814107960f24233871b015a0bec1cc8d3902ca1bd422287128d87015402b815d02c602b422184390e2a1c6c1d885e908961aae31b864307c1116620280830802280c20887150d86015400b800900ae1aac0b980cd01622962200c6ff1406016c02a80170012015c20c83f50d861c5c200840f0e2a033435583b1016203645188bdd17ce2964224841708de10b438d408388b2102c041470780b60164297810881df02c42f4408388b21064077808300021ba4369805f140601d402d805500b2015c39980630e0e074c3b080fb0e7a1cc43a2473d8eae1ccc03a8055003600243798739062e0b5c3b482ff059a2f32383ca0300ea015402c87068e6304845ba8b8d04a20b5c5c74459810611645134721857e0912383cbb316ee094416b8bb48d93000403a85130d77161c364445980021aec22c87068e2302b41e547078e7a16643a046bb8ac215c222cc4590d76112437b870580b6015c21c842c8deb1bd45bf836516f51bd61b3836918b51aee22c80ef05860f6400086db140601dc03a82d708be0b840b686ba8db701d400c81bf0d9f157c2b846bb80b2015c37a8703059a0a7c35d80d918a111661ec80ef0002280c03b80750032015c36784590db6157c0df82d70dee1bd438182cd142e048436a47039a26315c1298cdc8def1bdc3a1844f0e8d1bde22584510ea51bd66468c4504a631f236dc0010ae11b3e00083d90ae21ace03b805b00ae14c422f843081df03bc38285990e2103be041840b0e1d020e41e8a6100021b6c2cd86b3010624d42cb86f301de10ec3a940ef8b2e03bc3a946b394c2000436d859b01061acc49a85970dea1d4c2cb800100ea016c00b800900b2015c077815f085a10bc3a082d708920ebc29c8a310d7605c41708587057e138c069876281df165c36787470e6a048402a805701dd1bd62cb873a81df018c077856d17251b2e2cb87528d67162436540838586106438280830d661b460b682e68d67106439b8705043a154402d80590d6609e43688585088a10e4395874307661bd43a581d3068e33ba37ac05b00b203ec271874908ee1bbe17f86e18d0a1b7e31f83c88da31064382821d0aa20b0c2b58055002e002402b8165015a03442a386d70e921b4439b847b082622b43a183b307961b7631f86848daf13b42c5408388320b0c02d805500b2015c2a286f308861d0c0b1816502da032435982790dae03ec3a581d319de0d1c041872a8daf1bdc004805900321d240d3818d196a074c368c58b09ca1d2a365c00100ea1b2616b82de8d7f13fc28646bd82e20b9a077c05b00aa015c5c68c8906ce0eb4645405f887a1b3a000ca0304e60a6402f80010d7e1ac436c8297051a1af4364844301dd1b2636b86a5043a005c004805900ae1b7406880b3047617d42fe86010c7e28bc36583ca8d7b0a3436b82970d4a087413986bd0dba1b4452146bd8d9203be37986e1051a1b5c14b86a500ae1af407780af02422f7406c86df0b360fb437146db8b2e1baa368c05b00ae0ebc1d9842f0dc11b3e2778a208d970ecc36f859b14211b2620c8a088d8f1264360c6610bf51afe00086b10db51ade0cf81fe8d630b0451a46a3843202bc11d4617843208ea077c01700120a5c14680ca80030a6402f8a03000203bc37f44198586015402b8a5c8283015402b843902ca22b405685e90e2d03be2a8827300b6005c0048059052e0a3435586ef043203bc06586c3015e08ec2fa85fd0c8618fc2cd871d0282)))) (q (q (ReplayFast.packedGroup 6 0x204a3f5c5770fde1fc42cc8c190fd52b0e3aa85970c461fc440a8831101a063410c82770b7716ec55647fb843209dc11c47f9900215dc2cb87ff0b3230643fc475588720af456145b7975a252c2ce8755177a02d42bb834518261fec61a80630b6e166431182b7187e063417f826706e210cc31689210bf22fc261fc9f515d627822dbc0b50b6d30d62bb889b113216644448c19856e2bae21982148ff7300c575898285ef0bdc3fd4c13816a165c4c285b793ee188c17f85b6977b23a42cb859911ce2364575c54118551d565d6875494f322742cc888a8eab304c05a859d1732252c1a28a79177a30d42cc87550b1210cc21182b105660b2c10b85330a7608ac60c806315d6278c48f8557189208ec2fd85f50cde1804610825713be06a425f4c198b3225d45f288fd17fe11ec2ab85f50bda0ec41fc89608eab252c2ce8c13186a2ef41a28a79016a15dc02d8c1900c62bac15b8741042a14ac3aa82ad05a62c8403f4c198b3a2e642bb8345187e11ec0c68623056e1d0410a85230a4e241410c823f0bf619bc61084cf183225fa61fc577188a25ea61acbbd068a252c2ce8c1314f202d461f85890866108c15982170a6608ac621806315d6279461a823b0bf617f431785d3189b0dbc2328148986b09cc61a4c43930e25f45fa85fd0c7e17a41fc8966987f2ef41a2894b0b3a304c53c8c4300c62bac61f89f8988730fc4c34bbd868a252c2ce8c1314f202d45de8c430b1210cc21182b3042e14cc626859903aa222a626c89d11260bfc6278c4984e615c2621c94b0b3a304c1a28a79177a02d42bb8c430b32312417f8623056e085442c888b04323134627cc3d0475313613982750d7a1e12624c5771122311615b82149887252c44e8c3f8a821d02133c0b506e218b4319863b0baa0f3413383af023e10aa5dec87110de16642a08c2b10d529e605a859b0b2e30fc53c806315d62794219830095d7063417f8bbc860302d431182b712522b04575811f060217f253cc97d0c4611ec5fa85fb0cde29e261fc597016a224c438862305fe216c5758c3d977e17f261ac57113f1304e6098bad85de2eb2615c4330e81308623e84fb099d304e4a58345182610cc5ee8bdf08f60bfc6108be29827304c4a58577068a0adc10a88df116e212423d82ff1843018c1b8862b0cda29e653c84ce983f018c1b84c1b8b3629f260cc4f90971304e4a5834515be11ec2cd8597109622e446e806305fe0dc4315866d099e13e4608c3ad0a152b7e2cb88e085f30be456c8adf057a04ac0b1816502da0342605c8770b3221ca2cec94b0b3909965f98265180f165c4d542658b2e257c43b826513452fce2cb88c2902320542cc8810904f20c42cc88269577166c55d45b791362fcc03185b70bf5300e4b9859913092fce44d8bf312612ffe5fa859911fa2fcc4354bf590e2241c5f9c18d17e3086411f4bed92ea16644c34be793f216644f14be592de16644be4be3909616644214bdf917216644594bdd91c2166446a4bd9856e08ac16882ae9603159c55a4ad3831a2ab2132c18d00c609940fd459d96420d6c010859d03c90be600e801f15a50bbe17c82ef093d252e1938b0112962f620f3c25703ce185a5edc6c1047d2f6615d8bd097ab198c33285ff0c7e2f1e5e3823e97a706ec25f4bd1840208145e7c03900d92f360cf8200978f147c1e64bbf8c7e0f3a5decaad0e060dc25dacac70b32166c4d64bb38b3227aa4a5c1db064e016c590894b06b52ec641d859910552ebe475859911b52eb61ad8b2187122c825d2c3c7025a10aa3fbc38906b51fd63fa87f717430bfc6b44b9d8aee08ac33e4b9985ea0e3c1ad4b01887204ac5804b97823e107a5c9c2c105c50c7e2bb831e86c30d841c483868c1f183c1534b91803e003c0684b8f8cde07ea5c6c3b10cb12e2e1e08022970f36341674b858c7e198a5c1c18702fa12825bfc30b0e092dde34785f705d608ec5bac51f07952da669c8d850bd10e9e1d384748b9b17340a44b67833e129a4e3c11b02e523ee4ed89ab1262271c3ee844b11f52d862af81d496bb1134227898896af02d4059877887870f0c29f4b43876606bc6c283c88b3f0f0c070859e964f148c2c5457b8af6193a590c3930a1d097e12f8d8d02a12c7632c867109a92c262cc88e8960310ac2948575063d2bae13b861695cf17fc30b4a838cb219c23b7c0b3016a1dba104ca83079d060e0c1820903d52b1e4ce8597133d2aee2cb882c94fb165c46e47518ea2165c3a64a318f221cf62cb8792835b06840d6468b8a8a1cf22f3c3b114610c9e27783268bcb10e4563437b886a2aea141c2c70bcd01ee108868a809310e41bd40478ae601e40238045002a15d403d836114fa012403285e5141502fe05f828282b700dc0ad45df8412177a572c4f109ca13bc56f807100de2b14007835e95bf2b640374add8072069a56dc35d06b60ee417783d695a30e245684ad9801a003c569c1e500fa0d6a568c3930a212b2e0f2820d0a212b1e095842c958b161c2c28ac382562b06215853d056507e60c681f88e2f05bc38b4abb82562a8a132c2650ced2ad61158268956705a41734ab18a7612fa557c48109ce12820d8c22505720aba0bcc17903612ab617f869a955315642a7855513fd2a8e1dc842a9543122c0114a9f8f3a1e4c13b87de95330b5c15b82b28bc3) (q (ReplayFast.packedGroup 6 0x86411f80af08221eba2cec063121e08642c985fb047e02bc20887b88b2718bc337884506dd131e5da840d07e6033c3db898d01ca02bc5ad8b6b07ba2dc2211c4ef12be25742cc840b12b5103e2788c0b081621d21fac4ed134626842cc840b132d09961808203035213bc27684f10b0e16141a2859712be268c43b806308f606341328ac10c46047c487821904ee2fc411c84cf0bf613e4317825684cb0744132436d875a1442180c2031186165c4608599081622ea17ec1d103f5080e0d484ef09e20d14562820305fa20e42cb88370b32102c41442fd89de161413382fd0602108c4c28c030b2e102c4c1430189da27dc2cb859913ea102c4f042fd816a13bc27684f110da223c44d82ff0b2e166444c8889107e103c42b878304ea1fa2133c8e90b2e1664473840b11b1080e1a2859d0b26080c133847b031a0bfc556865b0cc619b4318836c8537157c14d857084cf06a427884ef158a13b41338831104e165c205882e84cf080c2ce8593035213c42778ac517322b942c28345016a018c13382fd0602165c2cc83f5107e18ac254855f0ae20a6c0678b6b16e60c7426386550c4118ae20584ed123e277c10c855708fa30841fc8671171a26d21fac0b509da16145f383ad08ea05a40b883f302921f4c4de85d10c7622f2180c1a90b3a164c101834500c602d4276830113f2102c1fc89e5137e17a431e86410c5e17546264301840606a42c2859d0b26018c27684f115ca13bc56280b517322e942cd830113ca2b641d680d308ea2dac5b8817107e603944df83dd16b5080e0d484f109de2b1410188150b2e20442058812840716742c981a909e213bc2768a6f0b0a15fc1a280b50c560fd423d818d0e062d842cb8ba517da109c48282190aae0fcc11f820312c91d0e1d885ec8e0713bc2788703107e102c2cc897117fe1dc461047038b2e13bc4bf8c21129619c21fac0b5068a2f942cb897b107e23fc10c855707ea1c0c2af8571079609cc57386408e071d0c575897887eb0ec41fa89628c5702d427784ed14de13c44be818d0c56261c1fc89670bd2190441f85ff17e918ce05a8bd50d3518ae23d8b9900b60d143158499098a26043fa83930a0e01fa315c65b0cca19b42ff81fb0e062fd22c9c59d035213c42778ac50c66164c3f8859716c21fba2c9c62b0fc60bfc23d859d068a02d42c947e9987a185a3f1c1a909e213bc562859d0c6621c42cb8b6110dd18ae31581a88c6713c41a2862b08f618cc17f886b0fda1fc42a98c210ce2185424b84c50fde29841fc87e30fd208645c6486b868a02d417f847b0b27164c316867106db0db4422c4cf073213e4288483f8456188c1688563051217841344755977e198a319c4ef09e221c42cb859910de102c435462b89da13c444985970b32221c448459d835213c42778ac515ca0d142ce87550c5618cc40047f5907e12f2319c59716c21ffa315c345035216142c384f115ca13b42778ac50b3a1d543fa884505fe11ec03183710c5a18ac31986150cda175455681fb099e07bc0e88ac1023e051c0a280b102d22e742c38793108f0a5c1734845868a2b943aa84ef1172165c5b088b6907f016c0dc8dcf0a211fd6470859716c2237a3aac4ef0b0e161441f88450eaa20043fe8c210ce219d430a863b0c622f4c0ea85610fe91d5617f847b00c60dc4316862b0c66185433685d5155a125c0fd84cf03de0744560811f028e02c44238755116a2e762c68bc0916b10443c948478b2e13144724845907e13bc45c88b5184219c433a86150c622f7c2058bd2907f13b45d888e0884f159c2bb805b17b2188c2138ad9030a2e74011459d835213c427784ed068a211441f884b05fe16742cb8b611091167627884ed108a11ec2ce8847099e19c430a8497098a21242058be2958b161417c8ac497a711f45e982ff092e0dc426280630ffd2f4e2778bbd9172165c45b4bb18b2e2f7420588de975b086411c4b758d820902575ca8318412b0e29d86729537159c5e94a4b95762ec251cc5e11569252e2fc863b16ea08fa0d4c327035123ce51c88bc8ff315b424c475591d613ec471470383a2188a2dbc1f303f516766e4884a89870dc4381849a88470bfc0318266835316743aa85770b6e06a441185970b32208460c8818835316dc0d489ab0aee165c2cc89a9056e0854219899a83532eb42db859d1732252c2bb83450352130c3fc85990c460adc561847b177a0634575806314960854219842312160acc10c8533153618b4338836f11e6133a54dc5f9189208e2525c577056e2ef42cc8aeb00c6188c3aa890d176a08642198ac10b16047c5f884cf0b1a292c54d8c13807201ca5f8c6710cee17e42ea8239028a09cc5594aeb92ba2bac4ad4bbd90ea2bac6054ac393422bac4cb47f98b6e0d144a58b990b3a06a42bb89ad056e085421182b30fd714cc0ea44c3918623042cc8541185622ea12bc36f073214420d4c5770ad62ed42cb8623056e10cc46188771346243c2c5847b031a08642a882770a56148c2938239055a17ec2fa82cb0cc219bc30082570932133c0d484af09f2130c4d345b78b3a1d542db87eb1072165c41b85410b3230ac41447eb975a252c2ce87550b6e1fe42bb834515861fac15b8bbd17e211ec0c682ff155a196c331866d0c62133c1b688f389f223ca5f8c82715d620ba5dec81115d6) (ReplayFast.packedGroup 6 0x49a626c21904ea02cc11d4c49875e19da38ac2bd025630ac29e87ed0772150421c87410aee085438a8be292f308642ae865887e30d6c00783f112f1311615e822505222b0c123814b05cd19ee33d80e7003a310e11987ec8cab360469c41e5919622e41da83470caa079210ac44504291c560b68714987f08646da4c3d85f6126a3ddc44d089e1eea10ac4ef042930d623d84d08e1715dc38587ec85f310e409582f9085930ae21c812b073a0ab6156842e984304ac0d5839d069e117a60cc18d0d85302e2fb85bc98071dd42674bff879a2e1438d4a47843209d45234b43831a2eb217ec34705fe2a345a1863d023e19bc17e82b2829f360c32d4079829e01e41128da297eb273c2cb888e97cb0d1c5f24bf191ba2284463878917cb03642288c6297c7003400e8978958708941488ac297bf08641d98d7c973b05840b18b95806e03420a7c543057a053a36bc0b30411053e27687410dae053c6bd41e591961e4c45481e51ae12da61a38b688d570ec43554b83887204ac16d87150e81195632a8d3885070a3c1414b09878214fa561c67304892a0e6c1841c92f3034446748f3876a112c6b847eb81662da2251c31109451e3e05988f2823b04743c746d789da1fac5ca407980f210e436b48ff87220d6a03cc0790b39065e13c878880f301e444785970b36273a03cc8ff17062b0c15e8543176a103c5f683b3068e065c2cc87670ed213b43a08b9d126608644bc82fb06220c1403c8aeb0566047c5a1497989da206c4bc855b13fd065e2078bed068e2b0c5da83b3057a150c3a7874d13de13b43a08b9d124608642ab8a8312f213041888305032e2c225c1c59b0b2e2b0c47f82bd0a862ed42078977076613b43a08347173a249410c855104ee25e417d8b8292f325e424f811f08ee360469f4b9d857a2f641688b9c97a70a1c1f44bbf8ace2efa5e4c4ed09812f0627684a6977f0ca425f4bb382da211a541c9e715061fa25c1c2bd151a2d0c31e8641023e18bc2ff8b8306e208ec11c805d015a062c0b2858509412ec6347856e975f18bc31e4ba992ea2dfc4e68d3f13d5233e0378164835f233c0d78987068e28025d2c3b31a7d2e760a782e2972b2e0c33984a0919f0ecc4674b8d834a129a5c1c53b090a1fb25bfc9cd076626725bac3cd13392dce1c5834f06f90ab61c8845e80f32e0c03c41df95d60ab20c4c0130312077c03f407980f22c225b8c05700321fb25adc54b0aa2153449648c585a203940ec489f8aa2153c44f41e583ca234c22588ca83cb113c22688c480f301e40f24b21857a1fb40b2800d00dd2c2615e8aeb0046049e09387ec9603220c34b887a95d708c4119802295cf015c02a816495cb0d1c631436186c20e1256cc7cd04ea2482541c47d15052b462a7855112212b1613b827b0f2d2b0e22186d7857a150c2bb86d6958309ec54f4a6f9a3a34541b48bc894730b441158271156a261614380e492f3127c56184a692c713cc5bf48ff8a8613cc2d6488985a2188c2b48285147121b66f18342905317dc32246558c8e19321bdc54b0aa224c20d4c65503520ffc0d48435077210ac08f837b084e151447f886d063e20fc204882916122362414c8891052166441c48899112300c2cc889b126222ec3ee494b82d6050a444c9731112248445d87cc91ff109c207431f89e20c7a213c1a9080a109a45dc0630ce922d6283850c884f109c32ac86d0ca9223e4e6859913b9221e228844d137121b631881a88feb178415644b98fda14cc25c47ed85660abc10581e48f3309dc13d87988c63151427784410e81164e0298342884f06a442b81a906f6109c1ff8a4a884f164c0d484350a8a1d04278842707fe29e2213c1a90b260dec21a8ba50a8a1d042788ae509da13bc1dc842b10da109c23d8b99023e0d140c683ff17da018c3188c21099e166427c858d13ce2ea43f181a702f612f233bc5f90c2a08fc3f6849a884f0ee421a842b0a8a1d0427784ed14de13c408f8ba5068a22444bd80630c6230844f88427124e19d43e9840317cd19d610c80af04ea35e40a346318cee19d42ea86310fe921b621a83b9068a22744c389f9031a018c23d84c305f60f5c1ff840713de1f7c065816b0fc605cc5ca486b8b2e20022c9c5930352215e1ff859c8b2706a42c9837b108b0ffc55d45938352165c1ff85928c5735142b74593877210d421585450e8213bc2768a6f09e2047c5d283450c5611ec42284270b3625dc446892500c6063410c82770472164c2fd484588f615143a084ef09e2166c4bb888d13d2018c0c684c50986184c17d866307ae174c0568146904f12140cb84a0903713b4382481196ea1a6a3fac06306e2051c3f6c2fb015a0f5a3f4c9ef1842279a3f1c435077201043c1c03d07ad0bbe27682ee8e0713c428746df8dbe198a2dbc2ff0c650996317866f155a16dc1b841a983520994277865595a20d72315c9f90b63166c4f245ad8aee206a2cecc1b175d131e17f85ac884706ec580440f8b62165c5d943f590b621f406c878684cb0c9c132430181621e4a132c1a904072c841ae41a9840606a44d585970b3226a4205899a835306a427884ef158a080c13288230b2e1664410840b1031099618081a909e213bc5628203173216145d28ae5068a09941fa847b081e06342118063098e20fc2ce859900c6102c2c9890b0bf6))) (q (q (ReplayFast.packedGroup 6 0x27bc3188975068e233433b82191112248a466c64d0ce2135426781d10b1a2e5c15947b1836209940f2888b031a01243a189cd08f626e41da87b11246157434647b184ca07940248743139a26e41da862317b2074408f89ef110e18c420e89750c9e0d1c5c7468d857a086429085ff047209d45d987ce824f159429f8489154104162778309020901260f2840f08f6053c0d88265024e079415e80490b2e2ed45fa8c51111a0a541d9818d0a461a3444489250b5315442d4468d829e26ec2a780f3124a188c2f08a38809311ec0a781b104ca0794095804917b230ac56883af0b2e2ed42d48924836b122c0da84be83631a342cb81b08e8701243d841b1836209943a188dc8363099415e88dd0a8e0a540d88c50918b062c6b1468d84ca079415e814f0d1a236a132c59b04c921e60a582e284cb053c1f782648feb18542fc8241047202b428e8c3d07ad099615e82650fd70b446fa42658b321fac0f28265024e0af43fa88eb023e272434b864d14020ed423d897912651fd620a86730566116c4e488eb1402227449985e108960ed423d818d043215740758cb10a42312c2ff825304711fae0f287eb111e012615e8b71025619cc3f682b30bc201223f5c59903ca053c4ee87b1877230aa132c2650e870af4346c0c9051a091a232c1950342008a192c5670376122419284be85f319cc0a5824684cb166c0a741af8426083c25e414f83ca01e45f381e5057a1fac132814f13de27ac44588db08f606340d7853d0a5614ec118822b12460a5417c897516fe2ab40958439085e196c1a28b990cda1fa426784f9097106be0f2814f1116099446d818d13d611ec4f787eb057a049c0d78b7f05f2248c5ec811f10f2188c2f087b085f308642ab85210bfe08fc11c80b304e61b443e741af83ca222c0c689eb08f61d3c4f782bd02561a345ec82b30ce61fb44ba89230bc2012455682190aae26e43a1865a829f07940a78a78831301741b841878432155c32c4049857a04ac15981870092115c0c4414f8fd609940f282bd029e085c295822b0b3a103c2cc818d052a2fb417f8aad0cc6199431f85ff178e08e40598bb3153d053e3f5826503ca049c2ce840f0b32063417c888f08ca24cc5ec811f0fea2fb40a781ae8feb188c2f082950f63148c4448a3888cb079417c888f0b3209942ce87eb057a291c5d987de85f307942cc8767057a2dc413287eb00f204ac21c82af056619cc3f682d3001a008434682f917da2f8c18b86e705fe05b4664846519311a3615e812b05661fb40c385e10ce62dc414a81890a521ec4615426583ca1fac15e8547081e29e423d87f5052a25d417f81b117ea0d1c346811f04ca2ea20d8c2250a8e0af409581b10ce62e0c2ee47f5844a079420785470fd60af42cc87f513ba0a5443fc2fd130d21e614a89751752053e0a78aac907f13bc1c34715844a0a0c09382bd0e2920a617f875515591fd611282bd025619cc6b1467d878219f23f5c1e517691c5631182d104fe17843fa856911890996326864f0c2a0992346c22516fe27ac159867303a2092426a80ad0ce218ec5ba467b852e0b7a32ac515093116a610c82770bda1b84249868d047212542b740f3843209dc07945a3864e241214dc32712d50a5627785ac852315746c341e587f2079441f8079057a15dc148840910521fac33d845b052a278448f89b513ca1f244e58215035203642288ae512dd0a5615e85770b3226fc49489f70faa274c06c844b042a06a4631834712f90a460f2883f00f20af42bb829113c2247c4da89e5132e16a41d8821512de0a5446a871513960d1c228841b0c9a18ec4bc88bd08fa1f2414d89de852b0ec40f2883f00f2247c15e829515861f2408f812b01b2272c22885a28523079441f8079057a15dc2cc89bf1252268c10a897d05222f7438a89d3148e10443ea429193ee0af411282911586091c09580ad16d2274a0f2c40503c916a62ab855d137507961fc81e487e32a0c2fa41e583ca20fc15e8c4507e2266c4db88d90caa248410c87cd15b21e3a1f8c83f03ca2ad462283f113da21fc43c88fd10a62284488890b068e0bfc0c68451076a16a434d4879907e079455a8c4507e221fc4f6845b03520af432a855708f619ec466821912b60ecc2f686590cb618dc326896910f22b4c4b049698766114445e841b068e1e9a4adc95b13162f943d748cd91660d1c5f8487f88f621fc4d78991122e23344b4855d076230fa4f6c9bb13da273c46e899f076a11ec4dd888d124a25dc2ae818d043236d455648fb8e2205820f2c40503c91fae41483f1077230820f2c3f9107e0af42bb8c45042a1c540f2865582da35ea0f2c59918d623ec0f28655120e2454487879d068e1faa47dc8fb11d119562cc8c6b08f6079410c8c6d148e1eac32a87c098db16644c7895f0cab0d1c32a4c6b91a626cc48e8c69932a1f1c632c21918bf09d43c74b85970a2ab262dc18d05fe2ab462a866298af1b0434d409188a2024262ac63f1519314662889ec98a72e1434d46558aba0ed432a45a98b52196a36fc6df15592ad615e8577042920a615e822501920a44123470b847620a41f043f18a820af42bb812b08721c542b08049077e0ff422b85f30e1608cc1f846dd8dba0f324b4c8cd15a625a23fac22b0fea2ad2048c979012131464e7897705fa267a093c2bd003a) (ReplayFast.packedGroup 6 0x256e2b48b0888af2aa422b41f783a607da2ecc4530bb1244655282a491f715dc15e83e091d317fc34a856e87770c1c1dd83d691cf13fc26f43c38aca0f0a46cc05700b20aca46acba7198207c465b48cd89da1282398c5750d021cc244dc8a5085a0e2c22f4731877e1cc2444c5f308590bbe177835a90ff074c15048798082127a3f4c4ed0d7d1eee0be81e88f63089412340dd8146214204bc09701b91e6610982d68f170804171820b841607aa388c71110911dd6072826c8e9b14e42174233955208ca3a1c2130a111bbe377889c8973088c398412988720f1c09484b90e2b23fc21744b9887212e4215835b0252356a053c26d014e14fa388c8af03a6239a377ca0103a6256236fc56907851a5e250853b09061214124868d8176008a345c2270452008a340c22d0d01167e2cf8d910d151a164468885089621f2340c22f0045196628485108c8b113c4d845a596ba169231dc977068e273a318c5691b31037e06f81d88bcb14f413445a5931611444c8457b8f761f0c22887bc8313152c0c444b9887210a2249c21b043223c222bc54d13850f8621f858a87930b4c03f42f9857a0be4122437b802e0a4217ec597052b22a413c8792802701241ff8012836315741da834708a216940d842338aa627020f2c895031a238a08ec47b099d02461c98a328027115c25c801303ca0244603837b0b2e23a444d893113b6063410c827707660f82009c049002608cc08e41b188a206c20f2c0490122165c0f282170a5608cc112822b052a04742bd82fd10b624744548c5b120d0bf62f283b30792124a0f2c0910b2e115c024843f057a12e4009857b0c76216c48e88a905fa063448381e509de0eac17d87170c620df231dc049057a179417e83b3079222e431cc4ef151118c61c883f308c1179646983c9076216a61f989b28af711ec461890f10ee26540c6855101e60ed41f9898e897301240b782bd0505124e1d9847b1152124c45c4457809205bc15e82d1050a0b82009c12b0026115a249c5510ddd0f8611c85fd092631521e4c47b0b510ede10c8c18873b159c25d434f88ca09120d8c3b51add024602482bd0362085c2958233044a08ac1db829502de024408e834f073a22644c189d9031a0bfc54686410bfe087c11c439d82de0e741f983b308f60f240f286e1031a062444e43c9887e0bfc4c3840d0af50e76441896b031a0bfc10f8230869f22dc47388a711a223ac17f847b0766155c3704091809226a44ae88c1121a26b423d811d13260d1c1f9898d0182024208ec16f087e0af4095811d17390a4600480d115cd0a0e14682e6836306c41f9804883cb314c54641b1809210fc15e834f076e05bc14883e103ca27144c18a0113b20ec417f8451079218dc6c1841d023e2f6422b892f050606c43ed41e5809205bc21f82bd08f612e42f28457023e079417e82ff110626c41ce88d083cb0af44b58965116e03042288555083a079432689050c760b4445e82e1050e1ea22f2c04902de10fc15e82830e2a15ec17e82ff13620ec41e4863d0cc22314556457b92d625943d4890508a206c225cc87f13b9115e024816f087e0af43f68be3023b047417343e180920d3c0b782bd087e04ac1f04291869e0edc4c689ad1352257423d8457023e04ac4c980c108a20d1c69f864d0c9e19bc0fd81d10c46243414889790f6e0a0c4604457809205bc21f82bd07c319cc3f68b2105ce04646b18be2876f012415e816f1af50e761d8818d0dbd0d3e024843f02de004c1d5847508c20e5c0248265875613bc28741e592f208643268685083a18fc08f88fa83630ec42ae80d905220f8408f864502c20bac38841898aaa155c4894013857a04ac15782d3057a2dc4024812b0fda004c03f834f08aa1792060c3b3076a263203cc7751a7d01260248079018207944f1859713c9053e3cc88a304f21e2a060c59b0092079403c8be6809307942078189029e11ec0608049045614f40f281b10b2e22340c683ef18561ec2118cc57047106260a7844308f60304024822b044a085c29e81e5057a222c3a7874d11b6248c0c686770c5a193433889ef0aae18c4346897504ca27341da83471372133c3f484f90b1a08c420f83d7023e0bec0c4816484cb03040f28049044a236c29e814f0886222c10b847b031a19dc338874d0e9e0af4095839d185610bc22b834504ca133c3f484f90461053e0d8814f01820124115852b042e07942cb8bb5111a249414a818d04ee16ec4bb41b1809208940f2859c818303040d84375831a2f6c34d40c18b360302118c233046214ec15e80c700460cac25c82ab10f1030606083ef029d03060a7844308f6012411582170a7a079415e8c2b06ea216443d88830aba112c1da86810cb219143268d71160203043c24375857a07940248217044a08ac23d814f0a7a30ac1ba8443031a19dc3268599111e272469c8631068e2fb21bac443114e23242ae88d108960ed434086590c8a19346b886970f22030608f80c10c71099622183d702ca0dd456d4049809206c60f2840e809301241f783b70b2e11ec13280490e8615ec0d8888c8af707943118bd903a2047c4dd8bf50c620ed44bb83470af634fa0d8c1b1031a0edc23d826500921d0c0f287b195a2165c4dd8bf5124a0ed407943b788f601243a18443036209940f282bd111627340c687b1076e)) (q (ReplayFast.packedGroup 6 0x3ac3ae84c90ace12f4334826d09f2181c06b8c3504fa03fc2df867081d705e42f980ea82f3016c02c8cf909623342075c3630eae006c00480590e720c5c17f8cf50962333a000c00114c22a1c3b4406194c21d5a000c001049e03ac03084b103aa1d72030c07500ee016402b80610a12042429d8a9915f1018603a8019037e016c598805515ee01640d58b35095a1d6c27084eb09d21b94030872e81d714bc2998075003206fc02c805715320ad4075810902f21c32084c05b00b204220bcc75b0eca1c8c25882cd165903ae5018075003206fc03b8059099614240758179035612c4384875f059a1c7a0d5cb2b099a2cd20bccb39099a2d22075c075003206fc02d8b4716262cc45c182550e11000603a805900ae000407585330ace2a62075c1ab04c203ac06b8001049e01d402c805702f214e429d83eb15322984243805b0ed21d143b0873f07ba2d641a3873300be1d3a0bcc1ab04c203ac06b8001049e01d40048019097e05e429e825d07d60b5c35882b916c22dfc0d3873f07ba2ca20bcc059097e000403a805702f106ae00081ab16c2289a0d5c07500b6016402b8433085e14c429c853d097e05e60dd8a9881d712a4127807702f203ac13081ab0b6a117a0d5c6f3082a016c58982ed00aa2bc400d800900ae0f641df83210356186c18b862515022c42130c0770c3103ae00083e500ee016c00b805701d6117c230826108661d3444341798002016c02c805702f22c6459d8b0f167a105c15441798002016c02a8057069a0aa40bc8aff15e6105c581417982f2016c2b1417980020aa41278017063a0d1c0bc80eb0ace096c1308887090e15c43b0417982f20aa603a805b002e016402b82a91532214407583fd0a7a10c43a242a980b6015c2b3825b04c2221c29c84310ae21d120bcc2ed095201d400b805900ae0f6419086210b4205e454c82d710a20aa40888a12863b093c17680010952005c02b8349063a18842d0817910a20fec0754179849a09840bc8b17082e2cca1a4c2ed0c3a0d221a6c24f162a016c58982ed00ae2c2c20b805515e212a430e834d06920d8c1b48b1b12f22c4230ec6270c3a0c7258dc05b16260154578801b00120d8c1b48b11080a0c5a2b1c085167d0006000856295f316cc0a04a878b6a1d3e2cc874e8ac72a1c2b38562950f16cc5b880828b67016402b82b08ac706ec25f853b04d1000602c8057050a0004158c2b705610ae602c8057057216ca227caf9164607d459b424f849e2d84227424f849e113c14c8562889f16d422749798036002439983170be70d1c37987448b6b006c00483ad00be2f741a1444f8ed21d5c2da807700b6006c00480570e9e113c2f9845d086e1bcc39983170e720bfc5a5444f80ae2c6c02d8b5316a2113c3a2873f077e10c22b1c57100ee01d400c87070ac614240df8b55095e2cba127c75d00ea006453081bf0e122cbc14c807500b2015c2b88b410a662a641278b44894b0ed41a389790ce2133a242c44106262a1c25240fb80b2016c07d4199890a06642524c3f858a066c1004c3d8b060b9a60ccc1911812a7e2cb8a9e985714ac2c1857f00b2015446c8205010530862bf851298330bfc45b4c078b2e268a234c51d0471013e234804e908f05c4423499d905602d44ce4c058f9e16643ef4bfd8f2206343e94bf7904202cc3ff4bf18a56160c46c8a0297df06dc0e64be58a0e37f2153c21b03a60a9a5f1c28d05bd038e2a282c901c51b7e36f802297bb0ffc18b4bdb8a8a15d421a858a978f16142c48204806300c40374bb3807201ba1efcd6907620f7a5d4c2cd043a0a825d3c3b514ad1ec624387b08757110c1eb40b7875602da5cec059041a37f25ccc2c305bd179629885e4972f15940da832b00452e3e14281bb03912e0e5c18ce1095a33925c1c4b1095e34ca5b5cb8f16d52d7e5c18b5e971f301409e8bf697072fbc09e8bfc96ff1d5c374818d0df52d465a9841716a1028e05180e4871f00cc06842f5871e0bd41974b7589da1432550c4e715412dc616082de8c2313c43084b6986a606aa51ac0b314692d7615b83c905bd2c8605a86169613086413b878e9103010444081a6960305b4161884695cb01040d34adb8d16008c05c824695b312f4569c337039912260d18bc88657122419584be95a30afc0d1808e95872f24289850d0942129c1c684810a12084455ac33d03952aa613f8d92811f09fc04749cd88f6198433789cd0931078625984af1a2d076e0f081db00910436086817295470b642c54aa18902137a544c43515452a0e0d381ca948f35dc0a14a39888635b2519c30d14d527b62c382de93c3086c2f649df8446358a3a8ca430ea1273661a818b03a208024e5c4f10a19270e036820691cf13b4382c30d0e091ec627288e685070afc141410588820412252c4f30949176621985d887030ae43d84107813a041a1bfc3810b0a0dfa4dbc8fb009126d62c2851293630b140cd8244932f127c41386f6932302d409b498f858a162a324c3b301620f2c3248d96870b015402d83849317015c02d842e8dbf1a0436f44838a0e1442183c483060e127a4b7c2c31bc905de21c817692d314ec297826a87c30b0c1f042338a9608ca0b3c2c302de059a4b0c3b3079905de0bb807e910f159c25f43bd87720ef46cf44bb830612ec27f850703d5191644386451399) (ReplayFast.packedGroup 6 0x39e21d87d1086a1624554892504f20a34073413588ee11ec53589e481cf26ec3e8892501b20e041238949045204840738135188117262cd89768b7f10ec2028a4a8b6b19144f745b389d229c22d4c5230a5a29da26ec02103c607a410684dc89fb166c27e856e8b4f13bc6a0402d8ae600b2281c997104e0de437b8b8c8007140c001449785fe125a125c2bf0495128e23f84a28b430afc4ef803d1551158e164816089fb152c27e89ce8abf00d40d344fd8a96153c2d444c989e21822260c3291419121e278851283e3007c00780ca83df07c45e18bab03de2eea170c2b705c109ae298853d04d504fe10d818d054e074c0fc813f047d11c605a8a11079d113e2a3898e8863074c5d4441b905224821fec353005d07d627a819f098107ce16182e283e307c467581f3198507c60fa81f119710f7e15f8aa88127024c577808b16c50cbe1ca832e84df09bc343409386822dbc0498b62826713f409943cb848a364c01e80cc87371f5441889a3129e19244e9438589e230fa1a6ca790b2e0d262cd888c86430bcc3dc431d863a0c843f380b30fc10c8605780b110810c763c0876b016a1dea18cc3b503550c063b9881d01661ff2179cb5706022002178c8a110a6063448f40d388ba034c03f40a9815204ba15ac4e50a06143212ac29708b103ce2a880f282f3169c11f40d188862b9a03bc009003228dc0d3407580ee01d428440018002165c2cd80d1081a1d4a0aec4f305e104f61d980b10795034612a828301a200042cb86fc8277074c02d805500b2015c0318bb717120d1c090872281a303441ff82b481a308d412a800100aa005c004805701a2057449a82f300020a4412a82350012005c068805500ae0574357831d0276000400d846300be2f741d683f3027a1a4439681790736131431a872f1bda06ec6ed8b5e827b015402b8c0917f604f45b742f3800208d412a805500ae002400b80d102ba0bcc11a8009002e034409d859b06310c7602d805500ae17245fc43198b8e1ac427680fb0c120cec3a586e314d6074c29d80f50e390bce276859b0c121b32178c44106260e12176c6b101ea012429d810884ab095415ac0010523166c365425584aa000400b800900ae05bc06582910b662f6416d83ad056a0aa41ff86ae856b0ad435382770d510ad613d82790dd90aa6613809318390a4613e80090032095435881a701061824272807700ea2e3c1d6865884fb13b4304425581e2277c148818b057e2aa4056827d02e6032412a84e509de0aa415a85990e761d944148734856b1cdc3a588290e550aa63a485990eb1095615f80f11552277c35982550a4a01dc03a805b00ca24446d281c315c2380a148cad101e109f615f80f11552005c004816f05e1095600b800902aa05cc21d80cc849f015402c82f2847b10dc21641ab868e300c20d40a58666206a000c0a50002289a069c57500ee016c02b88888003000403b801b16c20fe419740a58816017c39986b10dd2016405287b10ec2000402d8055001200643b484190da6018c0d58745068e2edc52281d30e4a0ae4069843b0e8213b45bf81a711a9034e37d86d300b6015400b80090e72034c05a8b6c8357017c39984190da6018c18c805b00aa016402b86f3086617644c5842d0e721cfc29e8449075a155407a872503a62ee45db836507bd03d615b88d8814b000403b801b07e60cba000c0a501ea29845138ad1000201342da40f5814a03c615c805500b2100404140eb83760732052c001009a029435880eb00021ac40528285009a01dc03a80090032073c0d380fb035503ae00480190ace06ec5068a82814b0294075829701e205c451340f185ce0b0415b8082814b000407586fb0e1e015400b80090d72214413a80a50da6032c0578af901e20b6c0408b6481e3015402b8a5901ea022c60040a581d61c3c00b885115f20b0c05282db000201340e7818b01d61bec35c827500aa03c40408b7881e31bec35c82750432005c07880d9047a1cfc2fe83ef0c7e1ce41488d8b08721d12075c07500b2015c53081d515f214cc54c4001800203ec07581c580ee01d40d5c50916e903ae075800108fe2a6a075c00101f601dc0e280eb0e862dd2075c1c50002150c12a80eb010606ac12782b70dd21da413e84ed03821d04173851308e21d3a12ac07500b2015c12a8a9884fb015402c844f04fa2bd40f78afa84fb07c40f98b24838b0714000424f89da07fe23f855f097e13040e08570838b015402c85b30d6e020a0d5c1c3179103ae02a80590d6d000603a8019000203ac1278053038a06fc57c814100aa002402c8019057206ac0d384f1057608120d5c2b90df61ae400b800903920b6c15b80a50da6032c05781aa838b014c1278af90d721c3c03a805500b2015c54c82d704aa0ae40e281c30df607fc13a86e916fe32d465e81f1174509861a0851084ab14cc558424f80ee01d414c85710abe1c1c1a086588357015402b813b16be2dac2588ddb099219ac2f141798012005c065885100aa015c38087290d8a1ab437880d91411044e219842e81d7298400080eb01ff139434c40eb8ec21da403b80750012016400c805717b21ac439286e903a603ac5bf81a7171e1d7428484fb197503ae02b8bd90e4a1ac437481d300020a143ab824d046a088c15f8283011e2aa40b481c3015a044c19386b90e66))))) (q (q (q (ReplayFast.packedGroup 6 0x218604e88538b621314428c597109f166c4f4410b850e0b944278bef0422042a427c0010e9a1fe21c8ca8907221f9a420c10703b11ff64f6850c8ff3064416f47e7877210d435bc6b7013e10ba3f0c18d06391ece00088b500fd1a9e418889300c625f232fc4e509fe142a195c2d505c30e8c03f409d8ace00040dd82e106560a1404e8625039203ac01a81a709161ec21f8c5850a190c9635383d685c300041428625171e03ac01a82850376159c1928053013a0b840d3411587720452170c01d045a1dd20dec1b3039906b61f88136817f0b44170408f837a221a008c567017e0b1c11180010cbe0044140808f037606b4136832b01c904562a285750fc60452211c2d1050a108a3c8c5971061027611183df0f22027413640a7814e1dd23d8c1bb177d05e61d880b502f11e4623289de87830f04093478d844a0adc6b1828d034219cc1c080cd813e03320efc3c903bd1e2e112828d13611e066f882ce8efb05cc141477b857e2f8a307c1710c1d1c7e0b781f283d3074c2104185830a07a230ac2390bf619bc38f89ca89ab074c23d8a4f068e19c46248b1c86d311ec305860d0c2a17bc337849b03f20da426a4773852e18923b5c5451471183e14b82e488430d1c1da81210c1e1082025c6690a8a110c15e804a87e304841f840879796021c68f40158aba09d400a436786ce29ec1b2836b15fd1d9e6cf81648ebf367c04d46fd8192197a003c0070df91bd600386f48dbf001c36f46a7800e1a9a06dc00701b5189600386248517001c1454127800e049a001c007000509be003826e8eb7001c4304379800e0de2069c00701a51d560038b968ea3001c5f2474f800e2e720efc00703bd1d360038dfc8e97001c5ae4749800e2b6a281c0070a0505de00381768d2f001c34b4731800e1cc21e4c0070791167e003859e8d17001c3454681800e1a02232c00708c91cfe0038aea8d13001c34446e7800e1b9a0d6c0070359063e003818e80ff001c03f43a1800e0e82011c00700451cbe0038d3c8e5b10fc15e8a7f005a004a395c225052626c2394c547058e00b2391c0ab08591c7e27c811c898f131c5d842158586085228ec18d016a362c31e86410cc217fc11f82410a3a1fe2385c0b304ea1b2a151c2cb05451c060398700806f01cc364803707ad0d3e003834e8d1b10dc3be40c5800e0314346439d837a0e721b3c36715f9048e2778122809700b4024404581620e0a00ac0d904321c2a003ca43002a166c00340158ece1664003c751008a012c1d68343002a001c19385c717b916ae21a85aa8e3b0f7460a470f81920b1c1d5853d048d17c6186802a827f196c3328df10be217fc09f470d843a086c4504011803e004432f81ad011d16c62cb85b08e13060c10047078b2e1fc2380c0630125152e2a7854a8dfb34f41eb46df92b61b7a37ac3c7078a008a1c4c6f507122df41b58c608def236c30c894687ab04641ea80ce8557177c6d7826881530aac05446f186ca133a091c54502451bb64c282708dcb06a40a541e19a4a078466b46e3909609ec3c3404f90b2212413a878480530014014804e8cbf0a0432f4497851a25ba1c1c2ff0eaa125a1bec38300760df236dc0b507620bfc36e4079876a048403c432185e60c8441180af11851b3617986cb9422362a362c6c517ee02c405788c08d8b1edc3bb80b50f210f3e1e78a2b0c3112ee29d85330a6e14f40c284ba8d6f04bc217454b8aa2152c48a46ad8312157449945ad8c8a27721f4c3e90b59039e22180e68b5313b45614129803a04a222bc43d0b510cc66e2891085db106417640b789de02da195c5650655054e2b58456829710d4198406d82a601b2098c14b026100ae273802a808f011c06d8001159e15f402a8579173a08145524697858e1a5a117c4f10f15029e11780a68253002c09442f9844a0be225cc5470971115e2a584568d5310dc5b944f589ea2f32213c4cb084d1a9e01e8d8e8d0f0e8c335c5050a2119a627880e28b5b012427b85ac8c4b272c31284868cb3087451245db8a8a176a1d3c43d074d195e189881a8ca70bfc1d880b10db518d605a81428c4f12643608618889f0eb4209415b82b6113a312c38d0582218416f462189020c2e1858a6a8c3b05ac06c82288c33086c11f41bf841e06fa03cc34700f2133a1f4c4e90b5908ae168822b07d1181e4278a6110f511a60c6865d0bee11a424c45f387fa14e45b445e3872e00b43a145bf898a29721b3cb4f06ce2d321c4c6f518b10c061808389016202d43c643898f6602bc45f410b821607621acc38906b112960b1803702c1119e01e803902c9102617f8bfe851702845c540df851606dc16a80de87a3134451182a0826b0b042788bda8263027c098406d806e01b2073c0e7026a10141f789c8826b039c2df8441086a10ec2c2813512da261c4bb83b50812112c3d5816b14c2241c6b886470cae29b42334135887610d41ec845b026a039c2df83d30b120f441a383b5080a27bc203844b1a721f7c326865302d6191c2ea8d7112662aa42ce80af1b2e30dc0d4895887a310144ee4229815e09d40818c0b0c2d04d607384051401039e21d856b081e10d4220843b01ce166c31d40e78ad616fc1e883d3088210d421d85850b92166c5fa83ef080e26ec3e8813501ce237413d80af0a1a08a427c84a5124908a614282031849) (q (ReplayFast.packedGroup 6 0x1b9c21442f985260afc10442f3857e0a34141820905f20bcc3c641278aea22b41df812681c3088c2b38281037609b42a380e10cfa1192164c2cd0cb10b1e23b853b118a1262125c2930d16092a04fc16f087e059c04f809a840313dc100424b8e9200741a74201851a0afc2a3819b0f1626c425d820081870684061824a834b069425142498582211a025c5770095081e6c585e91365064e194875482b713c40cd8207070a151c0c9818309760cdc25e82490f6a056a089c0f302260b2404e82c709e207d40cf8b6709ea172c55a8486858f03cc264885301e613c4183411381e6044c1d184868227044c07941938e12072a089c4c909e20b0419683070225003600681931385044e1c389ca8217144c1a0823681e7044c276860901e6044c08585970a8613b44db809d00020c0419585030016007c094849500020b1a24ac56b0b361b5c2ce8bb517ea1f44385894886572c04079430181e61a0c089410b89da00042218a33061a042c29c832b06f10b1e0d18696848f0a341634113822603cc123843f075a0b0c0b7871703e630842f1851085df0ecc52b40f381e60eb42e380f307fe03cc1d6809d060210341774301822603cc31c859700e212dc04e8495092e13342628300899b033c353876301250c064f98981112e269c4fe88e50602063417f8810892b103407942ef8ef61e343cc851081e70bbc1238a330a6a13b42cb80e70a4a091c177830d1782062c51984770a7213b42038597022604142a2809d0ad612545ba83ef0e820f5c26c87e70b361b5c2ce8bf513760ed407944b7813a24a4262892c892f09dc14a44958b122dd44da83a3070f1d0c430410589de0ea41f78441061204141c382f510d90bbe177809d0226165c19384710f1a1252096c12d18851256067856b0b3621442ce8abb176a25dc446876f098a018c2d88093176616a2238c053052e08da177c113013a0bbc141828d138e08da177c327013a044c1238b750b8e0e34177874308e209cc14b88610b121b3444d811f0b2e166c41688dd124a25dc44688bb0fa111c611b82df05ca014c52942478226214a11bc1cf039a2a54108820f0ff902a605480d5048d044e11b83ff02250b1e06482c70e1e091c18783030d15044e04e811308e2012414682c7041111c604e823702260fbc1618049041209cc47383270b2e152c02484430ad6166c36b859d0b62103c4bb8949111a1c340c6847b03a6097c26a80f3023e2fd41d782ad151108de11b83ad0b8e044c11b8497022608dc1d6809d090610341f9871f0b2e0b5c00988e1125226fc4d18b090fa908de04e811300920c9c58082c304120a3411b84ed060f1ecc282850c846f15ac2cb859b0b3a2ed42d88977111a1f440c682ff060d082616f82d70a0e06e456c84828227044c04e8283051a08dc10482f387fe05ca104c283041205ca11bc00100a607340dc82e10cd601fa104c77b057e0eb442384830f1a0b5a0efc51b0935044e0898bc910360c1418882fb00021a1c47384ed16ea141c304823703be15ac2388bb483bf0adc0ef41138412044c2b5885684af0fc423680db0a2508261048845022508c62cd88088413095c10c827702260c9c2b583ff0b2e166c2d8840f12ee223423d8063031a2d0c07982310bf617f41d782fb0bde18bc33785d303f2082426783450c7610d444385aa84af044c1ff883c841313e42668256822708245f982090226165c41141138412301c10483270ad60bcc24a8277175a17ec3378597176a21dc4d5895f075a018c23d8511032203cc27c8847075e133c3dc8345068e19d44ca811f0225125604e8597121d0bce0c6893484130824435820915be1254193820904ce15ac2cb859d11720eb44148191108e0bca24ac3270412062c2b58597109622e42ce8063075a14440c88847019e0bcc04986c91bc60d0c25b81ca841308241938707013a12543c8821904ee165c40a85bb10711c1e1048791031a1c1a24ac597101908264ad8495016a09dc59085fd0c7e166c19385e904ee165c104898505fe25e24c2c96707e625da24ac0b504ee2c842fe863f0bd2086413b8597189e12544bcc5b107e626fa4b6c2e10a21256e193895b013a02d42cb8929126220a4483495b813a165c42d818d125124d62cb88768983159426040478ef61434023852486e32ebc1b84915816a313a443c42f015a047c0a3483d813a1b5a023c0470a251dce06780928ddb086c0bc44718ad6165c2cd856d0b3a2aec23889488daf165c2cd8924894f0adc42342458a8e066c3958293070a12ec122432d80021dca192c505065a12f218ac6ed04d10c1e13d86d68217002c18a84a7060e150c000849f0a7214d42978324813b042c04e800116ea221c06d85c6865702f41d5410b813a00041428b750b8e0cac16f810b14a60b92280c5011079236617085128d9b15ac5da856b0b2e166c2ce89490d9a273a46ac3950685142e197850a917f23fc0d444a78002129c250831506f11aa6354845e873f0e7c03f472d8aee1cb2444c00f065d027604e87eb856e1faa430c17305c5027604e800110c2222416a828512de22fc42382e702d201fc1d28c210a2614442c285e3072602ac21683ff013a23542628597106a269c3ec89530c92275a46ac597073522fe000858703221d3428648b5801601ba444c861110f0a143fcc3ad0ff1) (ReplayFast.packedGroup 6 0x92a100c3d9040103c60c68368819b11c406685a90ad607ac0668b5b0ade1a3c2fb80110ad6165c1ab878710b61fc4094884a819b2d6c2b7868f0bee00442d483ad081a0fcc314807101d20cbc1d68b5b0ade1a3c32e8597065a0bec066887107ea03c2066c46906b61e4c45480cd11950cbe2cb832e86b711a417c435788d21672197c7d5106223840948928865b1c6c53389fc864b165c45c43238b2e0c820d6c0af03590bae0b98a64817f0a1c05f40bb90b621c405d8876837f24a44d187d510621a9c2a8856f0d1e0bac0df80ef137d0c1e17f849c85f3200403188b885c7084c17142c78902139c271850115410ae61d889e0852b0b0c14386d085230ee42d581570559091629c824507550a3e1428b70851b110c00580c70ecd027e45a809e851705bc21f82c30e250a2606185aa813f05bc21f809f0ebd09be14386bc84db0b0c14042618ad6103a121c0b50a2e2ddc2b7420987661482061c1f10185081e2b58ac1052901160228515098d06fe05885cf05d6051c09e811f0bb2274a0d1c4e509fe30420d0c56f0d1e0bac263881512ce03bc3d5412f937a27444fa8ba712f501ce039800b025d066e3e283470f51065617a832f09c105de23388ce82bb166c4b8415b85c21c0a0aac1551226156449541558ab615744e0403984da00e2093c02b022503ce35b88ff01aa10aa050c0a113e9035e24d869b08f227ea066c0d91701032618785aa818b000c26f40bb8aa2131a05cc071012502a61cb8460814325340e9889080f31a9413c86d880d704ac21c83c506ae10ba023c9a902ba24ea017c48d09ba00ba013c6e903a61c9200dc5990f49005e1e9802c80230044206801100a60a3400d80170e56009c0238622804f004400b801b051a17740138380808f17840e6402780a60a3405c8236802f004415f828d002e364c08b82e680370afc146854700360ae401683070c51006e15f828d0a8e005c530802d09ca095c1488a26802f0044029828d05f208da008c2bf051a00444b7832705ce0b7c1d686090992171c20581690a2218a42c284f904260c940c580bb008e02a4013815b002e063c1f98d93015a0284215806b00361f6c3d487b710521f4a00dc0c5065a11ec03c8829126e006c40940799042264c49d895d00f22632062c899106e27d44e289a90ca6260a035c09d0b2e01ac1cd8a1b0cb6198c336863f186a081c43b81d3127902ee14682bf05be00441d68511042618a4264896f05ae0ffc3c6404787fe0332013c3ff0021006e324896a80230afc14681bf033600441ef8381051e082416f4011857e0a341308a6105ce05cc0648413057e0a34173826102e605542a3802d01920c9c53081bf015a068c0cd818b002203cc20781eb176a20a45f64011837e02b4121826114c20c9c15f828d05ce05cc05d80c902aa151c01680470af200440d18195004e006c24784b9075e0a4439c87610eae10243994027837e090c1308a61064e0afc14682df05ce05cc05d81550a8e00b402385790ad2068c16a81a1032a062c06282e1051605dc36f826f064614446fd834309f20fac02680d7004e103c0f5888f17da0d1c144402784c20afc14682df05ce05cc19381bf0a8e055401682d102d202b42cb80270b820404070c59b0fa1009e0d1819b0cc219bc16389d31126253c4be84d313ed00460d081a30a8e004401380e1024e1ce43b087450eae1ccc1d9840886a32104172402f86a200ba130c1bf03360afc146828f05ce0b7c3be835b041301f4104875b04c208da1c1cbed0b2e17221bcc59913cd0bce19f81cc855b0ab421542278b321f620bbc2f302ed06fe14682bf13be177439082270ef6072410481be86c319142da85ad089627221adc3810092055439443558b321f521a7c59b11f90cb641789d1129a19244d0432b87860f04011432593be177416b431792660c4e2cc8922860f0fc406dc0db05bd0c065ec82d101460762179c35500fd0a3e15c8082850705cc1724131826212bc2588d18826333542568cd881e3319c62e836b170102e615f867b051e07341078283032a090c4d8803d017203ac07882f908ca01fc0988672858b1ac4312406b80d626aa066c3df0b4203345ec429390ba21a43f288670c921dfa144c6ff143506664de89d108a227e20aec1d310e901f603e82d680d71f7441c89570c92276a01cc48502ba0c4c22084f307760d8401c8007033201aa140c575144109b618985aa84970ee438a8a88848f08e428c856e848b031c05e8378845f05a41d342258aea1a32100c54f0d5907ae2d88be6836b122c1ce412984ea1a8a00fc01f025105fe14482de82b7088c1e5413b858208ba083c551043236542b7405b89e2176a013c02700b60b14122405b804e1e2c02d40c38fce0d6c06a839080b7009c02d8565065206d4162838502b6120c0f5405b804e016c2b584c9082500fe01f831680b7009c0cd85470d660a346b18201048e073c25d817f0801009e24481130186159c11181bb050209a413683df05aa0a0c0568107064a009c3d8832708ee016c2cb87350eb20e0c39d405b8506030c1ef8281064e06ec111856704da041c192826905aa009c02d84230dfa1f9c2cb87650dd61c9c39a86d502761d1a061c2f305260afc07880c305060b7c125802105f208941c083c905a61fb4098c50502620fc428886f506aa))) (q (ReplayFast.packedGroup 6 0x218c407818d065a25541ff893b0c660bfc193893681af09cc06487eb14c206f406f84910436052c3fc82cb05aa0ffc11686190bf617d42fe86611be218fc167804701ae06d403f40d792de035c17f832707e6204c3d480ef12c908b64b78a61049a062c0c68b8f0fde227444a8875064e0fcc11984790c0e1b6c437414b865a03260de80df04e603240a58a61058a0044116859d176a02cc602422d802216745da840f14f206341938bed05fe08b428f8374844f16644ac40c994c203220bfc2d1056e05fa0d5c2270f9503263f58261037a037c139809181220a0c063c2d511b205cc1454091864e0fbc16182df05aa01fc17380c706c2116c17082c50a2236bc27c8091081e2fb453c888f08f606ac1a383b519fa074c4a040c78886007c14880c7060603246ad41b580220b145c780eb0a0a06d42af42ad867e0f5a145c58705cd098613981bd04c20a0c16a826989ca2362130c54508860b0c0164231834e0722064c1b305e5031e06380c8814f14e429e80a68147028c10f422d970a0a4a0dec22d0012124413986b1037904fe0c6813e845b09cc24881d700a6101c00883fb04aa0c9c1628bef05c206f4440859311121442115ca61176908964c382ff135906f6008805304aa06f40d3421f886a05b20ebc1bb00a607320d0c37913fd05b61dc82ac80bf017c00640df802205b41f981d70342037c066821f04f6165c06786e306420c9c0068c1305f2024a10fc1d70342037c066873d0b2e1b8c3bc87b90f8206340bc87eb04361e920ebc16d037f09cc4b741a187fe05b6008859701be15ac2cd859d04f61f4206fc011081a037a01ec03d034d037e2cb840702da033406f856b0b362fd42ce8bb51576147444640df880e05b4066809d0ad609cc0df822b0342037c0f1859b0b3a2ed455d888d129202d40c683cf0c4e0bfc23b847b12ee0ff420741bf880e05b406687eb0b3615ac2ce8bb5157622344dd8949031a1bb20b6c16d0586087a0d0c22d036618c2062c4e5018903c60e980f1054d056e001815a833b082c0c182688087019c0ce8051061e031c0214197803a08b40d987748177004405d81130002052e27280030a1902ee05d814b04e625bc022414b8176065c2cd814a832f2c04022414b958a065a070c52d164d027e145809f1b3d02ee05d8045029619a4243834103ad02ee05d80450586052c27880e1139613e42cb86d70aa236f44e6869281c313240a540bb808a2c040838b5b065a165c05d86d70ade03842b5868f0bee31345da414b829606842cb80bb069209841db86d6834301141b6871f0426004c16b414b865a165c0a580ba82bb0b040ae407987fe01e2022c327008905761128527000616ca0a5c349031a0d5a03cc35309d20fbc18486a9029501160088079008a06842628113020e05720d0c07903420114006818b037e086413b85bf02ba041c2cd86c312e506fe03c8045069d01e619781a1008a00340c581bf046209cc03c8277058a129c4018903109a23b409fc13f143508c60d08045001a062c18c8597120d06fe08381a1008a00340c5823100f209dc253890111da11e43138403037d08c60d08045001a062c18c89010a9a0c1a0d0c325008b011426281a10226041c42841a1865e01162cb8045046209dc10381a10dad08c61188c1a832f065c45042318342081a022c59704620034022831d03160d5e2cd856b0dae08642df86c313d2041c207431d899200340c5835706b6041c60983191262216c50d80630cca2f2c2ff829706390d6e49682190d860cb44fe43578b7e184c10d82190cca23dc2ff84a7063b0904057879c808b165c05d83ff081a0112183c62b0c2508c62cb8231098a044c0838834846321ac2cb8307063a09dc13d876d080608c218ec86b0b2e00340c5880d063308642a888e904710c1e006818b060e09dc13d880504621db417f83f7093a201c18c8662860f00340c5831d101a08645d686c30bf6207c3308306863b00340c5831d046215442cd84c710310c7640682190b7e2eb42fd8661093a0bfc0d1881c863318fc5d042eb88a20c62149c2ff079906fe40180b511f101e613b827b0f29003600685a90b6201e426285970226003427286bf109d041e27286be80f306fc2cb8079001a09542b58a4b0b360bac3e88273050a02bc08386d6837f165c00680790ad6166c525888d037e09543e841bf831a09ec057846904821a3c2fd856f0cc2195205dc59b11b902ae0088c1a80f315ac008859d001b06841ff807913be033c3f58b8f017609cc006809d075a0db430480711842073c31481910b0a27b426b874305ce178c0f7839302d202ac18e842d18720cfc6188c3b06ca0a4a05dc0bb0343211c2c3860881770ffc03c8285013a277c2d480cf01761d8c61440bb80f2277c05d8285013a06840678cc50fc230a20d0c079013a277c02240bb850a003627886b10c220b045b8800d05a21a241058003074a1c0a022c597118622e440080450f2501e60d080790ada02ea0d0c0bb019b09cc1624079819a0db428284ff017609cc0e781c91bc617840f781a104aa01e43ad41a195f20b7c3a88190819b02ec00884710b2e081a05dc32f099203341b685070176129c16b860e8177165c00883ff0b52033c0df83210176303c0c683f3113e068446140cd89920332197c113065b1394304424b886a) (q (ReplayFast.packedGroup 6 0xadc53a40c9843a10c4166860b0c0a2892017c9ff06f204fc0174039850a2992017c7eb12a220cc017897f0022238c10d80c901be17d46f885fd0ba600e409089d50aea047c3ae89ff0b32279c2ec840d00850326419801111c602bc06487d713fe166420189e681bf037c44a87eb12a20044471821b00aa08e40c5818d0b5227c206fc2c101be09bc0d040df8fd6254400888e3043600bc4bf883300aa1f5c05781370bea17f46f885d30072047c09089d5026a269450b89c10bb2068201cc2a3028500be00880390ae61fac4a8805511c600bc16080df13aa048c4d280c90d95037e01780390eba0572017c7eb12a2238c10d80df13e200e44198055005e07940a885f51be2055c0e885df04be0a8408f81210596275421b835316d22294298853d078e0c520abc0390fd6254402a815713aa17cc1fe811f02ea2a44165828512d1055e3f5895100aa05442fa8d83007213a441981211522055c2718345083e16444ff415780aa1fac4a8883302422a4416581510bfa174c2fa8d830bfe086c01c84e908ee14ec0ab87d7050e2f4c4b489c1032a05d41da8c87083a0f6c29041578fd6254409080af12960cb44f340df804600e602a87eb12a227ec008815711c605f401c818313e21d7406f4183912a074c47181e5186a1dc40a840df850a18e411940399066055c00888e3007213dc16087eb12a201545b8861117260a1c102818b02d21f5c02e8151015e037a0bec9fb02fa0a3c44a417d89f227fc3f5895100aa074c0be81510bea163c3c0417d831a2dd44f8415785aa00e43f5875d09de0e7c0ab850f12a227ec44a81d313fe20cc3ae8743031e0e4c1be817d086e10f44ea8dbf13ce113464141578eba0b541cf82cb10661fac4a880550c221c0c03f818b031e0e4c0be8a9102ad05f608f8121047a275201cc9fb0fd6254402a875d03a205f4471818305960b546d782cf073e182c30687030bf219bc27c8137186a02b4064803913e1060e3f5818313fe16644f384570e3209920c1c7eb03060a1416f85e516e215f42c1818482fb060c11183df04fe277c0be819d041615a41a841438286051c0b48063172622520abc01111c504fe142896e82371d8c05d86c481f7156c2a98932804703ec1968022808301044664115970e04da072c3b508a20262063c2cd07a102f66bd811b046d029614c82c480b30a642a084e504ae1d02020c0c7014a00d4020800f02fa01641d68acb0cbe13941f980e480b3029c05e81db00b10396285834280b3016413440c78a8613b406388fb014d031e05e802b0676171a05ec0490f75029e0be81e3056a1eea052c17d0022069a048c4f105820814308870309c20dcc5e74061831a0182012c18d0049021e0c6821b08f6047c1de82a70cee182a030c011114d010e003827d00470a14119400b8b0a095a003c285000e002c030800b000e010c16a80228087021c0218051050a2dc40ec80e5003a08c2043c043050a0732021c00b000e0a14021806192de033a021c1b700470a14530805512de0e8412682a880170ffc003ca6108260a140058a610086001c2a2805500460c041a882d500fe072403082c3064e0b9c334802d12da00c40ab869f072e087c043809d1a420d2c2cb8684810f0a1404881ea80c3008c142800b0086001c063835080470a140058043000e151402881b3036e0184168825d04c601fc05282c3017a0cfc011834105ee29841428055064e0b9c4b6806d05220e5c043809d06c229bc5f640a5850a031a030c28517320a141414043850a0182003c54500a2001c0d980430559018633c87a0800f0cfc003400b850a03ac005405f97fa1e12005c28500160732021c531014d002e530841300160a14021828b0459010e0d9828500860b1401e81ce8087002c16c854504c609740d982d102e61dac221805f008613ac39780070a7e0c0c247405f83660a140e78115027d002e14281cd14c2104c1428b71050a11b4005826b036606d40e7400b850a039400581b3039e2dc40d3405580220152013c0270ec10156030805504e6075a02ac1bd038a029412481bd08322984004801900aa1d5c0d3805e814b06f40e281ee80c30a3403081bb0ace0294506428d837a01840e2c0fb038901860088055037a1ad437c827b00c106f600881bc848b0c34122849e849b0c8c362419f833e16a20dec0cd049a1034126828d04fa15ac02a859703790a3612683f3049a09f43f58273049a25bc530805511be26f4417894d04360cb4304832706da27d4050858513da25ec210875b13a2063c1c9872284c3018c049824f9bc6304c0e7424d84e607bc119c4ed045a0b7c1728a5300a62fbc46c422d85aa23620dec1bd11c107be530805503d506f63ea827b13f106d60d38ae50f0504fe0d38add051903f61aa87c881bf35dc0a440d1906e02d44d440c9934a02d441940b981722c7c07c8c46817303dc07e8b0c80ab004406f80b914c2015c0de8bd90e4a1ae402a87610d6211ec37d800109222dfc3748627027e02b405986d30e720b0c068405580aa0b0412740558022000402a800900b2006424886e9034e07ba05cc273037a03244b78a610022037c05c814b87fe1b1206bc7ef015e1e1205cc0c9099209cc064896f14c206f400880df01ae1ffc42483ff019e0c9c45b80630171035e13980c912de1fac53080df01ae) (ReplayFast.packedGroup 6 0x292c0c68063015e024c3f383450c520e641b7862d0bf21fd409480df0ded005e0308858802b0c9c0d083ff07de101420380e7002a16640a78017046a10544e4836101e6103c49983b50fd615cc27289590ed606b452540178a8a16742078933057e005c1ef414f829e10141ff80f8829f16640d083ff07de10144e4840f0c3a15cc272876b14950056073841503420ffc1f78405137227ac1da857309ca053c491801111b626e41b080150ed602bc415414f87fe10140a7805507fe1014272857307de26e41da841503420d843b587eb105606b44a340e783420ffc1f7840501ce25d44dc816b036e248c00888db068e26e4265841513de0d8422d855501ca0bac10d858f128e0b440d48d2c836f06c44f7416b87fe101423b847b1466278a073c3ef080a16644e483ff080a03e42258599099606841ff8405080e08d4073876917da292c1a38ba7034a012c326864f13f22564323866f03f6086c47981d10dde03cc308818b0c29039e2258599034205ac0d080af07fe10140738bed113a018c2e68ba681cf132c20a83ff07de10142a284f10582080c5f6845b01ce0d1c574858a8343101c0d0840507fe30120dac241047e015410c879a8343166c0d041a589da09120d0c40707fe165c3e8419d861a049a0cdc5390dbd061e3c98a31081606820c1ca61030505e60cd87da82ab21e425040a981522464287412d803a04b2098c13103c101860308926820315541d886dc808b03b402280f980221672027c0cd009e03e4080827504f2053e00888da820301543e78ac500221e2207cc405019a03e413a804f04e615c42b087bd0fa2152436787cb0f5e0ec40a7810104a609440bc81550f9905e610c847d09f6061c33f86a10cce16541ee84b482ab09cc02a86cf0329053e13980550ae215840744101809e033407c827504e6015436782c5046e0c9c19f83410f4e00c41c486290a2614441c9874313d903e60088273019a013c02a87890d9e15c42b088c701b20b1411b8327067e0d0445980310c52144c28889ed0e8603a41c98388819b013c02a80cd01be03e4080892281f3015413d80f8820309cc02a86cf046e17ac02a80df009e004445082730d9e08dc16285710a5e14b429880cd05ce05cc19f821514d623f448f82f102020eac0a18341016620a43148920820302b41a084050c52106c0a140f98022228206fc5990022037c07940f780aa02ec0a740f380aa081c49940df8022037c0668055125222a402a82730d9e0b1411b885b031a10141938341121e241c31480b3105224c206fc01104e6171c06f85710a5e0cec53540df80aa037c2cd88a681bf033402a827b0b3224ca06ec6ab1179033602a804f0f2e16643ce404f808a06fc066804f08161dda066c40b019a013c02286390f510336066804f008a0374205878481bb0d8c02781bf04e6018c008824f08160ffc026404f8022011402a856b153d01363628772808b0fcc008804d081609cc0228275009e0b14424404f808a01342058275037e06d413981ed07fe1b14067832704c222da022c04d008a06fc20581b500aa244c45380af01ba10ec079892703ea195c027890500c601c404980f70aee037a07bc657020e229c47a821b120a24bc06181e9123503ce21d8055037e09cc066804f020e18e4497890500e211ec031809303e203dc1dc80f3056e1b9432582e681ef241449789331226246c1af845105d60d1c27c8bd71232144206ec055009a102c45381bf036a244c139890d01ba249c07b82c510b103de077863d0cc2018407b8639120903de17f85d702f103760df80cf00aa013420588a7036a02bc02281f5009e06944b1870112090136008827b00aa0bf2022c011036e0154026827b037e011413e88a2809b00440db81bf081606d402a802f02aa229c48980af07fe033c48683b101de18dc320869d0c86175407c804d01ba040410b821b01ee23d2080c3b102f217b40c5847d08f224bc557892681ef0adc02a891302aa00bc49982b3055e172c16580e9182e06f425983dd0b2903760578055023e037431a80f717d50136205802f00aa055400881b7114e06fc0da83ff019e244c48683b101de18dc32186410baa03e42e182730956278447a82b70bda085c026811f156618d2026c2b7005e12c40da801100aa229c057891304e60acc2e5819d009a0b9c0b4846b0e3a040207cc01100aa229c057891302aa0f8c07c80f7029201740e282f5066a0ce4199836706fe24120e2cb0706820cfc6198c2f06d6168a0decbeb09622f820dbc40b00aa09e413a81bf036a09cc00888c901b20ffc46086c5019e03bc2f386410892170c11b801104f209d40da805504e60134080816914ca013c6f1809300c60e9c45b41b5836a09d413c80110ffd06d602a880b04f600443f941a18b321e220cec27300aa08da007c021001e069a0a1cac702860294439414383da08ac0a182b7033a01245da829916c202f66bd80bd02e506760a1873700b22ed20a1cbb51272050c4cd84e50d7e08ac14c819581fe08da0a1c22b1216267c5da8143030b11f427d80c683072a54108850c818f074c10e80c681f7153407d417d872e1d0a0bac0050c3e357c04b415d89b61c620abc113005d050e5b0899880571884163802a82470464067402f834200bc495801111c60ffc4d2840d0fae31941f989c081bf)))) (q (q (ReplayFast.packedGroup 6 0x13140d189d68137166c26489ce810b015413b891c80bf0a64004404f93a6166c13e89ce807f030c249819680431664061401f980a003e008827d001e132402f400f84fa1f4c0088187001e1ddc31c87a901721f6c2db80a4801f09f41ff800f015a1f4c0b7843f0c721ea405c87db0f6e0bfc00f805d0136047c01087c512c236145d2402182de10fc00f805d01361f4c31c87a90f6e0bfc008800f172202b405c87db08f6061c09587df0036086c08087bf08a6057c3fb8716803f003c31c8011172200fc3e987a90f6e0bfc056816f0172008400f8b95071e2e6c0448afc80431ea405c87c502f20dc44b0400f81721f6c3e9847b02de10fc16186390f52059c0b0805d023e013c05183ff0f6e0bfc00787c502f20212007c01b02de18e400780b90fbe0334229815f0e2e1fdc010813a819b1edc008818704361efc1d885550dc1028e161843f02de058408f816700ba18e43d480b90fb615dc51e87c502f2021433487b6810b0bfc2dc8ba4809f0b0c21f816f02c2047c05c87db0fa618e43d48011030e1e140788084801f003c05180ad009e03340348166819b004405181a10d89013e051818b0022061c02786650bfe033400d815104e625bc0a540cd8146003c16080110aee033402d86c4819b15dc027865b1b061ea405180ad001e02e43ed843f02de059c2b18a3d03fa047c3e280e3174a1eda051c18b0022061c31c804f0cca17fc0da404f84fa1f4c05c87db03160332007c00f00361e1413e87d308c602e43ed8011009e061a007c011030e1e1413e80b90fb61f4c00780a30295003e008818704fa1fac3cd8219001e02e406f87850fa6062c3ed81b506ea17ec17d8661016e03363d48aad0149028e23180130036013e02780a281730cb460240a587fe1eda042c013003501ae0a88771149d010e276827d057a04ac024806b09020554020804280ef22dc3ff8063109101d6196826680a309f424085f10616111a021c73f056500f62cd8011018602e40c680bb013a11a43478035813a01542b782470a2a1b1a00ec0bb0b6100661698173145d00260768009056e0b9c00c801d058a18a40248172803b0adc16f82d305ce05cc17682e08033002415b82e7081611cc076804500121fac15b832d12de09f416f82cb058a18e4288824f07fe033c08d816d1852309c3a581130a0a0e4c1ca802f046e3094611833f01f61a442588905020a22da004c009065a006400484e5008a03b4052801d004618a402182c5006a0c9c127803d0002236201ec341039a073c0bd85df007a0d2c06b8c2880870b1404e8d03064e093c042403585aa0a0a00ec009020e065200cc00901fe0024083823705860b7c00484e500460b5446c8077039d002e16a807e80130b140058043006a007400c80090282069c5c7401d81da002c0218035058a014400e8b8e806b171c19e881a803b00d40dd8567034e042400e819280a3002c02180510a1a14444f686bb066e06ba028c00b0086141c35d86988087002c0e680eb0372050435d850d0ea2144a005c00b046e2fbc1628d9b039a06cc5f781cf09da069c572800900fe25b417088d4801703b4028800b03920ce41a085130a2230842bc89ed042205f403a885505ae010c2b481b304ba066c1f5400b808a029416283270062033407681c300a20b140d281310a26171c2888191184215e44f6800f034e05f400e818100ea014419382c500161d6c03e839500861cc41f9859f1b3e05cc1c781768263069419b83a3075a04c43a18a5305bd069617382e5032219441d18742819b00bc0898d03010b02145e540a58d9e298411b81410682144c28881ad13d90116076827300aa033413a8045034a118c36782370682144c288862913da01d405281ad80fa1d6a052c0a5056e01240d4c1731af50696076804e819b03b406641978472030a0c4c1510065023e18883050d02150c194847f011e0caa0b6c0cf00021abc61440d781ae21220b5c189040227220a7c1430b321ee209ac61d18ca050a096c7c10b321ef205ec599017904962fa8d83025d042e00880428213069c1428196820b08640f340f38b3200ca00dc0f30816006c01940f38f46165c3d240e786ba049206fc327117d031608480c4811f122c04740c3817a030a065c285058902f60528c1b11b602f427280cb14c20a6408540bd817a235c065cc1b16c2236a05ec4a91836236c06f80330092032c15b82990179037e1338c1b11b6210c53088a1030a2372065cc1b14c2236a061ca7d11b502e602a80ba814706340e981510bf617bc0fc808503ed021e10d818d02a217ec2fa866f1be2296c2c7887e80f313942a18481008209b401540618b2e24a2019c08711e2018400888ab092600cc4a3807908221e7a043ca610066251a03cc40507f2050c3c7893e80c30044455804f04ee10444a340338b2e252200ac3ff080a0054447801107fe101409a84350de6101c2a28061006607ac27688e7061a06943a08105051100ce1ff840500c2103c2ce813514f210d41f780331496012c0b68087044e251a019c06107fe10140d083ef080e0c9c2ce80af027204d453c818d014610d41dc803717da018c04981f10186092c15b812d023e05cc06581470fc600cc2e880b90fe9018620283ff0b3a04d453c8435077215d40d084070a8a13942f880790ed61d040f5803717da) (q (ReplayFast.packedGroup 6 0x2a449381250c2d00de0f5800f80b6100c02d8433012a0ee404f8327006e2244417897b00c6027c008800f11be0284049405b813e20bc4d0805b11220c9c4bd8063094e007c04f882f016210cc1f983ad137a03bc32085d50292051c0b4811f08ea2f6422485e7124d02f602288470fa5028606f809f80222f9c580800b11be249c00f83ff1342319401cc3f31379003e067882f13f2003c02780ad11be00e449382190c2e17d430083ed137a036406b8a25045225341658169145d00e606785750eae0fb4003400b80720b0c21f800b01160334070857301420a1429b857300aa0aac555400b8af20b0c21f802d0152002c3f5894c801727d44fc816f11220a743ab809f075a1c5c22a81f300fe002c4938185090600ba02dc2bb0aee016c4d081eb012a11bc5c982d1124e15dc0f580bd01c60254219800501d603b600888de81d720bc3e980b104ea2f7a071c24903d5016e02d81ea81bf20bc05780b50fa6100c4d040d3858213c406940dd925e25541668a0081b70634120400180022a12069c0010501033600083e0817b000453f40a98002169a016c001005902960008aa2813700044db4097800223ea04ac001063d022e0008740810700042c5406d824204ca027c0f7009d015e00083e8809f011400f402984fa306c13b86d6804303d4041401d83aa14b410a4005800a0fe4002840b0022013c00280bd003a013c0108599122d008600284050822013c02b8219004215ec62f85a48043155c2cc81430f86036406e401d94c20016002801d0992223a00ec88f110601b44a18001009e007421f801111a200844e8808b010e0b0c014408b837e0072042c0010e5901b6000801d00421cb44e8402b890200aa00ec01d000a01b2040ca5113210076530801c80db0074008806d0582223c13780a5003d01b6441801111a2007402a87eb009e250c447827d13a20cb404389d8803b0204036801d010a00144e8888f003a246c10c8825132602d42648883031a08fc2fd85fd0cc218fc14d808985fe077c1494085800a0ffc00e888e8103001400e802080db004400e800511a1017e02f81868083004402f401d880a102c20883f9003a021402780570b3201043e1401d809e004400e40578b3226ba020c599013500a601689d8804309f4447401d88160082002c597009d0006000857f0d31000600e80010b0215fc610860907160014286401d803a28640458ab8803b14ac02b8583055e020401485270a4601b425f80010b02150c2a085450afe151c29485130a1a18241938089131610bc1708003068a1fdc1f283fb04e22e441718173039605940c5805d003a00bc2a185410082025407982cd062502562a185410a8a261c4fc8225098502262bf85130b06298c0004081800230841d6857f019a143202bc0810002015c212857f01510206000805707e62a5a02bc08100ae00042bf85130a1a083437340818052149c291806d097e15042bf84e30112287c50780811459022601485270a4601b425f857f09c615040458abf159a2a74040c4b102ad01b661083ad00020e2c2c0857f0a1a08440694029866a3082002c21301a500060008005184200a40458ac8805315fc286833b066a0ea41d685410a8a025422783d9152600a40458abd157e2ae4174831b0c3617140448081151604343a7806d027205345538a5514e60a7c477409586760cd407681110232022c55e8abf14be29541ee81748053096c5f88094800330840008c3d021e0eb461e85830b0215142bf854702e60dec06f40019842038c610857f005214340008aec805300a4610857f0a1a00045344029984200a41ee857f066a143457180018002036a014cc21000a15fc04b80ed0052015461580df81b61432014c33506762b5c0148ad4812f15042a2844e800b28a406f8a07184215042a280eb089e03b419a833b143e28741ee80050c3e357c04b8a05022e046461e40eb81be3084071c3351525037e61085410a8a15fc06f844f07ce287c1d1850d145a00043a687b30006084408980e3141d037e0888a1501be043c61e40818116020451d40e3896200ba06dc58301b5037e2a380450a86150407b801e81af15541668d88807305bc01c404188f211f44fa402b808200aa03dc4ed0a260d0406b84ed104e1434530807b0532073206bc4ed03fe0a640e68183039d030e2ac82b8814f0624061408f8dae0c5a01ac03507e615ac2cd809d00aa165c06b888d007a07ac3a980350fd6037c2b7854d13d2206c5e487e9014e103c0e98ab7011d035e01a859b013a01542cb83ef028615bc07d80c301c6090c3e88295105900d62cd809d00aa165c01a80d7137500d60788055013a03ac2cb856f0a9e054c07d88cb006a062c5c740fb84fe0b12078c055013a03ac2cb856f0a9e21f40788011119503c60c6803481d709f42cb80d7137d038e059851681bf165c06f80111161037e2cb859b006609f44a7809d00aa165c2b780350a9a062c5c7895281af153c2b740cd872e117a05cc011014b0a1400440a3874e063c132405180a229d201fc59b007d026e6328916810b1eb44848817026a2622027c01111a6021448e804f13ba0fe4208840518d226ca042c01111a6013c4ee805502fe10141fc8411128a26544d98a170f8d013e027801111a5013e027809b110a021401e80a308d21a3c27e40a38226) (ReplayFast.packedGroup 6 0x9f4003847b0996004400f8045005a293417783ed008d00de2058011006e0fcc06b40378816007c008808b050a02c4196800b00ca00dc13e8007008a0174064808501750176045828507b203a4205801f002202c406c863900ba00c403b807101260f545bd40ad80d208ea045c40b01150296037806300f101fe03280b500a100c6008803107fe102c206824c806300c438f8419031e0db2018c16f087e11d4056816709920e9c0188bb3074a106438f807f041e072a045c009003d01d614c8236804b036c360802480bb09f400383ff01d500ee1ff800f00ee01940018591009a05c40388b9e80070eb40078075015e10f423a8171003e000c02e843d08ea13bc41f833f00760cc4052403b887a11d441f833f06ee02a416e80088007003c03a80af087a11d40b8801f008a038c0828de3007604341bb84ef015202dc045850f05ba057400180ed19d9043616c8911015104160b8801f008a041416c82db147e02a2082c171003e01145e28a4105ba02a2057c3ff00ee2ef401b8035015e0414075810984fa001a082c04d02e211d407b8a8d0c7a190431785d5183e051420b8b9f0d923292026c071009901d60078037006a05a41178bbd04fa001c1d6847501ee10ec05780eb151a18f43178c1f068e01d2002c42b00090406216800481ff114c00240fb8872001207bc433000903d61df800481e315d400240e58aaa0392004c0110011034e04080ab059a019a034c21b043201a2062c51112da083c56981ae812309f4035c085000d00b606b80dd007e0634035400f801e002c01681dd0d62056a006c599001900b6160800f001600b435884f100060314048870309c21234069844506b1003e19389cb01e2132c24382c109e20e8c3a18b93001e217c5e8400f8582003c04181590e9e2f1a078c6b1090e1d444e5400d801a2672003c00d000d01de0068076803f003400f40ef801a05aa00bc00d002d0136006804c805f00340174027801a009a076c00d0e2103ae0068c18808f003402340e7801a1bba060c00d0181038e00686fa81c300344c640df801a244a06ec00d1281035e00688c881a300344ae40cd801a2412065c00d12c902fe0068812817b00343f740bb801a22ba058c00d114d02be00688c08157003448640a7801a21d2051c00d11150286006889c813f00344c3409d801a272204ac00d13dd020600689ac80f3003449b406f801a218a034c00d11e9019e006893a80cb00344754061801a216202dc00d101d0146006883a807f003443d4037801a212201ac00d0ffd00660068820801700340058019099227aa014ca470c2d004e09480af148d002e20783ff001a004c4aa88990022099c0148007031a00d4207800b02a217f431f85fb0cc226a406880890c72260a005c0290022002c2074035881e003401a82c30022099c44c8029000e063400989550ec210fc0b781bf1522047c0b184a500de1c7c0b780a2806b00341618013059637d406e40138022004a014c00d003209f44f54013801a00644f58029106e09f40094029801a00644f587eb125e099c15b8577113209f425380a9000e013c00f8983031a2d0c05785fb0bfa198431f808907fe26a200cc00d0b32280200ac00d0029004e0098006801b003401482b70aee00dc13e85c716ea13b402583a3080e2f6c382805100321422006c00d0ad600fc0f54029805200fc00680350b6100fe1ff8036805300dc1ff802907de00da014c0290a9600dc02d819d0ade1a3c2fb85a90316004401f4037806e067c03240378ad6019c5da806500c216a40c580370432154403380290ff617fc2cb859b0d2a15bc089812700f20bec48a882c80c301940338069006b00d434785f7002200a42cd87eb00c216a2034c6d700cf09f4032c00d180e016c03283f3081a165c01b800d0faa24a458489be80cb019409f805a80cb016c01b802900ca0cbc1214065801a1e4201bc00d006e02aa030c18b014d016e2b5800d03d500de13e803680530044014827700b609f460d405b805209dc00680378b2e00da014c055001a018402a8028807b0cec40d400d8176032c2cb800d017600d4347809d00aa004402d803d08d201d202dc01101760a1400487eb006a1a3c2fb8055109621943c3815103161162006c597001a00f41a4400d81760a1404e80350d1e197450d818b0c7225bc00640438852001201cca89000900de00888e08057010c015400f801e0d04243400f801e16bc02a8575000a15cc2bb84c905860b9c16f833100fa019c0348a8f08ba039a007c00f00ca37ac152400f85b6282c1524007813e07ac01c80ed03d608d4003800b881a013a003c82f01da001c4d080b5001602044a64007801e001c002400f81da08d404a804f00162534417801f015e04dc2fa8d8303d627e4090813307da16446b989bc800f03b411a8095009e002c4a6882f003e02bc09b85f50c0207ac10d89f90eae15d41f689bd01ae001c493400b83d60fcc15b8577137a002c3f5892703d6003c0cc802d09ca176c21f89a1105e179c25387d28017016c00f801111be00dc0cc82b70aee07ac054812f0c9a17e4005882f0fd604a4493400b83d6016c00f89bd006e15dc15b89f9015225ec00289f5001606c4493405b80b62c04417405b80b6025620181ea80b7004446f803703320adc2bb89a1016a07ac0b880bf017a))) (q (q (ReplayFast.packedGroup 5 0xdc264801900020cb400586390006001416580b9005a03dc01c8a2f02d2004c013811f0052005a009c0350026109c08f81008073102c00f84c9065a000c00280b90016011401880ad0bea17f46f8863f07fe034c45e83f3008d00b6018840b099200640008639003e0114196800b0006001401680ad0bfa18fc2fa8df10bfe01a409e80d307da03bc02383b50a4211ec084402d859628bc0b48017059600c430b80130bf6047c33782b103a209f4003847b186a29342c7809e800b102c00f80b9000a000c205832d0c72002c00c80010022132400f8045006209f40048007002e185c10c85f50c0228941ff80cf005a06341f9803e805b30340e383ad160a0234616401784fa001c06680170b6e01da002c00308160cb431c800b00320004264801f000a1fac01683ff01ee102c196800b006e007c0088009084e0b6c021847501ea113a016c045006200b42fa85ff0c0200e404f80cd0432155c512827d0196001c1f6847b0412034201cc5fb0cde0d1c13e8007023a13e41b6402d8252090413e8016800b000c205801f008a00c4002802d001219c414285f9015900160018639065a006400080110992102c01b803101ee0014052802700e60354049402780720132002c0f10016007c0228137043604cc08a85f5023e009c0e98df10072001405380f50f1e042c023402d800618e400c80010816007c0228031005a01b403c402d8006102c196800b0992007c0228031068e09f40048007050a11ec08e81fb015a01a407385f501ca16346c1802c8007102c31c8019006e007c008806500120a14058803b000605a416582cd145e02ea01ac06100c6033200cc037075a1c5a000c4c90022102c00f8045006202f401a8001017e0cb4005827d000e063440882ff07fe0062000c40b00a2002c2b984e9087a00dc205801f001200041d340518816004401a84c9017a007c022805100b615dc15b80a880a301440438108806f102c007863901160a14205801f008a00c413e8007006e0cb4005806f031a204402e80cd05fe01de1ff80aa80bb00c4205827d000e00dc00f804500de036c2fa86010bf619bc04582850c720cb4005818d102201741ec80e90432036451282cb0e3e01dc04f80871aea01e203bc47b00220ffc1b683ad019e13e43788be880df102c0458285003e011401b832d0016017401880610142086430b85f50c020b24512806f05961c7c3258a2e80bb00dc205827d000e18e404582850062017407f80df019600fc10c837507fe0bfc070405d881609f4003847b006e18e4045828508920fcc06f80ef019608641a3809907fe0302023c0df007e027421880dc805b) (ReplayFast.packedGroup 4 0xc9c007800100e2008c006809280470004008859d000200aa006c34d1496018c1c1400180020026004801f081a003401880370046001c01a818b00520154013802b0bf617f45da86610c7e0224019c327070500a604780290b0e00e2014c023000e003c01a8009003e00342388107001611ec034850d005213e404a80a3018e00ca014c00d006200440078023000e00dc01a818b099611ec28684f9005e08fc2cc8028807300340a08009003e0b7c03e875b018a11c2006c0310046002400f8007006e00d40c587eb094e023c10c8327070600345da40238012007c0118038805f002c2fd866f09a200bc1a6403996ea171c1c68053039a084401e85088047041c0118470806f002401240358022000c2ce40318012095400f402f81ce074c079402782a2009c120400585860012009c013001e0122006c235001a00b617f823f17aa17f431f8088805708d4006c00d0051000614b8000805301fc04040198b3a063400c401788fa00ba009c01309ce005a013c05b016a019a00bc00f05da005c00940259602007a009c06b00ae01ac02580111602013c00f800f00d60124013800709ca041c00980f9005e009417f8382804b02cc012402781220066007834c802f00ac04d4013812e2ed2002c0fb0105000e206800180620044205801f008a)) (q (ReplayFast.packedGroup 3 0x340d54011802a053a007c00100f603f2006c001001a2e8423c86370186006c02c8048800b003400a800f12ce1eac483800512bd003e00485990f4d003600080110822017a005c01d0001001e0008a61000d00260208000800f00045b08074800b157406c8219008a02cc51a85bd0c06040c1108258800300540008bb50046001400680b30049001600880010b3a0024142800100660004006801300d200241398011176a0a5c00f878f015a17d46f8800f0bfa18fc002800b008e006400385a916ea070427c84c1002e00ba00cc01900590016006857309ca362c002400d80120044091800c80470044000859c801b) (ReplayFast.packedGroup 1 0x414c80010822000c0028007068206440d4400580021b3c161840b14921044530800b0ae20b142998021000a0024096800f0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24369 : (runProg 6 (evenMask 217) (s24369,get4 s24369 0) p24369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h8 h64 h79 h84 h96 h100 h108 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u120 (R u100 (R u84 Z2711 84) 100) 120)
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
  have good : Claims4 f s24369 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4951 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1124 u88 88),(R Z5871 u127 127),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u108 Z2280 108),(R Z7071 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3572⟩,⟨⟨(R u8 (R u7 Z335 7) 8),Z5286,(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u84 Z1422 84),Z6272,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2538 121),Z7334,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3835⟩,⟨⟨(R Z568 u44 44),Z5459,(R Z568 u44 44),(R Z568 u44 44)⟩,⟨(R Z1735 u36 36),Z6726,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u120 Z2854 120),(R Z7691 u88 88),(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z4328⟩,⟨⟨(R u65 Z847 65),(R Z5746 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1973,(R Z6915 u116 116),Z1973,Z1973⟩,(R u126 Z3205 126),Z4774⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5019,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1254 57),Z6004,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7122 u88 88),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3649⟩,⟨⟨(R u65 Z422 65),Z5320,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6416,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2608 u116 116),Z7455,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3883⟩,⟨⟨Z609,Z5490,Z609,Z609⟩,⟨(R (R Z1791 u3 3) u39 39),Z6787,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7766 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4406⟩,⟨⟨(R u84 Z904 84),Z5777,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z2061 100),Z6947,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3326,Z4822⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5198,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6068,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u126 Z2391 126),Z7178,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3715⟩,⟨⟨Z479,Z5380,Z479,Z479⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z6508 u88 88),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R Z2664 u116 116),(R Z7516 u88 88),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4064⟩,⟨⟨Z663,Z5557,Z663,Z663⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6841,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4620 u127 127)⟩,⟨⟨(R u84 Z998 84),Z5809,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u121 Z2123 121),(R Z6989 u88 88),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3436,(R Z4875 u127 127)⟩⟩,⟨⟨⟨(R u8 Z263 8),Z5231,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1384,(R Z6192 u88 88),Z1384,Z1384⟩,⟨(R (R Z2453 u79 79) u127 127),Z7278,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3780⟩,⟨⟨Z535,(R Z5407 u127 127),Z535,Z535⟩,⟨(R (R u96 Z1655 96) u128 128),Z6636,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2769,Z7612,Z2769,Z2769⟩,Z4224⟩,⟨⟨Z701,Z5718,Z701,Z701⟩,⟨Z1923,Z6889,Z1923,Z1923⟩,(R u121 Z3047 121),Z4716⟩,⟨⟨Z1064,Z5839,Z1064,Z1064⟩,⟨(R Z2212 u44 44),Z7040,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3505,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4959,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1167 71),Z5968,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2284 108),Z7077,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3589⟩,⟨⟨(R u8 (R u7 Z339 7) 8),Z5294,(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R u96 Z1427 96),Z6292,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u121 Z2547 121),Z7356,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3841⟩,⟨⟨Z575,Z5465,Z575,Z575⟩,⟨(R u100 Z1749 100),Z6742,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2877 u127 127),(R Z7712 u88 88),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4352⟩,⟨⟨Z859,Z5753,Z859,Z859⟩,⟨(R u71 Z2007 71),Z6920,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3209 126),Z4792⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5038,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1271 121),Z6018,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2342,(R Z7135 u116 116),Z2342,Z2342⟩,Z3668⟩,⟨⟨(R u65 Z430 65),(R Z5326 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1474,(R Z6452 u88 88),Z1474,Z1474⟩,⟨Z2613,Z7474,Z2613,Z2613⟩,Z3992⟩,⟨⟨Z632,(R Z5498 u127 127),Z632,Z632⟩,⟨(R u100 Z1799 100),Z6803,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2952 121),Z7776,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4520⟩,⟨⟨Z917,Z5784,Z917,Z917⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6956,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,Z3341,Z4857⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5206,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1339,Z6084,Z1339,Z1339⟩,⟨Z2401,Z7190,Z2401,Z2401⟩,Z3733⟩,⟨⟨Z485,Z5388,Z485,Z485⟩,⟨(R u126 Z1546 126),(R Z6522 u88 88),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),Z7541,(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩,Z4088⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5571 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6855,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,Z3018,Z4652⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z5816 u127 127),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6998,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3446,Z4883⟩⟩,⟨⟨⟨Z293,Z5260,Z293,Z293⟩,⟨Z1389,(R Z6226 u116 116),Z1389,Z1389⟩,⟨(R u108 Z2485 108),Z7293,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3797⟩,⟨⟨(R Z544 u79 79),(R Z5414 u127 127),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u1 Z1663 1),Z6664,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2806 126),(R Z7637 u88 88),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4248⟩,⟨⟨Z758,Z5725,Z758,Z758⟩,⟨Z1931,Z6893,Z1931,Z1931⟩,(R u121 Z3060 121),(R Z4732 u127 127)⟩,⟨⟨Z1074,(R Z5846 u127 127),Z1074,Z1074⟩,⟨Z2230,Z7048,Z2230,Z2230⟩,Z3521,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5005,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1174 71),Z5984,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z7095,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3609⟩,⟨⟨(R u8 (R u7 Z343 7) 8),Z5301,(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R u96 Z1433 96),Z6356,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2560,Z7371,Z2560,Z2560⟩,Z3861⟩,⟨⟨(R u108 Z582 108),Z5474,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u100 Z1754 100),Z6756,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128),Z7735,(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128)⟩,(R Z4368 u127 127)⟩,⟨⟨(R Z887 u20 20),Z5761,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2018 71),Z6926,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u64 Z3221 64),Z4797⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5046 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1279 121),Z6036,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2347,(R Z7150 u116 116),Z2347,Z2347⟩,Z3677⟩,⟨⟨Z453,(R Z5339 u127 127),Z453,Z453⟩,⟨Z1497,Z6472,Z1497,Z1497⟩,⟨Z2623,Z7498,Z2623,Z2623⟩,Z4020⟩,⟨⟨(R Z647 u79 79),(R Z5505 u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u100 Z1845 100),Z6812,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2956 121),Z7818,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4540⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5794,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u57 Z2086 57),(R Z6971 u88 88),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3412,Z4862⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z5214,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1347,Z6108,Z1347,Z1347⟩,⟨Z2413,Z7235,Z2413,Z2413⟩,Z3739⟩,⟨⟨Z490,Z5395,Z490,Z490⟩,⟨(R u96 Z1580 96),(R Z6532 u88 88),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7572,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4108⟩,⟨⟨Z683,Z5579,Z683,Z683⟩,⟨Z1903,Z6863,Z1903,Z1903⟩,(R u57 Z3022 57),(R Z4670 u127 127)⟩,⟨⟨Z1023,Z5826,Z1023,Z1023⟩,⟨(R u108 Z2173 108),Z7010,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3454,(R Z4888 u127 127)⟩⟩,⟨⟨⟨(R Z297 u72 72),(R Z5267 u127 127),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1393,Z6248,Z1393,Z1393⟩,⟨Z2495,Z7301,Z2495,Z2495⟩,Z3805⟩,⟨⟨Z548,Z5424,Z548,Z548⟩,⟨(R u65 Z1694 65),Z6714,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7650 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4272⟩,⟨⟨(R u96 Z803 96),Z5733,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6898,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z3119 u116 116) u128 128),Z4745⟩,⟨⟨Z1079,Z5855,Z1079,Z1079⟩,⟨(R u108 Z2271 108),Z7056,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3534,(R Z4936 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5014,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1239 57),Z5994,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2313,(R Z7107 u88 88),Z2313,Z2313⟩,Z3642⟩,⟨⟨(R u1 Z392 1),Z5308,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z6380,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7403,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3868⟩,⟨⟨(R u108 Z588 108),Z5484,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1765,Z6767,Z1765,Z1765⟩,⟨(R u57 Z2941 57),Z7753,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4390⟩,⟨⟨Z897,Z5769,Z897,Z897⟩,⟨Z2030,Z6937,Z2030,Z2030⟩,(R u64 (R u62 Z3267 62) 64),Z4807⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5053 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6056,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u126 Z2384 126),(R Z7161 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3708⟩,⟨⟨Z469,(R Z5372 u127 127),Z469,Z469⟩,⟨(R u126 Z1533 126),(R Z6498 u88 88),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2660 u116 116),(R Z7510 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4044⟩,⟨⟨Z652,Z5544,Z652,Z652⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6820,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u121 Z2961 121),Z4584⟩,⟨⟨(R u84 Z950 84),Z5800,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u121 Z2115 121),Z6977,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3428,(R Z4867 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5220,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1364,Z6136,Z1364,Z1364⟩,⟨(R Z2449 u79 79),Z7266,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3763⟩,⟨⟨Z503,Z5399,Z503,Z503⟩,⟨(R u96 Z1635 96),Z6572,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2757,Z7596,Z2757,Z2757⟩,Z4196⟩,⟨⟨Z693,(R Z5586 u127 127),Z693,Z693⟩,⟨Z1919,Z6871,Z1919,Z1919⟩,(R u57 Z3032 57),(R Z4692 u127 127)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5833,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2189,(R Z7025 u116 116),Z2189,Z2189⟩,Z3498,(R Z4897 u127 127)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5278,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1404,Z6260,Z1404,Z1404⟩,⟨(R u57 Z2509 57),Z7320,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3823⟩,⟨⟨Z554,Z5454,Z554,Z554⟩,⟨(R u65 Z1704 65),Z6719,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2825,Z7667,Z2825,Z2825⟩,Z4292⟩,⟨⟨(R u1 Z823 1),Z5738,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1965,Z6907,Z1965,Z1965⟩,(R u126 Z3197 126),(R Z4750 u127 127)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5862 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z7062,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3566,Z4945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4955,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1125 u88 88),Z5956,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u108 Z2281 108),Z7073,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3574⟩,⟨⟨(R u8 (R u7 Z336 7) 8),Z5290,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1423,Z6276,Z1423,Z1423⟩,⟨(R u121 Z2541 121),Z7340,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3837⟩,⟨⟨(R Z569 u44 44),Z5460,(R Z569 u44 44),(R Z569 u44 44)⟩,⟨(R u100 Z1740 100),Z6728,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u120 Z2855 120),(R (R Z7695 u88 88) u116 116),(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z4340⟩,⟨⟨(R u65 Z849 65),Z5748,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1974,Z6917,Z1974,Z1974⟩,(R u126 Z3206 126),Z4780⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5020 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1265 121),Z6006,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2330,Z7130,Z2330,Z2330⟩,Z3651⟩,⟨⟨(R u65 Z424 65),Z5321,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6426,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2610 u116 116),Z7462,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3976⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z5492,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u100 Z1793 100),Z6794,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2949 121),Z7767,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4408⟩,⟨⟨(R u84 Z905 84),(R Z5778 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u120 (R u100 Z2062 100) 120),Z6949,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,Z3331,Z4824⟩⟩,⟨⟨⟨Z87,Z5201,Z87,Z87⟩,⟨Z1322,Z6072,Z1322,Z1322⟩,⟨(R u126 Z2393 126),Z7182,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3716⟩,⟨⟨Z480,(R Z5381 u127 127),Z480,Z480⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z6510 u88 88),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2665,(R (R Z7520 u88 88) u116 116),Z2665,Z2665⟩,Z4068⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5564,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6842,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u126 (R u121 Z2996 121) 126),Z4624⟩,⟨⟨(R u84 Z999 84),(R Z5810 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2125 121),(R (R Z6990 u88 88) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3439,Z4876⟩⟩,⟨⟨⟨Z267,Z5233,Z267,Z267⟩,⟨Z1385,Z6200,Z1385,Z1385⟩,⟨Z2454,Z7280,Z2454,Z2454⟩,Z3782⟩,⟨⟨(R Z540 u79 79),Z5410,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),(R Z6646 u116 116),(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨Z2770,Z7618,Z2770,Z2770⟩,Z4228⟩,⟨⟨Z702,Z5719,Z702,Z702⟩,⟨Z1924,(R Z6890 u88 88),Z1924,Z1924⟩,(R u121 Z3048 121),(R Z4718 u127 127)⟩,⟨⟨Z1070,Z5841,Z1070,Z1070⟩,⟨(R Z2213 u44 44),Z7041,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3506,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4964,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1169 71),Z5972,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z7083,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3593⟩,⟨⟨(R u8 (R u7 Z340 7) 8),Z5296,(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R u84 Z1428 84),(R Z6306 u88 88),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2548 121),Z7357,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩,⟨⟨Z577,Z5466,Z577,Z577⟩,⟨(R u100 Z1750 100),Z6748,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z7718 u88 88),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,Z4354⟩,⟨⟨Z864,Z5754,Z864,Z864⟩,⟨(R u71 Z2012 71),(R Z6921 u88 88),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u126 Z3210 126) u128 128),Z4793⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5040,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1274 121),Z6020,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2344,Z7139,Z2344,Z2344⟩,Z3671⟩,⟨⟨(R u65 Z431 65),Z5333,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,Z6456,Z1485,Z1485⟩,⟨Z2616,(R Z7477 u116 116),Z2616,Z2616⟩,Z3996⟩,⟨⟨Z635,Z5501,Z635,Z635⟩,⟨Z1805,Z6806,Z1805,Z1805⟩,⟨(R u121 Z2953 121),Z7782,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4528⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5785 u127 127),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u120 Z2070 120),(R Z6957 u116 116),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3351,(R Z4858 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5207 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1340,Z6090,Z1340,Z1340⟩,⟨Z2402,Z7212,Z2402,Z2402⟩,Z3735⟩,⟨⟨Z487,(R Z5389 u127 127),Z487,Z487⟩,⟨Z1553,(R Z6524 u88 88),Z1553,Z1553⟩,⟨Z2719,Z7552,Z2719,Z2719⟩,Z4092⟩,⟨⟨Z679,Z5573,Z679,Z679⟩,⟨(R (R Z1894 u5 5) u39 39),Z6856,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u57 Z3019 57),Z4660⟩,⟨⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z5817,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6999 u116 116),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3447,Z4884⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5261,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1390,Z6236,Z1390,Z1390⟩,⟨(R u108 Z2487 108),Z7295,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3799⟩,⟨⟨(R Z545 u79 79),(R Z5417 u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u1 Z1666 1),Z6680,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2807 126),(R (R Z7641 u88 88) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4252 u127 127)⟩,⟨⟨Z771,Z5730,Z771,Z771⟩,⟨Z1937,Z6894,Z1937,Z1937⟩,Z3071,Z4734⟩,⟨⟨Z1075,Z5848,Z1075,Z1075⟩,⟨Z2241,(R Z7051 u116 116),Z2241,Z2241⟩,Z3522,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5010,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1175 71),(R Z5988 u88 88),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2291 108),Z7101,(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3613⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R Z5302 u127 127),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R u84 Z1434 84),(R Z6360 u88 88),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2563,Z7377,Z2563,Z2563⟩,Z3862⟩,⟨⟨Z583,Z5479,Z583,Z583⟩,⟨Z1755,Z6758,Z1755,Z1755⟩,⟨(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128),Z7738,(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128)⟩,Z4380⟩,⟨⟨(R u84 Z891 84),Z5766,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2019 71),(R Z6930 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3231,(R Z4798 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5049,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1280 121),Z6040,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2377 126),Z7153,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3679⟩,⟨⟨Z456,Z5366,Z456,Z456⟩,⟨Z1498,Z6476,Z1498,Z1498⟩,⟨Z2632,(R Z7501 u88 88),Z2632,Z2632⟩,Z4024⟩,⟨⟨(R Z649 u79 79),(R Z5508 u127 127),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6815,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u121 Z2957 121),Z7822,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4548⟩,⟨⟨(R u84 Z945 84),(R Z5795 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u57 Z2089 57),Z6972,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3413,Z4863⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z5215,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1349,Z6122,Z1349,Z1349⟩,⟨Z2428,(R Z7242 u88 88),Z2428,Z2428⟩,Z3741⟩,⟨⟨Z491,(R Z5396 u127 127),Z491,Z491⟩,⟨(R u96 Z1581 96),Z6536,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7582 u88 88),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4116⟩,⟨⟨Z689,(R Z5580 u127 127),Z689,Z689⟩,⟨Z1905,Z6866,Z1905,Z1905⟩,(R u57 Z3029 57),(R Z4672 u127 127)⟩,⟨⟨Z1032,(R Z5827 u127 127),Z1032,Z1032⟩,⟨(R u108 Z2175 108),Z7016,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3456,Z4892⟩⟩,⟨⟨⟨Z298,Z5270,Z298,Z298⟩,⟨Z1394,(R Z6250 u88 88),Z1394,Z1394⟩,⟨(R u108 Z2498 108),Z7308,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3806⟩,⟨⟨Z549,Z5427,Z549,Z549⟩,⟨(R u65 Z1695 65),Z6715,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2815 126),Z7654,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4276⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z5734,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨Z1954,(R Z6899 u116 116),Z1954,Z1954⟩,(R u126 (R u121 Z3155 121) 126),Z4746⟩,⟨⟨Z1082,(R Z5856 u127 127),Z1082,Z1082⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z7057 u88 88),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3545,Z4937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5015,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1242 57),Z5996,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7109,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3644⟩,⟨⟨(R u1 Z398 1),(R Z5309 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1439 96),Z6390,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7417,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3875⟩,⟨⟨(R u108 Z590 108),Z5486,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),Z6772,(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,⟨(R u57 Z2945 57),Z7754,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4392⟩,⟨⟨(R u84 Z901 84),Z5770,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z2051 u36 36) u39 39) u56 56),Z6938,(R (R (R Z2051 u36 36) u39 39) u56 56),(R (R (R Z2051 u36 36) u39 39) u56 56)⟩,(R u64 (R u62 Z3276 62) 64),Z4811⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5056 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6058 u88 88),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u126 Z2386 126),(R Z7165 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3710⟩,⟨⟨Z472,Z5375,Z472,Z472⟩,⟨(R u126 Z1535 126),(R Z6500 u88 88),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2661 u116 116),Z7511,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4048 u127 127)⟩,⟨⟨Z653,Z5549,Z653,Z653⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6823,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u121 Z2962 121),(R Z4588 u127 127)⟩,⟨⟨(R u84 Z952 84),(R Z5801 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 Z2117 121),(R Z6980 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3432,Z4868⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5221 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1373,Z6146,Z1373,Z1373⟩,⟨(R (R Z2450 u79 79) u127 127),Z7267,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3775⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5401,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R u96 Z1638 96),Z6580,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2761,Z7599,Z2761,Z2761⟩,Z4200⟩,⟨⟨Z696,Z5710,Z696,Z696⟩,⟨Z1920,Z6884,Z1920,Z1920⟩,(R u57 Z3033 57),Z4696⟩,⟨⟨Z1051,(R Z5834 u127 127),Z1051,Z1051⟩,⟨Z2206,Z7026,Z2206,Z2206⟩,Z3500,Z4899⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5283,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1410,Z6264,Z1410,Z1410⟩,⟨(R u57 Z2512 57),Z7326,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3825⟩,⟨⟨Z560,Z5456,Z560,Z560⟩,⟨Z1712,(R Z6720 u88 88),Z1712,Z1712⟩,⟨Z2836,Z7673,Z2836,Z2836⟩,Z4308⟩,⟨⟨(R u65 Z840 65),Z5741,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1966,Z6909,Z1966,Z1966⟩,(R u126 Z3198 126),Z4768⟩,⟨⟨Z1119,Z5864,Z1119,Z1119⟩,⟨(R u108 (R u100 Z2277 100) 108),Z7063,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3568,Z4946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4956,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1126 u88 88),Z5958,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z7075,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3575⟩,⟨⟨(R u8 (R u7 Z337 7) 8),(R Z5291 u127 127),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z6284,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u121 Z2542 121),(R Z7347 u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3839⟩,⟨⟨(R Z571 u44 44),Z5462,(R Z571 u44 44),(R Z571 u44 44)⟩,⟨(R u100 Z1741 100),Z6739,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u120 Z2857 120),(R Z7699 u88 88),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4344⟩,⟨⟨(R u65 Z854 65),(R Z5749 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1975,Z6918,Z1975,Z1975⟩,(R u126 Z3207 126),Z4782⟩⟩,⟨⟨⟨Z35,Z5034,Z35,Z35⟩,⟨(R u121 Z1268 121),Z6008,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2336,Z7131,Z2336,Z2336⟩,Z3663⟩,⟨⟨(R u65 Z427 65),Z5323,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6432,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2611,Z7465,Z2611,Z2611⟩,Z3984⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5493 u127 127),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u100 Z1794 100),(R Z6795 u88 88),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2950 121),(R Z7768 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4416⟩,⟨⟨(R u84 Z906 84),Z5781,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u120 Z2064 120),Z6950,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3333,(R Z4825 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5202,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1336,Z6078,Z1336,Z1336⟩,⟨(R u126 Z2394 126),Z7185,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3718⟩,⟨⟨Z483,Z5382,Z483,Z483⟩,⟨(R u126 Z1544 126),(R Z6512 u88 88),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2668,(R Z7529 u116 116),Z2668,Z2668⟩,Z4080⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5565 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1871,Z6849,Z1871,Z1871⟩,(R u126 (R u121 Z2997 121) 126),Z4644⟩,⟨⟨(R u84 Z1004 84),Z5812,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u121 Z2126 121),Z6992,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3443,Z4881⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z5234 u127 127),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1386,Z6210,Z1386,Z1386⟩,⟨(R u64 Z2474 64),(R Z7281 u116 116),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3783⟩,⟨⟨(R Z541 u79 79),(R Z5411 u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),Z6654,(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7622,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z4236⟩,⟨⟨Z703,Z5723,Z703,Z703⟩,⟨Z1925,Z6891,Z1925,Z1925⟩,(R u121 Z3058 121),(R Z4720 u127 127)⟩,⟨⟨Z1072,(R Z5842 u127 127),Z1072,Z1072⟩,⟨(R u108 Z2222 108),Z7044,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3517,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4965 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1171 71),Z5976,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z7086,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3594⟩,⟨⟨(R u8 (R u7 Z341 7) 8),(R Z5297 u127 127),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z6308 u88 88),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u121 Z2550 121),Z7359,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3858⟩,⟨⟨Z578,Z5471,Z578,Z578⟩,⟨(R u100 Z1752 100),Z6750,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128),(R (R Z7721 u88 88) u116 116),(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128)⟩,Z4356⟩,⟨⟨Z882,Z5759,Z882,Z882⟩,⟨(R u71 Z2013 71),Z6922,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u64 Z3219 64),Z4794⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5041 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1276 121),(R Z6022 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2345,Z7140,Z2345,Z2345⟩,Z3674⟩,⟨⟨Z440,Z5336,Z440,Z440⟩,⟨Z1495,Z6460,Z1495,Z1495⟩,⟨Z2619,Z7478,Z2619,Z2619⟩,Z4008⟩,⟨⟨Z644,(R Z5502 u127 127),Z644,Z644⟩,⟨Z1808,Z6809,Z1808,Z1808⟩,⟨(R u121 Z2954 121),Z7784,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4532⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5788 u127 127),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6959,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,Z3357,Z4860⟩⟩,⟨⟨⟨Z141,Z5211,Z141,Z141⟩,⟨Z1341,Z6092,Z1341,Z1341⟩,⟨Z2404,(R Z7227 u88 88),Z2404,Z2404⟩,Z3737⟩,⟨⟨Z488,Z5390,Z488,Z488⟩,⟨Z1566,(R (R Z6526 u88 88) u116 116),Z1566,Z1566⟩,⟨Z2735,(R Z7567 u88 88),Z2735,Z2735⟩,Z4096⟩,⟨⟨Z680,Z5575,Z680,Z680⟩,⟨(R (R Z1897 u5 5) u39 39),Z6857,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,(R u57 Z3020 57),Z4666⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z5821,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7001,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3451,Z4885⟩⟩,⟨⟨⟨(R Z295 u72 72),Z5264,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1391,Z6240,Z1391,Z1391⟩,⟨Z2489,(R Z7296 u88 88),Z2489,Z2489⟩,Z3800⟩,⟨⟨Z546,Z5420,Z546,Z546⟩,⟨(R u1 Z1672 1),(R Z6702 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7643,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4256⟩,⟨⟨(R u96 Z796 96),(R Z5731 u127 127),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6895,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u64 Z3089 64),Z4736⟩,⟨⟨Z1076,(R Z5849 u127 127),Z1076,Z1076⟩,⟨(R u108 Z2269 108),Z7054,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3524,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5011 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R (R Z1204 u20 20) u23 23) u32 32) u56 56),Z5990,(R (R (R (R Z1204 u20 20) u23 23) u32 32) u56 56),(R (R (R (R Z1204 u20 20) u23 23) u32 32) u56 56)⟩,⟨Z2295,Z7104,Z2295,Z2295⟩,Z3620⟩,⟨⟨Z387,Z5305,Z387,Z387⟩,⟨Z1436,Z6368,Z1436,Z1436⟩,⟨Z2576,Z7383,Z2576,Z2576⟩,Z3864⟩,⟨⟨Z584,(R Z5480 u127 127),Z584,Z584⟩,⟨Z1758,Z6761,Z1758,Z1758⟩,⟨(R u57 Z2939 57),Z7745,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4384⟩,⟨⟨(R u84 Z892 84),(R Z5767 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z2022 71),Z6932,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3237 u61 61),Z4802⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5050 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1288,Z6048,Z1288,Z1288⟩,⟨(R u126 Z2380 126),Z7158,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3691⟩,⟨⟨Z459,Z5368,Z459,Z459⟩,⟨Z1499,Z6484,Z1499,Z1499⟩,⟨Z2639,Z7502,Z2639,Z2639⟩,Z4028⟩,⟨⟨Z650,Z5534,Z650,Z650⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6817,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u121 Z2958 121),(R Z7835 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4552 u127 127)⟩,⟨⟨(R u84 Z947 84),Z5796,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u57 Z2095 57),Z6973,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3422,Z4864⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5216,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1358,(R Z6126 u88 88),Z1358,Z1358⟩,⟨Z2429,Z7259,Z2429,Z2429⟩,Z3756⟩,⟨⟨Z492,Z5397,Z492,Z492⟩,⟨(R u96 Z1584 96),Z6538,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7590,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4120 u127 127)⟩,⟨⟨Z691,Z5582,Z691,Z691⟩,⟨Z1908,Z6868,Z1908,Z1908⟩,(R u57 Z3030 57),Z4686⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5830,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u108 Z2177 108),Z7022,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3458,(R Z4893 u127 127)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5275,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1397,(R Z6252 u88 88),Z1397,Z1397⟩,⟨(R Z2504 u128 128),(R Z7309 u88 88),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3808⟩,⟨⟨Z551,Z5429,Z551,Z551⟩,⟨(R u65 Z1698 65),Z6717,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2816 126),Z7660,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4284⟩,⟨⟨(R u1 Z814 1),Z5736,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,Z6901,Z1957,Z1957⟩,(R u126 (R u121 Z3156 121) 126),Z4747⟩,⟨⟨Z1088,Z5858,Z1088,Z1088⟩,⟨(R u108 Z2274 108),Z7059,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3563,Z4941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5016,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1248 57),Z5998,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7118 u88 88),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3645⟩,⟨⟨(R u65 Z415 65),(R Z5312 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,(R Z6406 u88 88),Z1447,Z1447⟩,⟨(R (R Z2586 u54 54) u58 58),Z7428,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3880⟩,⟨⟨(R u108 Z591 108),(R Z5487 u127 127),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),Z6773,(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,⟨(R u57 Z2946 57),Z7756,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4396⟩,⟨⟨(R u84 Z902 84),Z5772,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z2057 100),Z6940,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3318,(R Z4812 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5194,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1312 u58 58),(R Z6060 u88 88),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u126 Z2388 126),Z7174,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3712⟩,⟨⟨Z473,Z5376,Z473,Z473⟩,⟨(R u126 Z1536 126),(R Z6502 u88 88),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2662 u116 116),(R Z7512 u88 88),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4056⟩,⟨⟨Z654,(R Z5550 u127 127),Z654,Z654⟩,⟨(R u100 Z1857 100),Z6826,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u121 Z2963 121),Z4596⟩,⟨⟨Z958,Z5805,Z958,Z958⟩,⟨(R u121 Z2119 121),(R Z6983 u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3433,Z4869⟩⟩,⟨⟨⟨Z247,Z5224,Z247,Z247⟩,⟨Z1378,Z6172,Z1378,Z1378⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z7270 u116 116),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3776⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z5402 u127 127),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u96 Z1644 96),Z6592,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2766,Z7602,Z2766,Z2766⟩,Z4216⟩,⟨⟨Z699,Z5715,Z699,Z699⟩,⟨Z1921,Z6885,Z1921,Z1921⟩,(R u57 Z3034 57),Z4704⟩,⟨⟨Z1053,(R Z5837 u127 127),Z1053,Z1053⟩,⟨Z2207,Z7037,Z2207,Z2207⟩,Z3501,(R Z4900 u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5284 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1416 u20 20) u32 32),Z6268,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u57 Z2518 57),Z7329,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3830⟩,⟨⟨Z563,Z5457,Z563,Z563⟩,⟨Z1717,Z6723,Z1717,Z1717⟩,⟨(R (R (R Z2848 u23 23) u39 39) u56 56),Z7675,(R (R (R Z2848 u23 23) u39 39) u56 56),(R (R (R Z2848 u23 23) u39 39) u56 56)⟩,(R Z4312 u127 127)⟩,⟨⟨(R u65 Z843 65),(R Z5742 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1971,Z6911,Z1971,Z1971⟩,(R u126 Z3199 126),Z4770⟩,⟨⟨Z1121,(R Z5865 u127 127),Z1121,Z1121⟩,⟨(R u108 Z2278 108),Z7069,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3569,Z4947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4957,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1128 u88 88),Z5962,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z7076,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3585⟩,⟨⟨(R u8 (R u7 Z338 7) 8),Z5292,(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨(R u96 Z1426 96),(R Z6288 u116 116),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u121 Z2544 121),Z7355,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3840⟩,⟨⟨Z573,(R Z5463 u127 127),Z573,Z573⟩,⟨Z1746,Z6741,Z1746,Z1746⟩,⟨(R u120 Z2858 120),(R Z7706 u88 88),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4348⟩,⟨⟨(R u65 Z856 65),(R Z5752 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1976,Z6919,Z1976,Z1976⟩,(R u126 Z3208 126),(R Z4783 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5036,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1270 121),Z6012,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2339,Z7132,Z2339,Z2339⟩,Z3665⟩,⟨⟨(R u65 Z428 65),Z5325,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6450 u88 88),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2612 u116 116),Z7468,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3988⟩,⟨⟨Z631,Z5497,Z631,Z631⟩,⟨(R u100 Z1796 100),Z6800,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u121 Z2951 121),Z7770,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4420 u127 127)⟩,⟨⟨Z915,(R Z5782 u127 127),Z915,Z915⟩,⟨(R u100 Z2067 100),Z6953,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3337,Z4852⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5203,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1337,Z6080,Z1337,Z1337⟩,⟨Z2396,Z7188,Z2396,Z2396⟩,Z3719⟩,⟨⟨Z484,Z5383,Z484,Z484⟩,⟨(R u126 Z1545 126),(R Z6516 u88 88),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2687 u36 36) u56 56),Z7533,(R (R Z2687 u36 36) u56 56),(R (R Z2687 u36 36) u56 56)⟩,Z4084⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5570,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1879,Z6850,Z1879,Z1879⟩,(R u126 (R u121 Z2998 121) 126),(R Z4648 u127 127)⟩,⟨⟨(R u84 Z1010 84),(R Z5813 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2128 121),Z6995,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3445,(R Z4882 u127 127)⟩⟩,⟨⟨⟨Z290,Z5258,Z290,Z290⟩,⟨Z1388,Z6212,Z1388,Z1388⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z7285 u116 116),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,Z3789⟩,⟨⟨Z543,Z5413,Z543,Z543⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z6656,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R u126 Z2803 126),(R Z7634 u88 88),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4240⟩,⟨⟨Z704,(R Z5724 u127 127),Z704,Z704⟩,⟨Z1928,Z6892,Z1928,Z1928⟩,(R u121 Z3059 121),(R Z4730 u127 127)⟩,⟨⟨Z1073,Z5845,Z1073,Z1073⟩,⟨(R u108 Z2224 108),Z7047,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3519,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4977,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1172 71),Z5978,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2287 108),(R Z7093 u116 116),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3595⟩,⟨⟨(R u8 (R u7 Z342 7) 8),Z5299,(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R u96 Z1432 96),Z6316,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2556,Z7364,Z2556,Z2556⟩,Z3859⟩,⟨⟨(R u108 Z579 108),(R Z5472 u127 127),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u100 Z1753 100),Z6752,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R u120 (R Z2928 u88 88) 120) u128 128),(R Z7722 u88 88),(R (R u120 (R Z2928 u88 88) 120) u128 128),(R (R u120 (R Z2928 u88 88) 120) u128 128)⟩,Z4364⟩,⟨⟨(R Z885 u20 20),(R Z5760 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u71 Z2016 71),Z6923,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u64 Z3220 64),Z4795⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5045,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1277 121),(R Z6024 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2346,Z7145,Z2346,Z2346⟩,Z3675⟩,⟨⟨Z452,Z5338,Z452,Z452⟩,⟨Z1496,Z6470,Z1496,Z1496⟩,⟨Z2620,Z7495,Z2620,Z2620⟩,Z4012⟩,⟨⟨(R Z646 u79 79),Z5504,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1817,Z6811,Z1817,Z1817⟩,⟨(R u121 Z2955 121),(R Z7785 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4536⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z5789,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z2083,Z6965,Z2083,Z2083⟩,Z3378,Z4861⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z5213,(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨Z1346,(R Z6096 u116 116),Z1346,Z1346⟩,⟨Z2407,Z7232,Z2407,Z2407⟩,Z3738⟩,⟨⟨Z489,Z5393,Z489,Z489⟩,⟨(R (R (R Z1574 u15 15) u23 23) u32 32),(R (R Z6528 u88 88) u116 116),(R (R (R Z1574 u15 15) u23 23) u32 32),(R (R (R Z1574 u15 15) u23 23) u32 32)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7570,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4100⟩,⟨⟨Z682,(R Z5576 u127 127),Z682,Z682⟩,⟨Z1899,Z6858,Z1899,Z1899⟩,(R u57 Z3021 57),Z4668⟩,⟨⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R Z5822 u127 127),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7003,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3452,Z4887⟩⟩,⟨⟨⟨(R Z296 u72 72),Z5266,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1392,Z6244,Z1392,Z1392⟩,⟨(R u108 Z2493 108),Z7298,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3801⟩,⟨⟨Z547,Z5423,Z547,Z547⟩,⟨(R u65 Z1692 65),Z6713,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7646,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z4260⟩,⟨⟨(R u96 Z800 96),Z5732,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6896,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R Z3095 u44 44) u58 58),Z4744⟩,⟨⟨Z1077,(R Z5852 u127 127),Z1077,Z1077⟩,⟨(R u108 (R u100 Z2270 100) 108),Z7055,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3531,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5013,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,Z5992,Z1235,Z1235⟩,⟨Z2310,(R Z7105 u116 116),Z2310,Z2310⟩,Z3635⟩,⟨⟨(R u1 Z389 1),(R Z5306 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z6378,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7386 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3866⟩,⟨⟨(R u108 Z585 108),Z5481,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1763,Z6766,Z1763,Z1763⟩,⟨(R u57 Z2940 57),(R Z7752 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4388⟩,⟨⟨(R u84 Z894 84),Z5768,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2023 71),Z6934,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u64 (R u62 Z3265 62) 64),Z4806⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5052,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1302,Z6052,Z1302,Z1302⟩,⟨(R u126 Z2382 126),Z7160,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3707⟩,⟨⟨Z461,Z5371,Z461,Z461⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z6488 u116 116),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2658,Z7506,Z2658,Z2658⟩,Z4036⟩,⟨⟨(R Z651 u79 79),Z5540,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u100 Z1851 100),(R Z6818 u88 88),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2960 121),Z7836,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4564⟩,⟨⟨(R u84 Z948 84),Z5798,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u121 Z2112 121),Z6976,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3427,Z4866⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5218,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1363,(R Z6128 u88 88),Z1363,Z1363⟩,⟨Z2438,Z7262,Z2438,Z2438⟩,Z3760⟩,⟨⟨Z493,Z5398,Z493,Z493⟩,⟨(R (R Z1605 u79 79) u127 127),Z6542,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2749,(R Z7595 u116 116),Z2749,Z2749⟩,Z4192⟩,⟨⟨Z692,(R Z5583 u127 127),Z692,Z692⟩,⟨Z1914,Z6869,Z1914,Z1914⟩,(R u57 Z3031 57),Z4688⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R Z5831 u127 127),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z2187,Z7024,Z2187,Z2187⟩,Z3491,Z4896⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5276 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1398,Z6256,Z1398,Z1398⟩,⟨Z2507,Z7314,Z2507,Z2507⟩,Z3809⟩,⟨⟨Z552,(R Z5430 u127 127),Z552,Z552⟩,⟨(R u65 Z1703 65),Z6718,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2818 126),Z7661,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4288⟩,⟨⟨(R u1 Z817 1),(R Z5737 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1963,Z6905,Z1963,Z1963⟩,(R u126 (R u121 Z3157 121) 126),Z4749⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5859 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z2275 108),Z7061,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3564,Z4943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5017,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1253 57),Z6002,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7119 u88 88),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3647⟩,⟨⟨(R u65 Z418 65),Z5318,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,(R Z6408 u88 88),Z1461,Z1461⟩,⟨(R Z2607 u116 116),(R Z7438 u88 88),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3881⟩,⟨⟨Z599,Z5488,Z599,Z599⟩,⟨(R (R (R Z1790 u3 3) u36 36) u39 39),Z6779,(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z1790 u3 3) u36 36) u39 39)⟩,⟨(R u57 Z2947 57),(R Z7761 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4404⟩,⟨⟨(R u84 Z903 84),(R Z5773 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u120 Z2059 120),Z6943,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3325,Z4819⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5197,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6064,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 Z2390 126),Z7176,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3713⟩,⟨⟨Z478,Z5377,Z478,Z478⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z6506 u88 88),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R Z2663 u116 116),(R Z7513 u88 88),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4060⟩,⟨⟨Z657,Z5552,Z657,Z657⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z6833 u88 88),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u121 Z2964 121),Z4616⟩,⟨⟨Z969,(R Z5806 u127 127),Z969,Z969⟩,⟨(R u121 Z2121 121),(R Z6986 u88 88),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3434,Z4874⟩⟩,⟨⟨⟨(R u8 Z262 8),Z5227,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1379,(R Z6190 u88 88),Z1379,Z1379⟩,⟨(R (R Z2452 u79 79) u127 127),Z7272,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3778⟩,⟨⟨Z529,Z5406,Z529,Z529⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R Z6596 u116 116),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨Z2767,Z7606,Z2767,Z2767⟩,Z4220⟩,⟨⟨Z700,(R Z5716 u127 127),Z700,Z700⟩,⟨Z1922,Z6888,Z1922,Z1922⟩,(R u121 Z3046 121),(R Z4708 u127 127)⟩,⟨⟨Z1060,Z5838,Z1060,Z1060⟩,⟨(R Z2210 u44 44),Z7038,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3503,(R Z4903 u127 127)⟩⟩,⟨⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z5285,(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R u96 Z1421 96),Z6270,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u121 Z2535 121),(R Z7332 u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3833⟩,⟨⟨Z567,Z5458,Z567,Z567⟩,⟨Z1729,Z6725,Z1729,Z1729⟩,⟨(R u120 Z2852 120),(R Z7676 u116 116),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z4316⟩,⟨⟨(R u65 Z845 65),Z5745,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1972,Z6912,Z1972,Z1972⟩,(R u126 Z3204 126),Z4773⟩,⟨⟨(R Z1123 u88 88),(R Z5868 u127 127),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z7070,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3570,Z4950⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24369 ok24369)
