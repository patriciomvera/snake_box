import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s40502 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260783) (lf 6789140491931134230550) (lf 90117)) (node (lf 88521223348365) (lf 837755300651417628) (lf 88521223348365) (lf 88521223348365)) (node (lf 9224227824150619963546) (lf 8265096220299510841420) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13208400242012121219110) (lf 1130525565414785092) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10268778629) (lf 94566053412875) (lf 7305649331493499338784) (lf 10268778629)) (node (lf 55528357404707) (lf 1053936877918961708) (lf 55528357404707) (lf 55528357404707)) (node (lf 117111747289221) (lf 1130496974085505032) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056379) (lf 6789122469836043321352) (lf 2056379) (lf 2056379))) (node (node (lf 1812127763) (lf 9060679744) (lf 882806686598234160) (lf 1812127763)) (node (lf 103915460059301) (lf 954863182198341686) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 1130494776001740822) (lf 7449862223) (lf 7449862223)) (node (lf 3277079) (lf 666609718046916620) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768341) (lf 6862999526919656341528) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002857884217955877012) (lf 116553870278720) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15034138836) (lf 1103503965503078436) (lf 15034138836) (lf 15034138836)) (node (lf 3350935) (lf 7010456383720266088468) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597573) (lf 3506553) (lf 882787994900496406) (lf 1597573)) (node (lf 6375612447) (lf 954848888949997596) (lf 6375612447) (lf 6375612447)) (node (lf 96111964126363120197550110) (lf 1008922872817385556) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69826438291535) (lf 5534653800828964536328) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81000834017453136398098442) (lf 100059853537287) (lf 8191183119025716002848) (lf 81000834017453136398098442)) (node (lf 56628540137507) (lf 7896026217641687826484) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217785703672605851654) (lf 1103463281961631756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1148555360443547838) (lf 7231871349203642138632) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 29138736029715) (lf 112159515148364) (lf 8191246182614638837816) (lf 29138736029715)) (node (lf 7449468971) (lf 963870383869182006) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 137998776516630) (lf 5839167571) (lf 5839167571)) (node (lf 3178785) (lf 7010456379322219577356) (lf 3178785) (lf 3178785))) (node (node (lf 10268893333) (lf 8633913979596758794264) (lf 10268893333) (lf 10268893333)) (node (lf 101717107957911) (lf 112158239719488) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832803997) (lf 1103503965637296166) (lf 14832803997) (lf 14832803997)) (node (lf 3260747) (lf 747678905225494548) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1409392645) (lf 819738704125280280) (lf 882787997719232534) (lf 1409392645)) (node (lf 53330676293649) (lf 8633886968994110799916) (lf 53330676293649) (lf 53330676293649)) (node (lf 4362592305) (lf 139646433263706) (lf 4362592305) (lf 4362592305)) (node (lf 2007219) (lf 6051198663690790535176) (lf 2007219) (lf 2007219))) (node (node (lf 647185) (lf 1053944576715079738) (lf 7305739405685070168100) (lf 647185)) (node (lf 1515685) (lf 98962757910580) (lf 1515685) (lf 1515685)) (node (lf 58829979639883) (lf 1103490769752735756) (lf 58829979639883) (lf 58829979639883)) (node (lf 3293443) (lf 999873890375565320) (lf 3293443) (lf 3293443))) (node (node (lf 117110136316053) (lf 9329115226) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959857203) (lf 102260621705274) (lf 3959857203) (lf 3959857203)) (node (lf 1531270608053633044) (lf 137999044952090) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3309867) (lf 7305658327697637818380) (lf 3309867) (lf 3309867))) (node (node (lf 6789122479188201341064) (lf 83568924098584) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953558581) (lf 1144031961552699456) (lf 35737953558581) (lf 35737953558581)) (node (lf 139653010940118) (lf 138001460478000) (lf 139653010940118) (lf 139653010940118)) (node (lf 3424599) (lf 7305739396888977145876) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7231862348606289805445) (lf 918820094950866972) (lf 7305658335394219212826) (lf 7231862348606289805445)) (node (lf 2885984291) (lf 918828887084367916) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 139646433427558) (lf 15235326147) (lf 15235326147)) (node (lf 8121147479) (lf 675614714117668872) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 6040322059) (lf 7305766428382346068006) (lf 1187857)) (node (lf 129205167038635) (lf 98964100399156) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495237412451287052) (lf 137998641790996) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3244301) (lf 8191246156226359771144) (lf 3244301) (lf 3244301))) (node (node (lf 47832447000599) (lf 128650914381835) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339638464533) (lf 9371909862027747311674) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248573974) (lf 134700912721952) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3359031) (lf 882782500161093644) (lf 3359031) (lf 3359031))) (node (node (lf 18143888236565) (lf 83570937593880) (lf 18143888236565) (lf 18143888236565)) (node (lf 101717040857240) (lf 128649974825024) (lf 101717040857240) (lf 101717040857240)) (node (lf 6913040483) (lf 1130514569493037112) (lf 6913040483) (lf 6913040483)) (node (lf 3424613) (lf 7231817313704694988822) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548871) (lf 3482023) (lf 8191093041535610290198) (lf 548871)) (node (lf 121506840682637) (lf 954848888547180572) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685107373) (lf 112156897656908) (lf 12685107373) (lf 12685107373)) (node (lf 1630363545429098570) (lf 1130514570432561222) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 221195) (lf 98965106720820) (lf 7305658338692754096160) (lf 221195)) (node (lf 55528894275589) (lf 1008900882584829996) (lf 55528894275589) (lf 55528894275589)) (node (lf 116561454579844) (lf 1130504670667014152) (lf 116561454579844) (lf 116561454579844)) (node (lf 2007229) (lf 7453205256490795139080) (lf 2007229) (lf 2007229))) (node (node (lf 10134659219) (lf 139646432968715) (lf 891820483057057840) (lf 10134659219)) (node (lf 103365704237220) (lf 100062269538358) (lf 103365704237220) (lf 103365704237220)) (node (lf 13893198023) (lf 1103483073842315286) (lf 13893198023) (lf 13893198023)) (node (lf 3490073) (lf 6124994649384040972300) (lf 3490073) (lf 3490073))) (node (node (lf 31338296188951) (lf 810731501850624024) (lf 31338296188951) (lf 31338296188951)) (node (lf 31339772796951) (lf 6711476288) (lf 31339772796951) (lf 31339772796951)) (node (lf 15034138776) (lf 1130496976098770982) (lf 15034138776) (lf 15034138776)) (node (lf 3162439) (lf 6125039689778361270292) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 3416479) (lf 7305739397988488773654) (lf 1204363)) (node (lf 4228112407) (lf 963856090218020892) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866551) (lf 1144030862041350228) (lf 140200551866551) (lf 140200551866551)) (node (lf 110621361574202983892762670) (lf 6124949611188743929864) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 112710479126669) (lf 1008906381418037302) (lf 7453367399271520305184) (lf 112710479126669)) (node (lf 10847144912193109417990) (lf 819754095073476660) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 113263053914246) (lf 1130491476795719692) (lf 113263053914246) (lf 113263053914246)) (node (lf 1040449) (lf 747672312316477448) (lf 1040449) (lf 1040449))) (node (node (lf 29138736029701) (lf 116556286296075) (lf 891820485741428804) (lf 29138736029701)) (node (lf 11745452199) (lf 1008906380142968886) (lf 11745452199) (lf 11745452199)) (node (lf 5839151123) (lf 1130496975293464602) (lf 5839151123) (lf 5839151123)) (node (lf 3178789) (lf 6051252709085342334988) (lf 3178789) (lf 3178789))) (node (node (lf 101715094462601) (lf 918817891968090136) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642841239) (lf 1008922871206674496) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 134701583302698) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391821) (lf 7453232284685629177876) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630683653) (lf 918817895927611416) (lf 6125039693076896153626) (lf 4630683653)) (node (lf 87046201075363972919787536) (lf 819749696221659180) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4362543137) (lf 128650914381914) (lf 4362543137) (lf 4362543137)) (node (lf 2023603) (lf 6789068426640514777096) (lf 2023603) (lf 2023603))) (node (node (lf 647215) (lf 1144016568994218042) (lf 8191246171619522560036) (lf 647215)) (node (lf 1400875) (lf 1144013269854847028) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 1130525561656688652) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3416479) (lf 7305739390291907379208) (lf 3416479) (lf 3416479))) (node (node (lf 117110136283269) (lf 123154362826848) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959840787) (lf 1053944574500143162) (lf 3959840787) (lf 3959840787)) (node (lf 117112149942421) (lf 1130496975696117792) (lf 117112149942421) (lf 117112149942421)) (node (lf 3522861) (lf 7453250294686092181516) (lf 3522861) (lf 3522861))) (node (node (lf 50031738740763) (lf 1143997876692123672) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524816023607) (lf 128649974726720) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843297) (lf 138001997414448) (lf 1843297) (lf 1843297)) (node (lf 3440987) (lf 7305793440084505690132) (lf 3440987) (lf 3440987)))) (node (node (node (lf 319495) (lf 85769960259595) (lf 7231952423892539605018) (lf 319495)) (node (lf 11208532131) (lf 1008900880973955116) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 1103463281693196296) (lf 14161633475) (lf 14161633475)) (node (lf 8523800631) (lf 7305586267904576503816) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731785) (lf 123154631229504) (lf 8191237165519779430438) (lf 2214731785)) (node (lf 8633859947400709554314) (lf 837769590544482358) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980237) (lf 1103489670777962516) (lf 13758980237) (lf 13758980237)) (node (lf 3211535) (lf 5682263784414951669772) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279848181766) (lf 139647037456504) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1387137825643986964) (lf 1144016568389943354) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967038103) (lf 1103475378200330276) (lf 14967038103) (lf 14967038103)) (node (lf 3277113) (lf 6272568606372032331796) (lf 3277113) (lf 3277113))) (node (node (lf 10477894764999764770828) (lf 6862963500321660567580) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1414164371814629418) (lf 1144042956669141056) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772442819) (lf 138001058218040) (lf 15772442819) (lf 15772442819)) (node (lf 3359079) (lf 6051252714582900473878) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286739) (lf 3506547) (lf 7305658333195195957270) (lf 286739)) (node (lf 8117288054694580748428) (lf 85768618377244) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12684992669) (lf 112158239916108) (lf 12684992669) (lf 12684992669)) (node (lf 137454725906634) (lf 138001997742150) (lf 137454725906634) (lf 137454725906634))) (node (node (lf 1269899) (lf 918833289358835764) (lf 828750296124882976) (lf 1269899)) (node (lf 99517413499043) (lf 94566053888044) (lf 99517413499043) (lf 99517413499043)) (node (lf 47833655337027) (lf 1103490769484300296) (lf 47833655337027) (lf 47833655337027)) (node (lf 8523800671) (lf 738665108900970504) (lf 8523800671) (lf 8523800671))) (node (node (lf 10403111059) (lf 9060679752) (lf 909835981346619440) (lf 10403111059)) (node (lf 103365704188044) (lf 1144014369366474806) (lf 103365704188044) (lf 103365704188044)) (node (lf 1695949) (lf 1130511268676403222) (lf 1695949) (lf 1695949)) (node (lf 3277083) (lf 7231799293808627335180) (lf 3277083) (lf 3277083))) (node (node (lf 31337759285257) (lf 810731503863889944) (lf 31337759285257) (lf 31337759285257)) (node (lf 30239992635415) (lf 139646433034304) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224275530) (lf 1130504672680280102) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293511) (lf 7010483405318030360596) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 116557292929035) (lf 7231979443291280621590) (lf 1597587)) (node (lf 53328528793629) (lf 9371954881531346681884) (lf 53328528793629) (lf 53328528793629)) (node (lf 139650796044470) (lf 1008923972329013334) (lf 139650796044470) (lf 139650796044470)) (node (lf 811091) (lf 7231754255613330292744) (lf 811091) (lf 811091))) (node (node (lf 112711552966797) (lf 102263641604154) (lf 8191246169420499304480) (lf 112711552966797)) (node (lf 819750800901554310) (lf 8633913994989921583156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 40136939708425) (lf 1103475376589717516) (lf 40136939708425) (lf 40136939708425)) (node (lf 3162371) (lf 7305676339897124077576) (lf 3162371) (lf 3162371))) (node (node (lf 83418980732527781374738436) (lf 117656804851798) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416605713) (lf 1144014369366786102) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134467) (lf 1130507970409906202) (lf 14430134467) (lf 14430134467)) (node (lf 3211559) (lf 6789122472035066576908) (lf 3211559) (lf 3211559))) (node (node (lf 101715631349909) (lf 1008889885857677336) (lf 101715631349909) (lf 101715631349909)) (node (lf 135801968320663) (lf 116556286296128) (lf 135801968320663) (lf 135801968320663)) (node (lf 105784551419033653416149022) (lf 1103489672254357546) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375445) (lf 7305676346494193844244) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074084997) (lf 1008889888475185176) (lf 7010483408616565243930) (lf 11074084997)) (node (lf 123705863905425) (lf 837764092986343468) (lf 123705863905425) (lf 123705863905425)) (node (lf 4765294659) (lf 123153356210272) (lf 4765294659) (lf 4765294659)) (node (lf 1859763) (lf 7453151213295266594824) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 112155286831115) (lf 891803990382477350) (lf 1433745)) (node (lf 58827831861283) (lf 954862083760619572) (lf 58827831861283) (lf 58827831861283)) (node (lf 129206509461699) (lf 1130488178797658132) (lf 129206509461699) (lf 129206509461699)) (node (lf 3178761) (lf 7231979435594699227144) (lf 3178761) (lf 3178761))) (node (node (lf 7822230218758660702340) (lf 123154631426144) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170899) (lf 102262635036730) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 1130504672277626912) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260721) (lf 999876089398820876) (lf 3260721) (lf 3260721))) (node (node (lf 85232590957989897477251082) (lf 954846689926742040) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 66524279119897) (lf 123152148201536) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843423) (lf 138003608223792) (lf 1843423) (lf 1843423)) (node (lf 3277151) (lf 7453376399873705295892) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1368199) (lf 94567328645164) (lf 8191210137324945391642) (lf 1368199)) (node (lf 11476983971) (lf 94566053576748) (lf 11476983971) (lf 11476983971)) (node (lf 46734143692867) (lf 1103466580228128776) (lf 46734143692867) (lf 46734143692867)) (node (lf 17114783959) (lf 5903651732698609958920) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805715085) (lf 9060532288) (lf 909818391576526886) (lf 10805715085)) (node (lf 1417261) (lf 837769592289312822) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 134700107415572) (lf 14832738445) (lf 14832738445)) (node (lf 3326223) (lf 6272559594774731063308) (lf 3326223) (lf 3326223))) (node (node (lf 118209782161559) (lf 702645109048705048) (lf 118209782161559) (lf 118209782161559)) (node (lf 103915996995733) (lf 1144016568390025274) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976631495) (lf 1103483074781839396) (lf 122609976631495) (lf 122609976631495)) (node (lf 3473723) (lf 7305586274501646270484) (lf 3473723) (lf 3473723))) (node (node (lf 1279039888305586188) (lf 810733699129049116) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105016045559979) (lf 117655797940296) (lf 105016045559979) (lf 105016045559979)) (node (lf 195719848542244) (lf 1130512370872401982) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359083) (lf 7010483406417541988374) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 6789167513528898502678) (lf 1106053)) (node (lf 8117414157133615890572) (lf 1144000075715313692) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 69823350956091) (lf 963886876543598676) (lf 69823350956091) (lf 69823350956091)) (node (lf 69826438324327) (lf 138002266177610) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 42334217805837) (lf 98964099989511) (lf 7010591498306157215776) (lf 42334217805837)) (node (lf 99517413499013) (lf 1144008871808794668) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687899719) (lf 1103503963624030216) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438225983) (lf 7453223270889304653832) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 112159246549068) (lf 7305793459875714990136) (lf 14161240211)) (node (lf 4228259887) (lf 954863184614424630) (lf 4228259887) (lf 4228259887)) (node (lf 1679505) (lf 1130514567211335702) (lf 1679505) (lf 1679505)) (node (lf 3391773) (lf 675616917301673996) (lf 3391773) (lf 3391773))) (node (node (lf 10330428900450345582600) (lf 819738699897421848) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 93696104730989123407855638) (lf 1008918473160097856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305045) (lf 1130511269750145062) (lf 15101305045) (lf 15101305045)) (node (lf 3490121) (lf 8191075026037589147668) (lf 3490121) (lf 3490121)))) (node (node (node (lf 872488965) (lf 702645113813434392) (lf 855766399954960406) (lf 872488965)) (node (lf 53328528777233) (lf 1053928082765594652) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356228145) (lf 1053959968602800214) (lf 35738356228145) (lf 35738356228145)) (node (lf 2023669) (lf 630578722004631560) (lf 2023669) (lf 2023669))) (node (node (lf 7527046286980976582794) (lf 102263910252602) (lf 7231889378995314442276) (lf 7527046286980976582794)) (node (lf 12416508041) (lf 954862082686713908) (lf 12416508041) (lf 12416508041)) (node (lf 180324806459400) (lf 1103483073171226636) (lf 180324806459400) (lf 180324806459400)) (node (lf 3227907) (lf 855758700152225800) (lf 3227907) (lf 3227907))) (node (node (lf 117110136283283) (lf 123154362794074) (lf 117110136283283) (lf 117110136283283)) (node (lf 11215908654132681342992) (lf 102259413745722) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 46734814781461) (lf 1130512368456482842) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326247) (lf 7453205258689818394636) (lf 3326247) (lf 3326247))) (node (node (lf 101715631349897) (lf 83570937298968) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076626847213796245654) (lf 117654455763008) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202833862871) (lf 1130525563669954602) (lf 140202833862871) (lf 140202833862871)) (node (lf 3490133) (lf 909808493555744788) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221601413) (lf 83572212826136) (lf 720660610156855322) (lf 13221601413)) (node (lf 123156108116112) (lf 8633913990591875072044) (lf 123156108116112) (lf 123156108116112)) (node (lf 6644359235) (lf 128650914381924) (lf 6644359235) (lf 6644359235)) (node (lf 2007221) (lf 5903633718300100444168) (lf 2007221) (lf 2007221))) (node (node (lf 1433735) (lf 116557561364544) (lf 7453313359374526644262) (lf 1433735)) (node (lf 90068884532267569981440010) (lf 98964100300852) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1053955576127045770) (lf 1130493676355878932) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 3293449) (lf 7305793433487435923464) (lf 3293449) (lf 3293449))) (node (node (lf 30238247673875) (lf 128649974824967) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550824099) (lf 918836586618650682) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 1130512368859136032) (lf 52232641372183) (lf 52232641372183)) (node (lf 3424565) (lf 7231979437793722482700) (lf 3424565) (lf 3424565))) (node (node (lf 102265051635850) (lf 83570937511960) (lf 102265051635850) (lf 102265051635850)) (node (lf 12416639157) (lf 6845923392) (lf 12416639157) (lf 12416639157)) (node (lf 15101304993) (lf 1130507972423172152) (lf 15101304993) (lf 15101304993)) (node (lf 3490145) (lf 5903651740395191353366) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9739988966106397196292) (lf 94567060504620) (lf 6272631663363885400096) (lf 9739988966106397196292)) (node (lf 15235113123) (lf 954857687056285740) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 1103472077786349576) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121147449) (lf 7453178234893030866952) (lf 8121147449) (lf 8121147449))) (node (node (lf 1319057) (lf 128651921014848) (lf 7231979454286396899370) (lf 1319057)) (node (lf 26941055082509) (lf 8633913996089433210934) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1130491477466808342) (lf 6375989323) (lf 6375989323)) (node (lf 3227925) (lf 7231790286609372577804) (lf 3227925) (lf 3227925))) (node (node (lf 7896026202252887867526) (lf 9371648634557661675544) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103915996881045) (lf 1053944575440011322) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101255893) (lf 1130511269615927332) (lf 15101255893) (lf 15101255893)) (node (lf 3244351) (lf 6125012668180596998164) (lf 3244351) (lf 3244351))) (node (node (lf 86322065875085) (lf 819740898383806492) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276715) (lf 8053882952) (lf 105015911276715) (lf 105015911276715)) (node (lf 61029808365607) (lf 1103490773510832196) (lf 61029808365607) (lf 61029808365607)) (node (lf 3506539) (lf 720658411133599766) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 7010501420816051503126) (lf 155653)) (node (lf 103914654638229) (lf 9371783744745506291740) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224218816401005428890) (lf 954875277900152908) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13208400238163494748198) (lf 134703328641092) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 10268844169) (lf 94567329103916) (lf 747685502295261216) (lf 10268844169)) (node (lf 55528894275619) (lf 94566053789740) (lf 55528894275619) (lf 55528894275619)) (node (lf 116561924366530) (lf 134699301601288) (lf 116561924366530) (lf 116561924366530)) (node (lf 2056413) (lf 7010483398720960593928) (lf 2056413) (lf 2056413))) (node (node (lf 3422740499) (lf 8053587979) (lf 891813885987192880) (lf 3422740499)) (node (lf 95119232770189) (lf 963870381587300406) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695947) (lf 1130496975025029142) (lf 1695947) (lf 1695947)) (node (lf 3293463) (lf 5682272791614206427148) (lf 3293463) (lf 3293463))) (node (node (lf 13745439023113) (lf 810731500105793560) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857885867424645268) (lf 117653516124224) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159665344664) (lf 1130525563267301412) (lf 123159665344664) (lf 123159665344664)) (node (lf 3522881) (lf 7231817312605183361044) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204359) (lf 3539321) (lf 891795194289455126) (lf 1204359)) (node (lf 2080595991) (lf 8265096193911231774748) (lf 2080595991) (lf 2080595991)) (node (lf 96114251527134608856825886) (lf 116556286427220) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 13503516619794991923246) (lf 5682227753418909384712) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81000834017453136196747268) (lf 100064618348598) (lf 7231979448788838760480) (lf 81000834017453136196747268)) (node (lf 56628540203047) (lf 819754094268170292) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768226848774) (lf 1130484879725854732) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140204511576254) (lf 7305658325498614562824) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 29139004465171) (lf 1008922873824018516) (lf 891813888671662136) (lf 29139004465171)) (node (lf 4228243495) (lf 9371909859828724056118) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 1130491477735243802) (lf 6107603027) (lf 6107603027)) (node (lf 3211553) (lf 7231817308207136849932) (lf 3211553) (lf 3211553))) (node (node (lf 88520954929289) (lf 837753101628162072) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015777091751) (lf 1144026463994478656) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832738461) (lf 1130525563401519142) (lf 14832738461) (lf 14832738461)) (node (lf 3293515) (lf 6789149498030877360148) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483134469) (lf 83571943931928) (lf 8191246163922941165590) (lf 2483134469)) (node (lf 87045020344130017658339344) (lf 810742498980167724) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4362592289) (lf 128649974825050) (lf 4362592289) (lf 4362592289)) (node (lf 2056439) (lf 6124985639985762959368) (lf 2056439) (lf 2056439))) (node (node (lf 253963) (lf 102263642062906) (lf 7453313358275015016484) (lf 253963)) (node (lf 1351817) (lf 98962892128308) (lf 1351817) (lf 1351817)) (node (lf 58829979607107) (lf 1130512367516958732) (lf 58829979607107) (lf 58829979607107)) (node (lf 3318163) (lf 74774173057032) (lf 3318163) (lf 3318163))) (node (node (lf 99516339626117) (lf 139646433181703) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187619) (lf 1008908577555349562) (lf 3557187619) (lf 3557187619)) (node (lf 186922681532436) (lf 1103472079396962336) (lf 186922681532436) (lf 186922681532436)) (node (lf 3375405) (lf 7453232280287582666764) (lf 3375405) (lf 3375405))) (node (node (lf 1269787) (lf 1008889885857742872) (lf 1269787) (lf 1269787)) (node (lf 31339772813337) (lf 123151745499200) (lf 31339772813337) (lf 31339772813337)) (node (lf 139653010940110) (lf 134703328297008) (lf 139653010940110) (lf 139653010940110)) (node (lf 3490135) (lf 828743702679060500) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 954848891969896476) (lf 7305676349792728727578) (lf 1105927)) (node (lf 2886000675) (lf 954857684640202796) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 1144042956669255786) (lf 13624729795) (lf 13624729795)) (node (lf 8121147447) (lf 6789077433839769534472) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 9328869440) (lf 7453340380972290916390) (lf 1140957193)) (node (lf 129205167055019) (lf 1144013269855158324) (lf 129205167055019) (lf 129205167055019)) (node (lf 182524098150412) (lf 1103483073708097556) (lf 182524098150412) (lf 182524098150412)) (node (lf 3260685) (lf 891787500392595464) (lf 3260685) (lf 3260685))) (node (node (lf 84022336846697872777953286) (lf 128652189565034) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387139475112869924) (lf 102261427224634) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14967038163) (lf 137999447605280) (lf 14967038163) (lf 14967038163)) (node (lf 3408183) (lf 5682272796012252938260) (lf 3408183) (lf 3408183))) (node (node (lf 18143888236557) (lf 83570937610264) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 8053899328) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 1103503966845255736) (lf 7181475939) (lf 7181475939)) (node (lf 3457381) (lf 7305604289999667413014) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3359091) (lf 6789149499130388987926) (lf 155659)) (node (lf 103914386137229) (lf 963856087936139292) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107357) (lf 112158239834188) (lf 12685107357) (lf 12685107357)) (node (lf 1630363545429098538) (lf 1103503967784779846) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 352267) (lf 98960341893131) (lf 7453232291282698944544) (lf 352267)) (node (lf 10773132750418740527108) (lf 94566053871660) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 954875284410613892) (lf 1130507969201946632) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1810621) (lf 8191075019440519381000) (lf 1810621) (lf 1810621))) (node (node (lf 10403094675) (lf 139647305891904) (lf 909834881834975280) (lf 10403094675)) (node (lf 95119165653132) (lf 100062403756086) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966972619) (lf 1103486372377247766) (lf 14966972619) (lf 14966972619)) (node (lf 3162395) (lf 6272568601973985820684) (lf 3162395) (lf 3162395))) (node (node (lf 31337759301641) (lf 8264952076524132401176) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638441930791) (lf 6845694016) (lf 34638441930791) (lf 34638441930791)) (node (lf 15034122392) (lf 134701314867238) (lf 15034122392) (lf 15034122392)) (node (lf 3211591) (lf 6272613642368306118676) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 3383707) (lf 7453313350578433622038) (lf 1335435)) (node (lf 6375596055) (lf 85768752807964) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866543) (lf 1008923970718351446) (lf 140200551866543) (lf 140200551866543)) (node (lf 974947) (lf 6272523563778688778248) (lf 974947) (lf 974947))) (node (node (lf 95118293049477) (lf 100064618807350) (lf 8191237162221244547104) (lf 95118293049477)) (node (lf 88859811120685952352403462) (lf 819754096281436212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117661100425350) (lf 1103472078054785036) (lf 117661100425350) (lf 117661100425350)) (node (lf 991329) (lf 765686706665242632) (lf 991329) (lf 991329))) (node (node (lf 46732801155093) (lf 117656804606038) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226795) (lf 100063612010550) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 134700509560858) (lf 14430150867) (lf 14430150867)) (node (lf 3195173) (lf 6125039685380314759180) (lf 3195173) (lf 3195173))) (node (node (lf 10268893321) (lf 954846689523925016) (lf 10268893321) (lf 10268893321)) (node (lf 100617327796375) (lf 116554944118848) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701915) (lf 138000118186026) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440973) (lf 747678909386244116) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630814725) (lf 954846692946640920) (lf 6272613645666841002010) (lf 4630814725)) (node (lf 88521223381137) (lf 8633895976193365557292) (lf 88521223381137) (lf 88521223381137)) (node (lf 4362477601) (lf 1144042956669141082) (lf 4362477601) (lf 4362477601)) (node (lf 2056403) (lf 7010429355525432049672) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044590002182) (lf 1144016569262653498) (lf 6789167522324991524902) (lf 81605370723245044590002182)) (node (lf 32438747504683) (lf 98964100153396) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385788735498) (lf 137998105427980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3449251) (lf 7453313342881852227592) (lf 3449251) (lf 3449251))) (node (node (lf 6641530511650192507012) (lf 123154362843232) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282405043) (lf 102262634971194) (lf 12282405043) (lf 12282405043)) (node (lf 14832804037) (lf 134700912214048) (lf 14832804037) (lf 14832804037)) (node (lf 3178801) (lf 828739301008605196) (lf 3178801) (lf 3178801))) (node (node (lf 50031738707987) (lf 7822338305145354944536) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136281) (lf 8053801024) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510338081) (lf 134703730999344) (lf 6510338081) (lf 6510338081)) (node (lf 3473755) (lf 7453367392674450538516) (lf 3473755) (lf 3473755)))) (node (node (node (lf 581639) (lf 85771236081692) (lf 7305739400187512029210) (lf 581639)) (node (lf 11476967587) (lf 94564711399468) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 1130484879457419272) (lf 15235375299) (lf 15235375299)) (node (lf 7986798679) (lf 7453160220494521352200) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473609) (lf 9060515904) (lf 882796793812254758) (lf 3288473609)) (node (lf 8633913991695816810634) (lf 7527109351664846848054) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 112713566560397) (lf 1103490770289606676) (lf 112713566560397) (lf 112713566560397)) (node (lf 3244303) (lf 5903624713299868942348) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279781031942) (lf 139647305891960) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387139475112755220) (lf 1008908579166224442) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 16577650887) (lf 1130496975964553252) (lf 16577650887) (lf 16577650887)) (node (lf 3359035) (lf 6789077440436839301140) (lf 3359035) (lf 3359035))) (node (node (lf 1279039888305635348) (lf 774704902110019612) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414164371814629402) (lf 139646433427520) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772442787) (lf 1103489673596534846) (lf 15772442787) (lf 15772442787)) (node (lf 3408231) (lf 6125039690877872898070) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548883) (lf 3539315) (lf 7453232285785140805654) (lf 548883)) (node (lf 8117414157133615939732) (lf 85768752594972) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 851282596235411612) (lf 112158239932492) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 137454725906602) (lf 1103503968053215306) (lf 137454725906602) (lf 137454725906602))) (node (node (lf 1400971) (lf 954862086377865268) (lf 882793492458635296) (lf 1400971)) (node (lf 12148121765) (lf 1144008871808647212) (lf 12148121765) (lf 12148121765)) (node (lf 56629748359235) (lf 1130512367248523272) (lf 56629748359235) (lf 56629748359235)) (node (lf 8523735135) (lf 7010501413119470108680) (lf 8523735135) (lf 8523735135))) (node (node (lf 12013723795) (lf 8053653515) (lf 7231979461982978293816) (lf 12013723795)) (node (lf 1433647) (lf 100063611781174) (lf 1433647) (lf 1433647)) (node (lf 1843407) (lf 1103490770423824406) (lf 1843407) (lf 1843407)) (node (lf 3293467) (lf 7305586270103599759372) (lf 3293467) (lf 3293467))) (node (node (lf 31338296188937) (lf 9371756720948718764056) (lf 31338296188937) (lf 31338296188937)) (node (lf 34638307581975) (lf 954875276826345536) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275482) (lf 1103486373450989606) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3342663) (lf 7231844334202947633172) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 117656804573195) (lf 7305766419586253045782) (lf 1597603)) (node (lf 35736342732825) (lf 85769960849436) (lf 35736342732825) (lf 35736342732825)) (node (lf 139650796044462) (lf 117655798054998) (lf 139650796044462) (lf 139650796044462)) (node (lf 811059) (lf 7305541231908302716936) (lf 811059) (lf 811059))) (node (node (lf 6346382602072256233604) (lf 102258876825611) (lf 6789149506826970382372) (lf 6346382602072256233604)) (node (lf 12416508069) (lf 837768494790950964) (lf 12416508069) (lf 12416508069)) (node (lf 180324806475844) (lf 1130496974353940492) (lf 180324806475844) (lf 180324806475844)) (node (lf 3187075) (lf 7453250292487068925960) (lf 3187075) (lf 3187075))) (node (node (lf 86321931657363) (lf 117655797940235) (lf 86321931657363) (lf 86321931657363)) (node (lf 11215908654132681342992) (lf 1053942376416755766) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134419) (lf 1103489671180615706) (lf 14430134419) (lf 14430134419)) (node (lf 3227943) (lf 7010483400919983849484) (lf 3227943) (lf 3227943))) (node (node (lf 10805780629) (lf 83569595121688) (lf 10805780629) (lf 10805780629)) (node (lf 7010591510958326464662) (lf 1144030862041055296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105785658228184424664121374) (lf 1130511270018580522) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391829) (lf 828743699055116308) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221568645) (lf 83571944243224) (lf 7231844337501482516506) (lf 13221568645)) (node (lf 88521156264080) (lf 7896044227642150830124) (lf 88521156264080) (lf 88521156264080)) (node (lf 5033730115) (lf 1053965466160939104) (lf 5033730115) (lf 5033730115)) (node (lf 1728691) (lf 8191020976244990836744) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 112159514787904) (lf 7010591501604692099110) (lf 1695889)) (node (lf 90067113590792198824411146) (lf 954862085102796852) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 927853687049044106) (lf 1103469879568367636) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3211529) (lf 7305766411889671651336) (lf 3211529) (lf 3211529))) (node (node (lf 7822230220957683957892) (lf 9060679780) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550856883) (lf 7822338323837052616762) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 1130507970812559392) (lf 1761367) (lf 1761367)) (node (lf 3309873) (lf 7010591487311040937996) (lf 3309873) (lf 3309873))) (node (node (lf 85232590957989897410068490) (lf 954846690597830680) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 66524816023577) (lf 1053965465221333056) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101321377) (lf 16442572848) (lf 15101321377) (lf 15101321377)) (node (lf 3293535) (lf 8191246162823429537812) (lf 3293535) (lf 3293535)))) (node (node (node (lf 1630343) (lf 954857688062918700) (lf 7305793443383040573466) (lf 1630343)) (node (lf 12013854883) (lf 1144008871808335916) (lf 12013854883) (lf 12013854883)) (node (lf 55530236715075) (lf 1130488177992351752) (lf 55530236715075) (lf 55530236715075)) (node (lf 17114783927) (lf 6789095448238279049224) (lf 17114783927) (lf 17114783927))) (node (node (lf 1187981) (lf 6845628427) (lf 891806189405732906) (lf 1187981)) (node (lf 26941055131685) (lf 8264979114614571089974) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 137998642298900) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3391763) (lf 666609713886167052) (lf 3391763) (lf 3391763))) (node (node (lf 118209782145171) (lf 702645110793535512) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517816152213) (lf 1053944574500454458) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 1130504672546062372) (lf 122609976533143) (lf 122609976533143)) (node (lf 3506491) (lf 7453160227091591118868) (lf 3506491) (lf 3506491))) (node (node (lf 88521223397525) (lf 810733700873879580) (lf 88521223397525) (lf 88521223397525)) (node (lf 105016045559963) (lf 8053801032) (lf 105016045559963) (lf 105016045559963)) (node (lf 1603336999258325028) (lf 1130514569895690302) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391851) (lf 7231844335302459260950) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 7231889371298733047830) (lf 1138821)) (node (lf 2214846491) (lf 85769960620060) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956087) (lf 116556286345300) (lf 69823350956087) (lf 69823350956087)) (node (lf 61030076833871) (lf 134705073471582) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 80999653353768227677749252) (lf 98965107179572) (lf 7231952427191074488352) (lf 80999653353768227677749252)) (node (lf 810742502000967812) (lf 819754092523339828) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56630687883331) (lf 1130525561388253192) (lf 56630687883331) (lf 56630687883331)) (node (lf 140204310257855) (lf 747672308155727880) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7748434236364146507923) (lf 112158239719431) (lf 8191237175415384080440) (lf 7748434236364146507923)) (node (lf 7449485359) (lf 9371900852629469298742) (lf 7449485359) (lf 7449485359)) (node (lf 1843345) (lf 1103503964563554326) (lf 1843345) (lf 1843345)) (node (lf 3440925) (lf 6125012663782550487052) (lf 3440925) (lf 3440925))) (node (node (lf 88520954929301) (lf 819738703118647320) (lf 88520954929301) (lf 88520954929301)) (node (lf 93696104703966975552176150) (lf 112156897542208) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101305037) (lf 1103490771497566246) (lf 15101305037) (lf 15101305037)) (node (lf 3162443) (lf 720657311621971988) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409359877) (lf 774702707851493400) (lf 7305793441184017317910) (lf 1409359877)) (node (lf 53330676293661) (lf 9371999917527620468764) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356228129) (lf 1144031961552978006) (lf 35738356228129) (lf 35738356228129)) (node (lf 2056437) (lf 5534689829625983565832) (lf 2056437) (lf 2056437))) (node (node (lf 7527046286980775231620) (lf 1008908580172857402) (lf 7305676355290286866468) (lf 7527046286980775231620)) (node (lf 1515687) (lf 963869282075672628) (lf 1515687) (lf 1515687)) (node (lf 1663051) (lf 1130507969470382092) (lf 1663051) (lf 1663051)) (node (lf 3252619) (lf 882780298319101960) (lf 3252619) (lf 3252619))) (node (node (lf 99516339658901) (lf 128652189450330) (lf 99516339658901) (lf 99516339658901)) (node (lf 1369129474381430800) (lf 918836583665762362) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 186922681647172) (lf 1103492969715548186) (lf 186922681647172) (lf 186922681647172)) (node (lf 3162411) (lf 747674507178983436) (lf 3162411) (lf 3162411))) (node (node (lf 10805780617) (lf 1143997876692058136) (lf 10805780617) (lf 10805780617)) (node (lf 9076653869361651826838) (lf 117654589980736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862863) (lf 138000118693930) (lf 140202833862863) (lf 140202833862863)) (node (lf 3539285) (lf 81371242823700) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074183301) (lf 85766202163207) (lf 7305649328194964455450) (lf 11074183301)) (node (lf 123156108083344) (lf 837764096744439852) (lf 123156108083344) (lf 123156108083344)) (node (lf 13356277955) (lf 139646433427556) (lf 13356277955) (lf 13356277955)) (node (lf 2023543) (lf 6051207670890045292552) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 117656804573248) (lf 8191183122324250886182) (lf 1695879)) (node (lf 102816082665643) (lf 1008905280631341108) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 1130494775867523092) (lf 1679437) (lf 1679437)) (node (lf 3326217) (lf 7453367386077380771848) (lf 3326217) (lf 3326217))) (node (node (lf 47830433718291) (lf 9060679782) (lf 47830433718291) (lf 47830433718291)) (node (lf 12550824083) (lf 954865383637680186) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856248672326) (lf 1130514567882424352) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3473717) (lf 7305766414088694906892) (lf 3473717) (lf 3473717))) (node (node (lf 837755303000948874) (lf 1143997876692271128) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 101717107974297) (lf 128649974808640) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101304993) (lf 1103489673193881656) (lf 15101304993) (lf 15101304993)) (node (lf 3514795) (lf 6125012669280108625942) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760533807327459983364) (lf 94567328956460) (lf 738678303040503840) (lf 79791760533807327459983364)) (node (lf 8338730055520019054755) (lf 8634040091381441675308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 1130493675550572552) (lf 55531042086981) (lf 55531042086981)) (node (lf 206716307161144) (lf 6051252706886319079432) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 1204243) (lf 128649974513675) (lf 7305766430581369323562) (lf 1204243)) (node (lf 1351106279510458404) (lf 837769594302578742) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 1103472078725873686) (lf 7449731147) (lf 7449731147)) (node (lf 3162391) (lf 7305577262904345001996) (lf 3162391) (lf 3162391))) (node (node (lf 963870386017198214) (lf 774702703086764056) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9002857885867424759972) (lf 9371999934020294885434) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150809) (lf 1103490771363348516) (lf 14430150809) (lf 14430150809)) (node (lf 3277119) (lf 6272586620770541846548) (lf 3277119) (lf 3277119))) (node (node (lf 103914386186389) (lf 819740902141902876) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015911211163) (lf 8053899336) (lf 105015911211163) (lf 105015911211163)) (node (lf 56631493189671) (lf 1103492972534120516) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539307) (lf 6125057705276382412822) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 7231862349700968775702) (lf 286725)) (node (lf 121506840682645) (lf 85766739329052) (lf 121506840682645) (lf 121506840682645)) (node (lf 9224227823600260169882) (lf 954875279242330188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925227) (lf 138001863524420) (lf 1925227) (lf 1925227))) (node (node (lf 684626317392527492) (lf 1144008872681259052) (lf 6789149504627947126816) (lf 684626317392527492)) (node (lf 55528894341157) (lf 1144008871808548908) (lf 55528894341157) (lf 55528894341157)) (node (lf 954875284410613892) (lf 137997836484616) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056381) (lf 7231844327605877866504) (lf 2056381) (lf 2056381))) (node (node (lf 5570224147) (lf 9329115200) (lf 882809985133166640) (lf 5570224147)) (node (lf 103915460059277) (lf 100061598449718) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695943) (lf 134700241125398) (lf 1695943) (lf 1695943)) (node (lf 3326231) (lf 5903633720499123699724) (lf 3326231) (lf 3326231))) (node (node (lf 31337759301653) (lf 810731500642664472) (lf 31337759301653) (lf 31337759301653)) (node (lf 1499191) (lf 6040387648) (lf 1499191) (lf 1499191)) (node (lf 123159665344664) (lf 134701181157412) (lf 123159665344664) (lf 123159665344664)) (node (lf 3547567) (lf 7305604288900155785236) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3187075) (lf 7010591492808599076886) (lf 1335431)) (node (lf 4228112411) (lf 954848889621086236) (lf 4228112411) (lf 4228112411)) (node (lf 96114251527134608588390430) (lf 116556286443604) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13503584176538449985582) (lf 5903588682303826657288) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 95117487743109) (lf 100059853537291) (lf 7305766425083811184672) (lf 95117487743109)) (node (lf 10846928735012479320070) (lf 8264961099116549947444) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768159698950) (lf 1130485979237498892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1040505) (lf 7453232278088559411208) (lf 1040505) (lf 1040505))) (node (node (lf 29139004497941) (lf 116557293060180) (lf 7305793463174249873470) (lf 29139004497941)) (node (lf 7449468967) (lf 100063611928630) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 1130493676758532122) (lf 6107619411) (lf 6107619411)) (node (lf 3244321) (lf 7305604284502109274124) (lf 3244321) (lf 3244321))) (node (node (lf 101715631349911) (lf 9371783742546483036184) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091735) (lf 963886874261880896) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008927826794610844) (lf 134701315375142) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3342667) (lf 7231871355800711905300) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 83572212367384) (lf 909809595483504662) (lf 4630618117)) (node (lf 87046200935750735069642768) (lf 6863008545114027376684) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35737953509409) (lf 8053899354) (lf 35737953509409) (lf 35737953509409)) (node (lf 2023651) (lf 6272559592575707807752) (lf 2023651) (lf 2023651))) (node (node (lf 385055) (lf 102262634921995) (lf 828752498772082724) (lf 385055)) (node (lf 1515657) (lf 1053941275965259828) (lf 1515657) (lf 1515657)) (node (lf 99739700883462732043010058) (lf 1130514566540247052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3326211) (lf 7010591485112017682440) (lf 3326211) (lf 3326211))) (node (node (lf 117108525670533) (lf 139647037456474) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187603) (lf 102261292793914) (lf 3557187603) (lf 3557187603)) (node (lf 14295916741) (lf 1130493677161185312) (lf 14295916741) (lf 14295916741)) (node (lf 3440941) (lf 747674511339733004) (lf 3440941) (lf 3440941))) (node (node (lf 32437539397651) (lf 83569595187224) (lf 32437539397651) (lf 32437539397651)) (node (lf 66524279136309) (lf 6711623744) (lf 66524279136309) (lf 66524279136309)) (node (lf 1144037465621446862) (lf 138001863180336) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3359067) (lf 7231979442191768993812) (lf 3359067) (lf 3359067)))) (node (node (node (lf 73735) (lf 1008892087498440732) (lf 882790193923751962) (lf 73735)) (node (lf 3422871587) (lf 963864884029161516) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 1103458883646619656) (lf 14161600707) (lf 14161600707)) (node (lf 8523800679) (lf 7010438362724686807048) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 123154362794048) (lf 7305793449980110340134) (lf 2214731789)) (node (lf 129205167022243) (lf 1053941276905127988) (lf 129205167022243) (lf 129205167022243)) (node (lf 13758980293) (lf 1130504671472320532) (lf 13758980293) (lf 13758980293)) (node (lf 3293453) (lf 909801898902110216) (lf 3293453) (lf 3293453))) (node (node (lf 84023517438318590189256710) (lf 1144042957541720170) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1387139475112869908) (lf 1053944574500356154) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430134423) (lf 1103473179177041956) (lf 14430134423) (lf 14430134423)) (node (lf 3424567) (lf 5903633724897170210836) (lf 3424567) (lf 3424567))) (node (node (lf 15944730714125) (lf 1053925883742339096) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 139646433280064) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806339) (lf 1130525564609478712) (lf 6778806339) (lf 6778806339)) (node (lf 3506533) (lf 8191048005539336503318) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286731) (lf 3391859) (lf 7010510428015306260502) (lf 286731)) (node (lf 121506572181645) (lf 85767947288604) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 1008918473428697164) (lf 12685058221) (lf 12685058221)) (node (lf 1630361895557480490) (lf 1130525565549002822) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 614411) (lf 98965375156276) (lf 7305676353091263610912) (lf 614411)) (node (lf 11611185315) (lf 1144008871808630828) (lf 11611185315) (lf 11611185315)) (node (lf 116561924366468) (lf 1103489669972656136) (lf 116561924366468) (lf 116561924366468)) (node (lf 137455329837244) (lf 720650714552205320) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 12013707411) (lf 112159246352456) (lf 999906875724562480) (lf 12013707411)) (node (lf 103365704237196) (lf 1053942375476887606) (lf 103365704237196) (lf 103365704237196)) (node (lf 14966972615) (lf 1130507970141470742) (lf 14966972615) (lf 14966972615)) (node (lf 3195163) (lf 675616913140924428) (lf 3195163) (lf 3195163))) (node (node (lf 18143619751945) (lf 810731502521712664) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638441930775) (lf 128649974579264) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232909905947) (lf 137999849750566) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227975) (lf 720657307461222420) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 83571943604235) (lf 8191183113528157863958) (lf 1597579)) (node (lf 6375858207) (lf 85769960767516) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833775) (lf 117655797973078) (lf 140200551833775) (lf 140200551833775)) (node (lf 974931) (lf 630578717843881992) (lf 974931) (lf 974931))) (node (node (lf 112710479093893) (lf 100064887242806) (lf 882793495277371424) (lf 112710479093893)) (node (lf 12282290339) (lf 9371765743541136310324) (lf 12282290339) (lf 12282290339)) (node (lf 117661570228358) (lf 1130493675819008012) (lf 117661570228358) (lf 117661570228358)) (node (lf 991297) (lf 6789167505832317108232) (lf 991297) (lf 991297))) (node (node (lf 46732801187861) (lf 1008923973335646294) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 1144014369366769718) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 137999044444186) (lf 14295916739) (lf 14295916739)) (node (lf 3227941) (lf 6272613637970259607564) (lf 3227941) (lf 3227941))) (node (node (lf 12416393367) (lf 963853888912883736) (lf 12416393367) (lf 12416393367)) (node (lf 105015642742935) (lf 116555078336576) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909938767) (lf 1130504672948715562) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457357) (lf 765693303735009300) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9463472261) (lf 963853892201398296) (lf 720660605996105754) (lf 9463472261)) (node (lf 123705863938201) (lf 819749698234925100) (lf 123705863938201) (lf 123705863938201)) (node (lf 11806208975238511067168) (lf 139646433427546) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 2056371) (lf 7231790284410349322248) (lf 2056371) (lf 2056371))) (node (node (lf 1187979) (lf 9060286528) (lf 828753594659766310) (lf 1187979)) (node (lf 32438613270563) (lf 918833288083767348) (lf 32438613270563) (lf 32438613270563)) (node (lf 129206509478091) (lf 1103464382010146836) (lf 129206509478091) (lf 129206509478091)) (node (lf 3514795) (lf 8191183105831576469512) (lf 3514795) (lf 3514795))) (node (node (lf 7822122132367603810436) (lf 123154362990688) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550840499) (lf 1144016568389730362) (lf 12550840499) (lf 12550840499)) (node (lf 14832803989) (lf 137999447097376) (lf 14832803989) (lf 14832803989)) (node (lf 3211569) (lf 882782497342357516) (lf 3211569) (lf 3211569))) (node (node (lf 85231410240267290920763402) (lf 918817893578801176) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35737953542169) (lf 139646433181760) (lf 35737953542169) (lf 35737953542169)) (node (lf 193520556818464) (lf 138002265882672) (lf 193520556818464) (lf 193520556818464)) (node (lf 3490139) (lf 8191237155624174780436) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122439) (lf 837764092583575559) (lf 7453313352777456877594) (lf 1122439)) (node (lf 12013838499) (lf 94564845617196) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1103464381204840456) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7986798647) (lf 8191029983444245594120) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 6711410699) (lf 7453376409769309945894) (lf 3288604689)) (node (lf 8633913990596238000266) (lf 7822257256844736544822) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832738501) (lf 1130512368053829652) (lf 14832738501) (lf 14832738501)) (node (lf 3260687) (lf 6051198665889813790732) (lf 3260687) (lf 3260687))) (node (node (lf 100615582834835) (lf 6641530511643681980440) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916265447603) (lf 9371954898024021098554) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430036119) (lf 134701180649508) (lf 14430036119) (lf 14430036119)) (node (lf 3391803) (lf 7010438369321756573716) (lf 3391803) (lf 3391803))) (node (node (lf 1279039888305635340) (lf 774704904660156444) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414164371814563866) (lf 112158239719496) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 128658095751330) (lf 1130511271360757822) (lf 128658095751330) (lf 128658095751330)) (node (lf 3457383) (lf 720658406972850198) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 8191102048734865047574) (lf 548899)) (node (lf 8117414157133615939724) (lf 1053928081825726492) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564735) (lf 1053954471044661324) (lf 1564735) (lf 1564735)) (node (lf 137454725709994) (lf 1130525565817438282) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 1663115) (lf 1008905281637974068) (lf 891800691847594016) (lf 1663115)) (node (lf 11611185285) (lf 1053936878858616876) (lf 11611185285) (lf 11611185285)) (node (lf 47834058006599) (lf 1103492968507588616) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523735103) (lf 7231862342004387381256) (lf 8523735103) (lf 8523735103))) (node (node (lf 14161207443) (lf 9329115208) (lf 7305766438277950718008) (lf 14161207443)) (node (lf 3288719403) (lf 7822338321638029361206) (lf 3288719403) (lf 3288719403)) (node (lf 1843405) (lf 1130512368188047382) (lf 1843405) (lf 1843405)) (node (lf 3326235) (lf 7453160222693544607756) (lf 3326235) (lf 3326235))) (node (node (lf 10330428900450345598996) (lf 6863008534118911098904) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 65424633159703) (lf 963882476215304256) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558297154224209946) (lf 1130507971215212582) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408201) (lf 7305631310497920057364) (lf 3408201) (lf 3408201)))) (node (node (node (lf 7158066364012550996100) (lf 123154362793995) (lf 7453340372176197894166) (lf 7158066364012550996100)) (node (lf 53328528777241) (lf 1053928081826037788) (lf 53328528777241) (lf 53328528777241)) (node (lf 139650796011694) (lf 117655798071382) (lf 139650796011694) (lf 139650796011694)) (node (lf 679987) (lf 7453115184498247565320) (lf 679987) (lf 679987))) (node (node (lf 7526974222789667537028) (lf 102263910039610) (lf 7010510435711887654948) (lf 7526974222789667537028)) (node (lf 11208532105) (lf 98960878862388) (lf 11208532105) (lf 11208532105)) (node (lf 1477220814650114056) (lf 134699570036748) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 3195139) (lf 8191120055436793167880) (lf 3195139) (lf 3195139))) (node (node (lf 99516071190675) (lf 117657073287254) (lf 99516071190675) (lf 99516071190675)) (node (lf 1369129474381430828) (lf 9371999931821271629878) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 963886882651390098) (lf 1130511268944838682) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3260711) (lf 7231844329804901122060) (lf 3260711) (lf 3260711))) (node (node (lf 10268876937) (lf 83569729339416) (lf 10268876937) (lf 10268876937)) (node (lf 9076653869361651925158) (lf 117653784674368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105785658228184424395685918) (lf 1130512369530224682) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3424597) (lf 882786895388868628) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000375941) (lf 83571944390680) (lf 7305631313796454940698) (lf 10000375941)) (node (lf 1008894837687255184) (lf 837764094731173932) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5033746499) (lf 1144037459111116896) (lf 5033746499) (lf 5033746499)) (node (lf 9224480056518695862450) (lf 666607519023661064) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433739) (lf 116557292929088) (lf 7231952430489609371686) (lf 1433739)) (node (lf 90068884478223274941366282) (lf 963869283149594676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053955576194228362) (lf 1130491477332590612) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 3227913) (lf 7453340364479616499720) (lf 3227913) (lf 3227913))) (node (node (lf 7822230220957885309060) (lf 8053882891) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282388643) (lf 918836585276473402) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470487) (lf 1103489671583268896) (lf 52232641470487) (lf 52232641470487)) (node (lf 3375413) (lf 7231952416195958210572) (lf 3375413) (lf 3375413))) (node (node (lf 102814874558611) (lf 954846691940007960) (lf 102814874558611) (lf 102814874558611)) (node (lf 11511056563710617616408) (lf 123153356161088) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15101321377) (lf 16845226032) (lf 15101321377) (lf 15101321377)) (node (lf 3318163) (lf 891794097462362132) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 963864887317676076) (lf 7453376403172240179226) (lf 1122313)) (node (lf 15235080355) (lf 94566053642284) (lf 15235080355) (lf 15235080355)) (node (lf 46734412161093) (lf 1103469878763061256) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577650871) (lf 7231817306008113594376) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715081) (lf 9328967744) (lf 7231952432688632627242) (lf 10805715081)) (node (lf 26941055131661) (lf 837769592960401462) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 1130488178931875862) (lf 1695823) (lf 1695823)) (node (lf 3178773) (lf 6789068428839538032652) (lf 3178773) (lf 3178773))) (node (node (lf 819738705199775878) (lf 702645111464624152) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103916265447573) (lf 102262635282490) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068439) (lf 1130507971080994852) (lf 135804653068439) (lf 135804653068439)) (node (lf 3522875) (lf 8191029990041315360788) (lf 3522875) (lf 3522875))) (node (node (lf 88521223397517) (lf 810733701544968220) (lf 88521223397517) (lf 88521223397517)) (node (lf 103916399648923) (lf 139646433181768) (lf 103916399648923) (lf 103916399648923)) (node (lf 1603336999258325028) (lf 1130525565012131902) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3441003) (lf 7305631311597431685142) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 7305676347593705472022) (lf 1204357)) (node (lf 2214846487) (lf 918820092602056732) (lf 2214846487) (lf 2214846487)) (node (lf 34638576148527) (lf 1144030862041104468) (lf 34638576148527) (lf 34638576148527)) (node (lf 61030076833839) (lf 138003608354910) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81000833945388945089052676) (lf 98964099989515) (lf 7305739403486046912544) (lf 81000833945388945089052676)) (node (lf 1368103) (lf 7527091336166825705524) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 134699302109192) (lf 56630687948871) (lf 56630687948871)) (node (lf 140204511772894) (lf 6789149491433807593480) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 1220629) (lf 112159246712908) (lf 882806689416904760) (lf 1220629)) (node (lf 3154468903) (lf 8265105215404137693238) (lf 3154468903) (lf 3154468903)) (node (lf 123159128408208) (lf 1130525562327777302) (lf 123159128408208) (lf 123159128408208)) (node (lf 3490077) (lf 6272586616372495335436) (lf 3490077) (lf 3490077))) (node (node (lf 84122774184073) (lf 9371765728147973521432) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407757334) (lf 112157031759936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304989) (lf 1130512369261789222) (lf 15101304989) (lf 15101304989)) (node (lf 3195211) (lf 7231862348601457147924) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483101701) (lf 810731504870522904) (lf 7453367393773962166294) (lf 2483101701)) (node (lf 35736342700049) (lf 1144000075715772444) (lf 35736342700049) (lf 35736342700049)) (node (lf 4362592313) (lf 123153356161114) (lf 4362592313) (lf 4362592313)) (node (lf 2007267) (lf 5682263782215928414216) (lf 2007267) (lf 2007267))) (node (node (lf 139275) (lf 1008908580441292858) (lf 891802890870849572) (lf 139275)) (node (lf 1368201) (lf 98962086821940) (lf 1368201) (lf 1368201)) (node (lf 50032947060803) (lf 1103489670241091596) (lf 50032947060803) (lf 50032947060803)) (node (lf 3260675) (lf 891787497708060680) (lf 3260675) (lf 3260675))) (node (node (lf 117108525703317) (lf 9060679770) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466419) (lf 954865381221597242) (lf 1466419) (lf 1466419)) (node (lf 186922681647124) (lf 1130514567479771162) (lf 186922681647124) (lf 186922681647124)) (node (lf 3195179) (lf 6789149493632830849036) (lf 3195179) (lf 3195179))) (node (node (lf 12416458905) (lf 918817891968155672) (lf 12416458905) (lf 12416458905)) (node (lf 9076653868811560468630) (lf 1053959967663112256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202699579599) (lf 134702522892336) (lf 140202699579599) (lf 140202699579599)) (node (lf 3359063) (lf 7010591491709087449108) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221666949) (lf 85766202163211) (lf 6789149501329412243482) (lf 13221666949)) (node (lf 1335331) (lf 9371783753541599313964) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 128650914381926) (lf 13624713411) (lf 13624713411)) (node (lf 8523817079) (lf 6124994647185017716744) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695919) (lf 6040322055) (lf 828753598283710502) (lf 1695919)) (node (lf 129204361732267) (lf 98964100382772) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336231399437) (lf 1130496974890811412) (lf 42336231399437) (lf 42336231399437)) (node (lf 3178765) (lf 8191237149027105013768) (lf 3178765) (lf 3178765))) (node (node (lf 30238650343447) (lf 8053899275) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482805) (lf 9371900854828492554298) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 1103503965234642976) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3506485) (lf 7305793435686459179020) (lf 3506485) (lf 3506485))) (node (node (lf 102264984453258) (lf 1008889887468552216) (lf 102264984453258) (lf 102264984453258)) (node (lf 12416639129) (lf 8053882944) (lf 12416639129) (lf 12416639129)) (node (lf 1843361) (lf 1103490772705525816) (lf 1843361) (lf 1843361)) (node (lf 3375461) (lf 6789095455934860443670) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9740205138888510980100) (lf 1053936879865249836) (lf 7010501426313609642016) (lf 9740205138888510980100)) (node (lf 1351717) (lf 963864886311043116) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 1103473177297993736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2089211) (lf 6125039683181291503624) (lf 2089211) (lf 2089211))) (node (node (lf 1543675923) (lf 128652189450304) (lf 7305793452179133595690) (lf 1543675923)) (node (lf 1351104630041640972) (lf 100060390490166) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 1130493676490096662) (lf 6375989319) (lf 6375989319)) (node (lf 3211543) (lf 7453151215494289850380) (lf 3211543) (lf 3211543))) (node (node (lf 963870385950048390) (lf 774702706844860440) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9002857885867424759956) (lf 1144016568390189114) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255833) (lf 1130512369127571492) (lf 15101255833) (lf 15101255833)) (node (lf 3309887) (lf 693635709696950292) (lf 3309887) (lf 3309887))) (node (node (lf 103914386186381) (lf 837755296893321244) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150620029098) (lf 128650914381896) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 61029808136231) (lf 1130514570298343492) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162479) (lf 6272631657866327261206) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 7305649325995941199894) (lf 548869)) (node (lf 103914654638221) (lf 918820090991345692) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107381) (lf 963882478497087564) (lf 12685107381) (lf 12685107381)) (node (lf 61030076604459) (lf 1103492972668338246) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 106507) (lf 819754097288069172) (lf 7231871362397781671968) (lf 106507)) (node (lf 55528357404677) (lf 1008900881376870444) (lf 55528357404677) (lf 55528357404677)) (node (lf 112163408068740) (lf 1103483072902791176) (lf 112163408068740) (lf 112163408068740)) (node (lf 2007261) (lf 7305631303900850290696) (lf 2007261) (lf 2007261))) (node (node (lf 82814444134824463330082835) (lf 139647037456448) (lf 891817184522125360) (lf 82814444134824463330082835)) (node (lf 103915460010125) (lf 1008906378532094006) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827023) (lf 137998776008726) (lf 1827023) (lf 1827023)) (node (lf 3408153) (lf 6051207673089068548108) (lf 3408153) (lf 3408153))) (node (node (lf 18143619768329) (lf 7527082313574408159256) (lf 18143619768329) (lf 18143619768329)) (node (lf 31339772796967) (lf 123151745351744) (lf 31339772796967) (lf 31339772796967)) (node (lf 14363033752) (lf 137999716040740) (lf 14363033752) (lf 14363033752)) (node (lf 3195205) (lf 8191048004439824875540) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 3219847) (lf 7231952421693516349462) (lf 1597575)) (node (lf 6375596059) (lf 954848890963263516) (lf 6375596059) (lf 6375596059)) (node (lf 96114251522628260181950494) (lf 1053958869091172436) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13503584176538181550126) (lf 6051162634893771505672) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 95118293082253) (lf 100064886784054) (lf 7305793446681575456800) (lf 95118293082253)) (node (lf 10847144907794593103878) (lf 819754094939258932) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 963883583311200390) (lf 1130488178260787212) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1040481) (lf 8191102041038283653128) (lf 1040481) (lf 1040481))) (node (node (lf 46731190542357) (lf 116557293224020) (lf 8191246189211708604484) (lf 46731190542357)) (node (lf 7449600047) (lf 1144014369366687798) (lf 7449600047) (lf 7449600047)) (node (lf 5839151171) (lf 1130494776270176282) (lf 5839151171) (lf 5839151171)) (node (lf 3277089) (lf 7453178237092054122508) (lf 3277089) (lf 3277089))) (node (node (lf 10805780631) (lf 83567716073496) (lf 10805780631) (lf 10805780631)) (node (lf 101717107859607) (lf 116554273030208) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 137999850258470) (lf 1826911) (lf 1826911)) (node (lf 3375437) (lf 7305658332095684329492) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483200005) (lf 83571943997464) (lf 6051252716781923729434) (lf 2483200005)) (node (lf 87046201075363972919820304) (lf 819749694476828716) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362543153) (lf 139646433280090) (lf 4362543153) (lf 4362543153)) (node (lf 2023635) (lf 666607514862911496) (lf 2023635) (lf 2023635))) (node (node (lf 647199) (lf 102263910498362) (lf 7231979450987862016036) (lf 647199)) (node (lf 101166211170440) (lf 98964100087860) (lf 101166211170440) (lf 101166211170440)) (node (lf 99740291179273090748661770) (lf 1103503963892465676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3350935) (lf 7231952413996934955016) (lf 3350935) (lf 3350935))) (node (node (lf 117110136348821) (lf 139647305891930) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959873587) (lf 102261427011642) (lf 3959873587) (lf 3959873587)) (node (lf 14295916693) (lf 1130494776672829472) (lf 14295916693) (lf 14295916693)) (node (lf 3457325) (lf 7231889365801174908940) (lf 3457325) (lf 3457325))) (node (node (lf 50031738724379) (lf 83570937364504) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737953558553) (lf 6845841472) (lf 35737953558553) (lf 35737953558553)) (node (lf 139652943757518) (lf 134703462531120) (lf 139652943757518) (lf 139652943757518)) (node (lf 3391835) (lf 7305766418486741418004) (lf 3391835) (lf 3391835)))) (node (node (node (lf 188423) (lf 85770967482396) (lf 891797393312710682) (lf 188423)) (node (lf 6644097059) (lf 94564040310828) (lf 6644097059) (lf 6644097059)) (node (lf 15235342531) (lf 1130480481410842632) (lf 15235342531) (lf 15235342531)) (node (lf 8523800663) (lf 7231799291609604079624) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 123151745286155) (lf 7453367402570055188518) (lf 3288473613)) (node (lf 6862972516324592599178) (lf 1144013269855305780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832738507) (lf 1130507970007253012) (lf 14832738507) (lf 14832738507)) (node (lf 3162383) (lf 5534689831825006821388) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546404981246148614) (lf 139646433427463) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11363446580124630417428) (lf 102262635184186) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14967038151) (lf 1130494776941264932) (lf 14967038151) (lf 14967038151)) (node (lf 3178809) (lf 6124994653782087483412) (lf 3178809) (lf 3178809))) (node (node (lf 18143888187405) (lf 1143997876692516888) (lf 18143888187405) (lf 18143888187405)) (node (lf 32439015923739) (lf 128650914381888) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 134702523334712) (lf 7181492323) (lf 7181492323)) (node (lf 3539301) (lf 693636813369327638) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548875) (lf 3424627) (lf 7231871356900223533078) (lf 548875)) (node (lf 6936696433977169445004) (lf 1008892084880932892) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685058205) (lf 1008918474770874444) (lf 12685058205) (lf 12685058205)) (node (lf 129207851638955) (lf 134703462858822) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1155211) (lf 98965106786356) (lf 7453250305681208459296) (lf 1155211)) (node (lf 12148056227) (lf 1053936877919060012) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 1130511267736879112) (lf 1630279) (lf 1630279)) (node (lf 2089087) (lf 6272631650169745866760) (lf 2089087) (lf 2089087))) (node (node (lf 14161191059) (lf 9060515912) (lf 107759522054192) (lf 14161191059)) (node (lf 846771849111306380) (lf 100063611715638) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101190349) (lf 1103489670912180246) (lf 15101190349) (lf 15101190349)) (node (lf 3244315) (lf 6789077436038792790028) (lf 3244315) (lf 3244315))) (node (node (lf 31338296188949) (lf 810731502655930392) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339772698647) (lf 8053653568) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232909840411) (lf 1103483074916057126) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260743) (lf 6789122476433113088020) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 112159246352395) (lf 828744802190688278) (lf 1335443)) (node (lf 1318945) (lf 1008892086491807772) (lf 1318945) (lf 1318945)) (node (lf 105015844192430) (lf 1144031961552732246) (lf 105015844192430) (lf 105015844192430)) (node (lf 974899) (lf 6789032397843495747592) (lf 974899) (lf 974899))) (node (node (lf 112711552835717) (lf 1144014370239397942) (lf 7453376406470775062560) (lf 112711552835717)) (node (lf 12282355879) (lf 837768491032854580) (lf 12282355879) (lf 12282355879)) (node (lf 963883583311200390) (lf 1130494775330652172) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 794689) (lf 7231889363602151653384) (lf 794689) (lf 794689))) (node (node (lf 83417800140907063963435012) (lf 117654589980683) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 104465350082726) (lf 100063612026934) (lf 104465350082726) (lf 104465350082726)) (node (lf 14295916691) (lf 1130504671874973722) (lf 14295916691) (lf 14295916691)) (node (lf 3162407) (lf 720652909414711308) (lf 3162407) (lf 3162407))) (node (node (lf 88520954912905) (lf 83568924033048) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802505322663) (lf 1053958868151468096) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451415) (lf 1130507971483648042) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490125) (lf 7231889370199221420052) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000343173) (lf 83571944144920) (lf 6789122479731647971354) (lf 10000343173)) (node (lf 123705863938193) (lf 9371765739143089799212) (lf 123705863938193) (lf 123705863938193)) (node (lf 1597507) (lf 123153356193888) (lf 1597507) (lf 1597507)) (node (lf 1859795) (lf 7305577260705321746440) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 112159246352448) (lf 882796790993518630) (lf 1187975)) (node (lf 58827831877675) (lf 954862083089530932) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 1130485979774369812) (lf 129206375243971) (lf 129206375243971)) (node (lf 3383707) (lf 828737105609293832) (lf 3383707) (lf 3383707))) (node (node (lf 7822230220957885309074) (lf 123153356161035) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170915) (lf 102261427077178) (lf 12148170915) (lf 12148170915)) (node (lf 14295802005) (lf 1103483074513403936) (lf 14295802005) (lf 14295802005)) (node (lf 3244337) (lf 891789696731316236) (lf 3244337) (lf 3244337))) (node (node (lf 85232590831888008332066826) (lf 918817894920978456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524816023605) (lf 123152013983808) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101321437) (lf 134705073340464) (lf 15101321437) (lf 15101321437)) (node (lf 3539291) (lf 882786898207604756) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1237127) (lf 94562295316491) (lf 7231979445490303877146) (lf 1237127)) (node (lf 15235063971) (lf 1053936877918748716) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 1130485978969063432) (lf 1613893) (lf 1613893)) (node (lf 7986667575) (lf 675614718278418440) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940489) (lf 9328951360) (lf 891803993067012134) (lf 9731940489)) (node (lf 8633913991695749628042) (lf 7896044233139708969014) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13758931085) (lf 1130514567077117972) (lf 13758931085) (lf 13758931085)) (node (lf 3293455) (lf 6124985642184786214924) (lf 3293455) (lf 3293455))) (node (node (lf 118207768879251) (lf 6715317487938654404632) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740181) (lf 102262635266106) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577650839) (lf 137999715532836) (lf 16577650839) (lf 16577650839)) (node (lf 3440955) (lf 7231799298206673846292) (lf 3440955) (lf 3440955))) (node (node (lf 1279038238836817932) (lf 774704905868115996) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414162721943142426) (lf 116556286296136) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 195719848542276) (lf 1103490773108179006) (lf 195719848542276) (lf 195719848542276)) (node (lf 3506535) (lf 6789122477532624715798) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 765694403246637078) (lf 77978150488493595035746308)) (node (lf 8117414155484147122316) (lf 85769960554524) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738356244535) (lf 1144026463994839116) (lf 35738356244535) (lf 35738356244535)) (node (lf 1126029114627145898) (lf 134703731294282) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 1155085) (lf 98965375451188) (lf 87968312590368) (lf 1155085)) (node (lf 12148056197) (lf 9371999926323713490988) (lf 12148056197) (lf 12148056197)) (node (lf 56630151028807) (lf 1130514566271811592) (lf 56630151028807) (lf 56630151028807)) (node (lf 8523604031) (lf 7305649318299359805448) (lf 8523604031) (lf 8523604031))) (node (node (lf 12013756563) (lf 954875280248963148) (lf 7453340390867895566392) (lf 12013756563)) (node (lf 3288719399) (lf 918834387595395126) (lf 3288719399) (lf 3288719399)) (node (lf 15101173905) (lf 1103492969447112726) (lf 15101173905) (lf 15101173905)) (node (lf 3375389) (lf 8191029985643268849676) (lf 3375389) (lf 3375389))) (node (node (lf 10330428900450345598984) (lf 819738699360550936) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 93694038668630720082395158) (lf 112156226453568) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1558295504352788506) (lf 1103489671985922086) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457353) (lf 7453205263087864905748) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1089541) (lf 702645106632753159) (lf 8191210135125922136086) (lf 1089541)) (node (lf 35736342732817) (lf 85769960865820) (lf 35736342732817) (lf 35736342732817)) (node (lf 1144019321196298414) (lf 1144031961552830550) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1666396739890462770) (lf 8190984947447971807240) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7527046280383705464964) (lf 102263641817146) (lf 7305658340891777351716) (lf 7527046280383705464964)) (node (lf 1368229) (lf 918833285130879028) (lf 1368229) (lf 1368229)) (node (lf 180324806475784) (lf 137998104920076) (lf 180324806475784) (lf 180324806475784)) (node (lf 3219847) (lf 828737101985349640) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626131) (lf 1144031961552699403) (lf 99516339626131) (lf 99516339626131)) (node (lf 1369121227842879504) (lf 1144014369366933558) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1744981) (lf 1103490770692259866) (lf 1744981) (lf 1744981)) (node (lf 3309863) (lf 7305631306099873546252) (lf 3309863) (lf 3309863))) (node (node (lf 12416393365) (lf 1053925882802470936) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925142) (lf 1008923970718318656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105785658223678075989245982) (lf 1130514568553513002) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3473749) (lf 891794094777827348) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074117765) (lf 83570936971275) (lf 7453205266386399789082) (lf 11074117765)) (node (lf 123156108116120) (lf 837764095536480300) (lf 123156108116120) (lf 123156108116120)) (node (lf 5570617411) (lf 8053899364) (lf 5570617411) (lf 5570617411)) (node (lf 2007253) (lf 5682272789415183171592) (lf 2007253) (lf 2007253))) (node (node (lf 1695883) (lf 116553870213131) (lf 7305739406784581795878) (lf 1695883)) (node (lf 90068884532267570048622602) (lf 963869284357554228) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1053954476615417994) (lf 1103472078591655956) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 3260681) (lf 855758703373565960) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 9329115236) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 8633995063081749282874) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 1103490771094913056) (lf 47834326425623) (lf 47834326425623)) (node (lf 3391797) (lf 7305739392490930634764) (lf 3391797) (lf 3391797))) (node (node (lf 85772310036618) (lf 963853891194765336) (lf 85772310036618) (lf 85772310036618)) (node (lf 11511308769138242387992) (lf 1144037459110920256) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1843421) (lf 1103486374658949176) (lf 1843421) (lf 1843421)) (node (lf 3342687) (lf 909808495971876884) (lf 3342687) (lf 3342687)))) (node (node (node (lf 40133852274697) (lf 1008900883591462956) (lf 6125057710773940551712) (lf 40133852274697)) (node (lf 12013887651) (lf 918828890037256236) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 1130491476527284232) (lf 55530505183301) (lf 55530505183301)) (node (lf 139654554370230) (lf 7305604282303086018568) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 1187977) (lf 128649974513671) (lf 7305739408983605051434) (lf 1187977)) (node (lf 24741897609229) (lf 837769593094619190) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1103469879702585366) (lf 5302214727) (lf 5302214727)) (node (lf 3195157) (lf 7010429357724455305228) (lf 3195157) (lf 3195157))) (node (node (lf 963853893275631750) (lf 702645112806801432) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973625493) (lf 1144016568390041658) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 1103489671851704356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162431) (lf 675621315348185108) (lf 3162431) (lf 3162431))) (node (node (lf 103914654638235) (lf 810733702887145500) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399583387) (lf 123153356161096) (lf 103916399583387) (lf 103916399583387)) (node (lf 195719848296484) (lf 138001460871230) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457387) (lf 8191075027137100775446) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 828744798566744086) (lf 1335429)) (node (lf 4228128799) (lf 918820093944234012) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705591) (lf 1008922871475208276) (lf 69823216705591) (lf 69823216705591)) (node (lf 69826438324303) (lf 5460866824533992112136) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81000834017446539126980612) (lf 98965375615028) (lf 7453313356075991760928) (lf 81000834017446539126980612)) (node (lf 30239724199971) (lf 7822239241346715402292) (lf 30239724199971) (lf 30239724199971)) (node (lf 98530627489893313900199942) (lf 137997836992520) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140204511772862) (lf 7010510420318724866056) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 15944596496403) (lf 112158239719435) (lf 7453376419664914595896) (lf 15944596496403)) (node (lf 4228243499) (lf 963870382661222454) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 134700241633302) (lf 1728595) (lf 1728595)) (node (lf 3522845) (lf 6789095450437302304780) (lf 3522845) (lf 3522845))) (node (node (lf 101715094462613) (lf 837753097870065688) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091763) (lf 1053954470104891456) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832804045) (lf 1130514568285077542) (lf 14832804045) (lf 14832804045)) (node (lf 3244363) (lf 6272640663966070390804) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630585349) (lf 810731505138958360) (lf 8191237156723686408214) (lf 4630585349)) (node (lf 53330676293657) (lf 810742495222071340) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356162593) (lf 8053882970) (lf 35738356162593) (lf 35738356162593)) (node (lf 2007251) (lf 5903624711100845686792) (lf 2007251) (lf 2007251))) (node (node (lf 253969) (lf 1053944574500093963) (lf 7010591500505180471332) (lf 253969)) (node (lf 12416491657) (lf 1008905279020466228) (lf 12416491657) (lf 12416491657)) (node (lf 58829979623499) (lf 1130511268005314572) (lf 58829979623499) (lf 58829979623499)) (node (lf 3285391) (lf 909801896485978120) (lf 3285391) (lf 3285391))) (node (node (lf 99516071190661) (lf 8053800971) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691421747) (lf 963872580610555962) (lf 3691421747) (lf 3691421747)) (node (lf 1531270608053633044) (lf 1130525562596212762) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244331) (lf 7231871351402665394188) (lf 3244331) (lf 3244331))) (node (node (lf 12416393353) (lf 954846689523990552) (lf 12416393353) (lf 12416393353)) (node (lf 1515577) (lf 117655797940288) (lf 1515577) (lf 1515577)) (node (lf 123160269340878) (lf 138001057775664) (lf 123160269340878) (lf 123160269340878)) (node (lf 3408215) (lf 7231952420594004721684) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221798021) (lf 85771235622940) (lf 7231871359099246788634) (lf 13221798021)) (node (lf 2617548835) (lf 94562832351276) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1144042956669141094) (lf 14161584323) (lf 14161584323)) (node (lf 8121147495) (lf 6272568599774962565128) (lf 8121147495) (lf 8121147495))) (node (node (lf 927837190414745734) (lf 9060433984) (lf 7231979452087373643814) (lf 927837190414745734)) (node (lf 102815948431523) (lf 1144013269855141940) (lf 102815948431523) (lf 102815948431523)) (node (lf 182524098199620) (lf 134700106907668) (lf 182524098199620) (lf 182524098199620)) (node (lf 3195149) (lf 7453376393276635529224) (lf 3195149) (lf 3195149))) (node (node (lf 47830836387863) (lf 9329115238) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638579237) (lf 963872582892437562) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104419007622332438) (lf 1130525562998865952) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3522869) (lf 7453367388276404027404) (lf 3522869) (lf 3522869))) (node (node (lf 1286173) (lf 9371954879332323426328) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 139646433263680) (lf 12416622745) (lf 12416622745)) (node (lf 1859683) (lf 1103492971728814136) (lf 1859683) (lf 1859683)) (node (lf 3391845) (lf 7010456384819777716246) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9740205143287027277830) (lf 1053936880133685292) (lf 7231862355198526914592) (lf 9740205143287027277830)) (node (lf 29140078338083) (lf 94564845830188) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111747289283) (lf 1130494775062216712) (lf 117111747289283) (lf 117111747289283)) (node (lf 2056427) (lf 720650710391455752) (lf 2056427) (lf 2056427))) (node (node (lf 1812111379) (lf 8053587975) (lf 7453367404769078444074) (lf 1812111379)) (node (lf 1351106279510409228) (lf 918834384642506806) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 1103473178237517846) (lf 7449731143) (lf 7449731143)) (node (lf 3227927) (lf 8191020978444014092300) (lf 3227927) (lf 3227927))) (node (node (lf 1253401) (lf 6715425574329711493144) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 112155286896704) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101239449) (lf 1130514568150859812) (lf 15101239449) (lf 15101239449)) (node (lf 3326271) (lf 6789095454835348815892) (lf 3326271) (lf 3326271))) (node (node (lf 121506572230797) (lf 837755298638151708) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227824150620029082) (lf 139646433427528) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13208400242012121219142) (lf 1103503967650562116) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244399) (lf 738672805482364950) (lf 3244399) (lf 3244399)))))))
set_option maxRecDepth 524288 in
private def p40502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37a490ac4450665481e8f583e7060636ec13180691baa03b418a82f1057e37a48fb8445070a0ccc8be82a4a40720943975201904e1c328f5c3e70d971a14340867f061a0c44049832b0d95476618886cb84d60bba1f3d16f1b760f9c3658dd505ea332c078916f1b761b2c6ea83e705ea332c04782f31b0e015c8f58de90166080467981f51a8248040ef91d8a403064490151d987ce45bc6dd86cb1baa0bd4665808f05e6361c02b80b3040233cc18a808b0cfa03fc90391d91a42019c111920102c61bfc35d86eb0196471c8a68e1ca3b30f9c8b78dbb0d96375417a8ccb011e0bcc6c38057016602dc8ec84e91c32163c70e85690d0219f42c685c6a42720943c451d99baa0bd466591d909d23862908c0cb241f1c34906c8270dd1482e2e985c2a3b3375417a8ccb040233cc07f808b23b100260e7870d0e221adc35f86e90f42032c00484c4a3b3136c33e914d09de387470291c7044e4762903c3e722de36ec6ea82f301d6361c901c2c3193d48068f58de90d0219f41c2838f086e0cb46d351d988a6073c26291cb8e22200c3d051c58e420912365cd630d0219f4365920703be47ec6a0843301a2472a365d16f1b7647ac8fb9201075a369c18e826300d20e146b191d9238a37a4045817f031e33cc08481770ad238748e392092406032c36586eea4131a0433e91c0a40f1a0433e91c122de36ec8f591f724020eb46d3831d04c60e146b191d91bd2480c6ea8069088a0a94121872f104a1c82902c0cb239a1c82901d2011ac647ac8e286850d0603940748ccb193e023c02691d10166084c0ce8084a40347ac8ffd1f70d0219f43268643077247f61968432a3f71a048fcc09103b1472e8e581e3011e332a8fbc6810cfa10c28e2c64d0c8601bc03883b9238947d635986d100f147ae8f591f38d0219f421951eb8d0219f421880d101aa45bc6dd83e71baa0bcc6c382f51996015c059832d1b4e098c1898385074a348415f8c9f23e2358c0fa820123d547c603482a50e5e1acc36880eb23b247c40c3800300f147c6034818702c647be15291ed8e02200c39a51eb9a820404111806919e60afc64f8183007603ac8f4c16300f2479e37d91e5904a1b428f1c72323bf209c37b43e78cfa0f9c54286a914cd4776026916087cf0f9c33e91d394e61ab454c51bf9056202a8b7c6810cfe44de04991dc94a713a426a43e787ce1a0433e843108660e141d683130656369c6ea8dbb00d2098c152872f0d661d2c354833487cf474c340867d1a420f9c70e843301ba0cac2e38dbb0aa6294c546c0fb020246fa53dc09522dd0f9e69091d30d0216bc1f3858f1a8202440ee91df01f636ec529c0670d0219f42188433070a0c4c196816b1b4e203e38182630d970a94348c6c30e6d0f9e2d785a7151a1a0433f867d0c96190c70c80952302477c2bb8dbb14a629ec2f186090fea1b2c40783e71a82077401884d90b1b037421943e78b1a0f9c34891368fe720a43f951e18e6e032c36186eea3a31a048e851df8d0219fc8eec32b05d5474e340867d23a610ca8edc6810cfa0e9421851d98d02086c10e8d411a42475e04891d0a3ab098c15251d38d0219f406a80dd23a638742e385c323aa35040ee81111a4208742e98d62a3ab088c2b48d20a3a71a0411582271a4235048e8c11103b9473e19980cb0e96473641286e6a397077c0f081e319e6332c8e4c0550165471e33f84fd09f238448c08e18a38b1a0433e80d9086d470e2a78150a383034421951bf9a8246f634091ad81220772546c67d151909d68d6876a84e709cc13a8654a37705c41dc51b9838e07aa8dbc365236b20643abc8290ead46be32c91aea36703e412c51b18cd612642ad51af86960df23b0c82b0ec146b64158754a357195c1a6814106f91f16291853c873305841cc47b5901e18da38dc71b0e1320743da46c982c2164c3e386c90f7e1572366c6cd0e111b3e36787c50b2146a62c983eb234f1f343ed8772a34b1ec48d1c82b0f8946860e383eea33f156c25f87c10b221b2c3e4519d8b26466e31b87c9103a203a8ccc55b232f1ec43dec82b0f7946561b2875d0d9a1ee429e4a8d951a1aa45355193a31e19528c8c71b0eb320743ac518f805e00c42f6518d86560b9a8c5c32905d14626290853aa30f00740188484a30b0ffc8bc809304d60cac174518384d60c0417345718ae615c408d5181812a142423184d8a2ff0cdc8bec72f22f720943a544038d02102420151798d02100a3bbc8250eed09560698254a2ef01cc25441af80da03d40d78084a2eb1e3c8b9c8030e0145c6203834d06f515d62ba85c10ce605f2137c0d701b600d2136c26d04de1952253c0730a12129a8b7c50b09b145b60de858aa2d703d40d18252a2d3043c29a51678a0e16fa8b2cc550ce230c28b1c0f5034609528b0c0f500da06ec042515f8cfa45348a8515d8366162a8adc0cf04b1456653884091695455e33e867f0d022dea8aac5db0d19454e2e7868ca2a3325c2c78c9aa28f025422e9146a29f1414039845b095145362ea914b8a0e170a8a4c06d01ee02128a3c4e50a06134a8a2c5a32287104434651418b461a3289fc27105cd44f640c87df90521f7a89dc59b0d1944e625f8596a26f178c31b51358232075a899c52d0a5e00d2898c347082e0fa2897c27106520ac2896c5a90a4a1642895c4990965) (ReplayFast.packedGroup 6 0x8c6515808b244a476c92681b1017a0c6c34286830d0219fc3659273042a49fc94282f501ce29fc52b8a8f23e627b416880dd038e21ec6938d23150e08c48f55285811632bc6538ca90d7e03b410d91e090f71a0433f887b14fe295c54789ed0c0e14540e384d51a7949fe33f867d09ea140427f92291c1a025426a85150b8549ce340867d23824a12515d22523b649340d880bd063649fc9358d891b6a320427f80eb24e632cc01c8789096236cc8a38db7145628d607c9284945732cc69492270d0a1a0c33f82151a92078c9418a35097e28aa942c1a724a54a0e10d81e32503032c04e92758dce209436e5273a4e649fc912926b190236d40479275096236cc07984ef00b202da939c0bd24fe48949358c8101d606c46da84ff1b12476c926831b0d0a1a0c3658309011e49d402b84b11b6603cc2779273091a02d406e854f0a3a1774109526b8d0219fc049832b05d649ac365527f8d0219f4904922523b649340d880bd06361a146c480f724f20b0c1848d6b04be0a9c39786b30e9649ec659927d81ce0be419b527b811e0134059527980de1a143419277010a068c0ce8212a4ef1a14341804d009e085a3c4c0390d8601f415386d1002a1acc3c484a094a7140c529522989f613fc70446c78f26032c36386f08d871cbc39b86b30d861b443c89228a4eb4894935808f23b606c405e831b1b1236d464084ff01d603cc93980dd14a636dc22a84a10f121e4435986c30da21cdc03e8005054d49ce9268d29244e01bc340867d086e037c1c28507055236e4399822724e31aec937c6eb019549ae04786810cfe19f419582eb086e0c0c1d282c6a4c3032c37386eb0d661aec368878d245348a403e5251902a1e32924c7370faa1e428edc06900d636728e8c25d05dd1afe13182a6817b48940d88d8d2492474405e80e10d7e49b46d591db009a098c9268d2d011e0c9493087310e6e1adc36192510f223744283925b00d219f45298dcd0b8e492c2a992659b92498e2fe8455094949861929264a3b736349368dab04c64934696806f01c202f4047832500d21a0433e8c8501d235348ed914d058e374402b92510d6e1cc493182a7070a17f421b8dc901ba49762b684aca4a3023c92d873d0f3a49445298dcd0c0e163c16a84c905e2136c05b4a53811e19fc52946bfa3a2038405f9249036248946c6832500d2341c9368dab04c6497464280e91a9a48649308d2d054a040439a86bf0e02058c0bf818319c2499e1008252a4bb489416292578d0219f43268643077210c2911c4550ab212928e8d249011e48946c681b124d649b46d591f301b203748e8922324cd4746131925b064a01a433f924d1a5a474415385fd1b92460492e8dcd0196181c37486b70f3a492c6e8858f0996113c254524b8cfa495a8e8d24d1a5a496c19280690e661aec37580cb23a2089c6a6924b1ba149b6340867d241149ae340867f0112022c6968dab237a0cac934c02f05dd499e92d832500d2032c37586bb0e664996930926380d21a0433f82a523aa09746d5832b05dd4986340867d1bd1488e04791d12446497e90c8d4ca4931a0433e92490861474610d821d1a5a4744683525d8cfa493469682271ba2495e2b985c6a49348940d88d8d0d9645bc6d58263064a01a41c282a50e661aec3758cb7010e496c32686432492032c07080e51a9a495c1dc83dd24a5496e33f84fb09fe49666e691811b91495e65b80870cfa45346e885010196038c64281a324ab03e4929c5dd04b5494628085030a0a37346e4860708aa163c26552498cfa49249268d2d044e086c6e8924fa29a3532926c09123a1492e33e920aa4931a0433e864d0c860ee468383dd043a08ac2198d4d1ba20344442c5d304b521ee33f867d110a21fc30c887aa48f032c37386b30e960cda922d1811c19490e07d8101237a34a2920cd39230234f291fc0790006058a91ec6df2477209c3a65239812a48de28180dea45b48b40655235902a1bfa919c0ed088a473a918c6ff245f2054375522d8dda45cc0b14339867248ae3618752a453001c25052278112022c6945225865a47ca8e4d1c924420bcc911cd2d0446341a910cd290446340a8e4ccfd044634923b3c08f040247221eac06706c206141ea81630ece487e41286faa43b019c01e80e9030e486e03c91cd81964734368471190061c426bccd7918f612c46be43e78d0219fc13882ee836306c41f386850d0219f490bc30924130cac219517da2fa0cca8f8c0cb0dd61aec39991e4a3d70c5c03486810cfa032c37586bb08621ccc1c282a4a3cb47546f4c38508612a368f2872e836337a40bf91eb23e2358c90c8d4123ee0e141618c9f00ca0f9c6ea83031b760c540d886b30df61cbc8ea8da7075a348454692078446058a0d8cde902fe47dc6ea82c3193e03ac03291f11ac61a0433e864d0c861b4403c9207007633cc21981b1065a0ee26f4d1f7070a47ac1f38dd50586327c075806523e2358c1818dbb062a4824340867d0866094c19682011b4e33cc8ea803b0e5e1acc368921700f237a40c183a51a4148660fa91faa42f03ac03286d104a60804679803b032201e2903c06502fe066c03c803b19e547c68f9832d1b4e47c49038c9ea3e347cc1968da70d0219f421891eb07ce37541818dbb04c601a4076831505e20e1415291f10e5e348435983a50e96)) (q (ReplayFast.packedGroup 6 0xb141608cad1afa31ec90c84ff01d647243654de981160c6c6cf826323aa1cc435b873d05aa0bcc1608d7e99871a0433e922f198648246db4cc380ce1a0433e8431070a06c418d867f230247cc1958d891b6a13fc2fe82a90fff1ccc35d87ff0c452a1633f8095230213542748cc294ff022c1688231036202f418d92250cfe2a146cf8d011a8e460453f84ff1b392a1605e82c506620b0404582d1046206c418d867f237e0bcc67e8d7f23e2460410e8d7d09fe1b2a198c0ed01d631da168cde9150a0b4413181b10c0e01a404680bd06361a0433f867d08620e148ea87310d6e1cf416a833123ff2f9c3528be89bd306c4168860723fe37a454284fb011a02f418d86cb043a088c8df82f305ea47c41608d25243232b28f8c2c11a8946fe1318069237d27b6340867d07ba10c2365c06906361a0433e91f085a347fc6f481b109f6023405e831b0d9645bc1688d4913da0b1464049ed843a487492542d1836202f4118808d09f62a146f491ff0d9627b4168916f248601a418d86810cfa47cc06880dd08620e141ee825303be488490c8cb305f2492e1608d6aa443023433e92211a52032c37486eb0d6e1aec38686ff039e05ac2c785530b8e36e24f6d16f01c203b407580e71a923204659806d037227b2168d16f05a20874910924b1a910b4603482d0a49745bc8de810b19ba47ec0ef831b243232cc020809b23cb479436f46cba3fe37a45428069036213ec0468231017a0c6c34282f10d9649b418482bf190203ac923821d244248646a451ff9bd22a140d88231017a47fc917d26d1a0547fe046831b0c0e098c16282c118de33f407582f323d70b5439e91e5a4760cda6f4c23123fd312e1798cac835f013c0d74a85846248945429256952700ec03c4a858362489405e926d1b12181c342867f0cfa0b041848d6705e62a5c3548a6e94ff087416282c118fe48746b34a2b81da491a118d2250d0219fc53f8230859b367c2fe8e08846349340d880bd0636489433f922714560b341188d9f012a1a4c5298503228e32bc26a8d9905ea011426d8337247a027a540c8270dbd295e91280bd14ae1a4e073869294af06c4912867f2302367427f91db017a0c6c52b83370e961acc8f28a8114a61b2a52bc2f50d27294c6574231836248949268231059a0cd45159227017a295c0d885fd04c601a405e831b0d0219f470486931bd228ee0d885fd017a1a0433e861b0c32294c3658cc3150a297407381c923d51a4e0d885fd017a0bd45298cc2866b19fc6938d3d0bfa460469c42cda49a08c491281b1059a349c2fe8d3900de141492e42cd836228ac05e92251526493491386070cfe19f43498607249a19fc33e8da30ece476c625860709f612ec18d82cd23ca1acc3a58337066a038407680eb0d5228ea8f2c6e70e760b5416b82610392359c06582c301d631fa166c60709f60c6c340867f05e6359c16182c118fe3644075844706761d2c35987fd24961894166915f8d4a2de2549c1b11456181c27d84bb249a489c11880bd063619fc33e806904c617f454991e522be48bc92586b30e960cec939c6a924d71ab4631524b8dce1cec06581c905b148be33f867d1895457e178924d0cfe19f407080ed01d6039c90b915f1897312c3528c48a2bf457c93c927aa42f330c3b38cc8947719fc33e9157038e28ec93c915fa2be31da8f2c26300d2181c18d91bf8d0219f46f4c2d50e7a1adc39891e498bf17c45a7c637237e1f72549c1b11456181c33f867d0d27163c3498c4a945749349138231036202f418d92250d0219fc33e8d891a5201a42fe8db523021d9c5158db71b7213ec113858f01961ba437586b70d761c343ce873315262d3c621cde905492d3e178867f0bfa36d48c08db709f619f4008801504be073c26584c51ad6077c30c8099128e32cc079805701652a4e03484fb05a30c6c9234231a49a06c405e831b244a19fc11891810ece0b445498d891b7234a46db8501011a28ac03487671b721a0433e822701961bac35d84310e660e141544a2b80de038407680eb01ce35246408a2b19652a4e340867f14ff024c19582eb24d61a14340867d0586485a168c2310ece49340d880bd063648941688a570c0e2a3c6938a7f1b452a3e045806904c61afc16a8731150f209c39e4a7f8362489405e823114ae181c33f858f1885295e04587670cfe4604926806f1a7a367c70a822704c614048f580e101da03ac0738d5b192e3314515c1a313db0134042487ba45e1cca168c767249a0c6c16884fb0c0e188c3ff86bb0e6621ec6d1895980d21afa43dc67f12b2310c35f858f1a4d0b4617a82f305e2022c3b3867f23020c6c6628d9f1afe385403486bf00ae140439887330d6e1aec38686eb0ffe188c16782d08ecf143492542d1811e19fc8c0924d1a7a0c6c07985050166492c0ef8e150a02089c06581cd01da03fc6ad876719dd08c60d880bd0d0228ac118808f05a20bc417980f314a621ec30382cf1c1235fc5a78057058602dc64b84ef096237f243dc67f0cfa27b2168ca2b05a208c491291db036202f4529868505920c2418d867f0cfa0b0c43d860713db317c3528c5c90f7367c64b86bf01d645fa168c2311456022c912924d017a06c4340867f0cfa29fc52b8a8f15260b44303861f01e6294c6cf8d3d0392071c8f589ed01da03ac93c915f1ab5) (q (ReplayFast.packedGroup 6 0x21c6e086850c761934321867f1b5e0c3418a82d514de098c1308d951aea0acc1db8dd906fa292c1e08a4085af49343b582d702521a143268643077a0edc15783e705660c2425e476b82521a143268643097a1dac1de83b7055e0f9c59a476b8cfe1a043b54121817a19fc3408d31024225943b5c76b22be455a4b2c0bd1a62048416b48bf8e7645ec19942d78cfe1a0416b4121824234b405e8d3106320b2c32686430cfa19fc1578d27077a01a46a088bf1a46087c21f80ed11f62fa48e7869909fe34fc3b38d38917f3504696867d0cfe11045f48699229a34fa25ec67d0cfe1a0445f4121817a0b2c0908d31025219f433f868107ce12f445fca59152e106453744bd8d0a0adc18442d78ed62d22094c6850cfe024c047830d10fd048669380691a5a02f4698831905961a1433f86812496348c4b2915716ca296446088bf1692106c21c8af923a234bc39b873307b20f743ea881515622684360873f05ae34a4177803304ba09ac18880f104a608040588cd109ae2d5c09481211a7a12f400b4965a496348c05e91f71a4e34b469882cb0c9a190c3b583b507ba259407080eb04a649e463949658ed60e1418c867d0cfe49ac20c896522fe4746034867f0d024742935c0690cfe1a0447e83330e9e205439991d1a3aa0a948e88d28a49702f469380691a5a34c418c82cb0cfa19fc340821f087e03b45a488fb17d20ccc8e7841f0e9e205439982a90c4235028fbcd271a621934321867f0d0233d41de83930ed62be259ac2b306111dae33e867f250e19f433f8b3508322c32165c2cb0ed5457e20d8af88ed7455c33f868122bd0b2e05e82ca8def0d041b142cba4d637048fb926b1a62493468682f124ba36bc165927b0ed620ac3aa82f305ea32ec92b8ce701fa1bdc1a08363077e4a2422292191aa547de935927b0ed620ac3aa8347251e4a4c1c291f705e249746d7924d1a1a0e3c948924aa4ff37cc27d8df6a4bb024433f86812519492e6ec809105e219fc3408d7506c60afc6458dc1249632ec17a8daf04d60bb2925c0eb24ba4934686925719ce03f40c18a57249649fa949c38523ee365494982b71ae94a4e8de838523ee0244178867f0d0200bc1768daf25230bcc6e0528f870a49ac33e8681086234c2946c2ed251700bc8de527ba4d649ea943c41f082e2fa2935d26b08324a1a944d24d0c9a190c33f83b716194a1e935867f0d4a2f9a935c67d0cfe49ac5f4527b87d60fb41a4834706820b2c37bc6f7017a49ea942c0ef02fe021293dc2f11a62322c9268d0d250a32ec077927b24ae07d46738d530302493468680ef24f607d46a9821d24ae339c03381630df61c0441288030dea1cd493f91d5008e365415a8d748def1a0405e8d310122493468692871aa6077490c810b1976339c07181830ded4a1e9268d0d01d2061c37bd25d00ca01e436988270dee49fc65d928585ea370293fc0910d02495c673812f03be076292bc0910d02495a92ec0910d0200e401d8cbb19ce495e08581f903b5492e37b88270da5490e69486071a7945468a88c72a45f03bc93d5221821646f2653d221245e328c0f08ca6a45f079c0f18cd0a443335469181e51951336666c818119f947c603783a502e91e261a08788a393032c906873ca37f209439d4c4b8d5a29ca621cc43189632ca6f4c67f1b6e46046da4d798cfe135454284db007202726b5c06923aa0aa42fe8db49a2320543994cc39a0633746408cbf8306058a656c0eb01ce319a621c2f905ea35aa549c725151f205436a4a5780d22a4a35dc6071b3d1ade0c382428d2719fc27d84ff1b3e46046ce42d180ce032c918816a846319f452b40bda44a06c4340867f0cfa02f418d823105a21adc6cf8d010d2602548c080671b3a13fc9368d89011610c41c291f301ba136401891bd1a4e088c08080cb0dd61aec37f816b14af154c2ac85c71b451ace37386b314771d2c19d46b78462489435b925693db0c6c19d46b785821ada3c4c36304ea0faa365c82b0ed51ade16881b1017a0c6c33f82c50d6e46046bf8c9704be03ac365833700d21a0433e874b0d661cbc62146cb85e20bcc8b78db68d6f0b1416881b1017a0c6c35b8d7f1afa29fc27f85fd18f635f40348a53228e32b46bc87888d6f06c405e823105a21b2c4f680690636489412f86b7192e0b34075803d054e1cbc35986d100f2061c92a8d5a8d6f097c0d880bd04620b4436592250d6e19fc04a8a570bfa140c54284d9010e0be40188a3b237a0cd252bc0bd14fe097c4f6806903620c6c153872f0d661b4452b8c93007a01e40c38d5923e603449294a7f81d6039c5298c6694af06c427f872f0d661b7404a80bd0cfe29fc5298503228e319c26a8c8f010e0be40228a5694ff1cbc35986dd007a1b0c25880950cfe294c2819147197e135404382f914af136c04f46cb80d20c6c68c8cfd18de345412f80eb09fe17f415386c30962451c68846b785a208c40d880bd06364894340867f0cfa193432184310772330c35b8d011a3246041608d1519fa17f41798a8e8d6f489405e823105a2330c04586430c9a1a0433e843107720e140d8867f00ce37a404a86b723e6037426c803114ae46f469346b7a44a190c33f81b1017a0b44340867d08620e1432682310772330c0338de923020b24045831b04c6475439886b70e7a0b5417982f514fe) (ReplayFast.packedGroup 6 0x38160328e11256e3812377cdbb0dde038c94748c98396471c113808900ca4b444648cd1259a4a1c0659147257236ca968c0950cfe1a0407080e3251e0bbc012923691931054955867f039602548e382270112019434080cb0dce209436e88c90dde4afe177803324a7140c26c4dfd8072027a377c699238e022411384152556019406586ef0faa20149668d890bfa189a464c095011219fc3408dbb05d60bbc178803304d6135c6c384db09d200f404f8cca8397163c97d858f039636dc46483131c32471c113808900ca0f9434c8dcd01d6032c37688030ef6110421141cb91920c4c06880d901aa163c70c91c7044e0224032832b0f8e37cc6cf8dcd0d3203ac06586e90dda209c401870d0ef6072c2138423070a0e4c1c5843f25a237846ad81a504a605d40ef80fb0399072e8e38089044e232418980650b1e373407580cb0dd2209c35a80d50f8e367c70c832b1be61a6406e80d90396232c166914f1bfa00fc25684a90aa6113c00b82a10ada0b4496848cb81961bbc3ea88050c4d23262c78e19238e089c044806525e636dc1909253119237cc97e80cb0dd61bb440a88030e661dec91292f8919336dc33e868107ca1a6446588c925ce037a929c58f1c324bcc6db8321238e089c044806524a64bf406552538b1e38649798db7064219f434086eb102a1ccc9298df3086e0e1497a92251b3d494e37688030ef6141470480d31c320c8411383e50d32108c95f8dcd087e10e46ad8de1034a494a979c58f1c32471c113808925fa4bcc97b52fd81d6373297dc0bd1be54be6190867d0d02367c97c8df3086e0e1497a52f98642089c1f28699084611046e652f780ca19fc34080930f8e0bbc6cf80250066097419291e109520b3297ac06523a94bce06d80d70b1e38648e382270112019433e867f0d021f1c1778d9f005e097413583251afe032c01e86e70dd6209440a86d10e6601e4152817f070a05d421b92d1072637ca977c06509fa49c497752f181d6038c65b52ef80ca1e3439984a109621afc6cc52ed8b1e089c0448065251e37a46d980e3007213f425892c8a5d712c493052e981961b9c412874b08820cea970c67f012a136401392e0a5bb19fc340809305de009496e52e79b9a36dc342868101f203cc6ad92e5998a0c34971c2f525614b8633f809525be135296ec6850cfe1a0404982eb05de037c13592dca47f127c03d855302fe05da3a9d23f0faa1d4c19d52df8a32037a96ec0f306214b6e70e85591a414b663258643091e15dc33e8daf1a0636e46dd85590d3230ba96bca5319914b565298ccaa57f386470a8699257d4ace6fa8cbb0b1e4aca947cdb91966163c94752d39a4237dc08083e503a50b666868d1905b24aea378c6f101952dee1f2867d0cfe1a045bd52d19a3a163c68c52cf8cfe37c46fa91810b1e37ca966cde90b1e36e2965c699084d4b2606586e7104a1b4403e52c78a9e06842c552c589b61352961c18302c94b06032818702c94afe32585a70c86123c2bb867d0d022da45b0858f0ab23462921c1212486350295eccc51996163c95dc60709954a1e18f9286a5731b9c41286d100ca4ade01f84b100f92dee303869516f50b6618f83e5002600540e984c305b1498603292609343061c4d05229a452384427b8e18a56b1b9c06552b394a637ca958c43f07ca2942957d28d063236ba956c26323c1490633f84f909fa4902359c0cb087e1aca955d2ab064a0c9c6ca52ab9b4e0c8c6fb52a995e24a62922d2451c294a9e21f8bcca54b0bc419b52a38cfa36bc6db86990b1e311a950c5fd0d7d4a7e3038b64a3c34784153524b8cfe13ec27f924aa53b181c6d7480d9052203431b529b8136206e40d873695e319f43408af1082e106c5b452998cfa1a045828bcd083e2d0294ac06525294a5e1f2842080ff019403f5295807a01e2949c18701d20c5c8f452918116021c0468cb3251f294c6db51f580ca47d2946c31f062a3702944c6af04894a1e1938dbaa4f736bc1c68daca4eb10fc19d526b9be60e346f051e980ca48fc3ea8737054a004400291e8a47f019436c8703247d471e28091c690f721ec1544af18cfa1a04593841915e1492e6ad91811ab147d68fa86e6a41f37041c98d06a41b005c065920d0d691d0637782d30faa1d028fbd1f71a814816037856902ed47de1f28dbaa3a304248f847938f021e4a8dad1b50ded45ee93a80caa2bf1ba4065515787ca032c90781cc99a3024c3e34b578d5a2d1259aca9304852be654786e0956314942d48592952f022c1694a4b8ed6032a520d1bd02160862515c68506211f1e33f86810f8d1db6414876c93430194074821d0486058c91a872492cb0d048db481b8faa1b923c4c4190f111f1e138832905dd1b063ea86c08f674814123476b90061bb239dc8290f8d12f640e881a87cf1bbc06542d79a62493468642cb90521eca0ecc34106c904a61a083ea82430b2c05e8121249a0b5c68683e71aa608740338dc102521a14341867f0d0207740ec802f0062042c10c84bd1b5e37dc39d84f509f613646f9473b862a022c51544bda49a343410e80ed00ce19fc340925d05de02c406e831309aa37dc6f9808d09f6491a1f3c12905ae49346e0867f0d0207740ec9219005e042c0ef8cbb19ce021c073804101361b7c36e8827104a1d3439d83e705de0c4c19b43e79976)))) (q (q (ReplayFast.packedGroup 6 0x1afe967808901420f940e9800301f61a0445b867d16d201948ea86bf00f20e146cc817f02ea4b4a254c729259e022403292ab01961bb440187d10dd2209c3ce80a10cfe12a46f892e71b5e01cc8c092dd1be603448a78ded08a6131426d84ad0a3a154c2b385c90b6237d2254c729259e022403292ab01961bb440187d1014212a46d38d9d1afa01cc28292cd1b4512a639492cf0112019495580cb16e619fc340894701262d8c06c80dd1ad6359c92382f1095200cc1764d998cfe1a0430c92f716c935ae70892f50959251e3948b73014219f41978dbb1bd236d496a84bb00e636cc7068699128e037c07c92a71a912d8e0498b730cfe1a049774729a59e022403292ab01961bac40a87330dd2209c39e870d0dce20943688b73091e1ca45b183e51b2a4a840d84b638142022433e867f0d022d945b488b903a607445b1801101fe077c30c82d319e6381417882f500ba332c623c0f301651ca695592cf16e60224032867f0d021ca46ca8daf0362024c2fe91e115e3097417682f1248d1ca605092cf0112019495580cb0dda200c3e8867d15e2369c6c487291b324b246d1472981ba140c39484551b3d2bc605092cf0112019495580cb0dd6205439986e7104a1d2c5b9867f0d02311c049924706760bc457882ed070a09741524c47891e19f43408dbb1ad617f45b1841f188d4bbe17792ef05d54b3e112821b24da4b3a977c25d05e24bca5b9c0bd011201946e082251baa0c9c06586ed10061f445b98dc90a0a01cc6e08dd5044a028497792cd1ba12dce6e08225011201946ea832701961ba4413879d014219f45b98cd11b564b5c5b6832096e72dcc97552598cfe496297bc41906754bd62a9856d08463482979c08900ca032c37588150e6602848e782a5070a2bc2977c67d1bed4bb640687eaa5d719f46e08d8d1baa374434c85fd188d4ba66e885591a0d4b5e6e092e11ba94b5628392d525ae4b9c9708e0ca5cf14146f852e18cfa1a041f2869916d14b5e2828e10a5ab14146da529f8ace36d2706c67f0d0238346dc8e1d23020f9494f8e14864302840448e1d1b720c8470a92d188aa4aea967c225044e37d243dc87b01954a7618e91d4927719fc049929d12754b36959855309594b2634c92b3258b311c24c8bf4a57f209c3ce44d5812a135295cc56d02ed4ade03280cb0dce2094368807d000a4782959c6990b6d4ab6065923102c949c606586e70dd6209440a86d10f1a01ec003849ea4db19f48a68d52a4c319fc26cc09509b1493e33e924ea44b10fc5a451fd8cfa13d452e4423844a022421151c3859a4ab26ccc67d14b935f633e8e011b39359e04986eb102a1ccc37388250e961b4419380650cfe1a046e48d6705e20bb4017825d04d60a946be838507264a5468a817f02e9359e19383368e53024c37488270d6a1b9c41287290da20224032867f0d020bac17782f1003e00bc12e826b1ace00f400b8079051601f407f817f06ba12c466d91c31b3138062868df78ace171a6d9c3270112089403280cb0dd620543c6867d1b6e36246fb8db50ece14346d98d029bef019433e84550bfa12942a985070b8d02865b980a09b67171c08083931af3154c1684b738cfa2db62838a5d8ba2170a501c39323d11bbe18c83231b19108e080839305a10286050842314061bbc190ca5d011208941904a5d81c64b5a190ce1d064219fc8c08e0d09fe025403280cb0dce209436e8dd114a6140c2138cc89407028470e867f0846460470684ff012a02246dc87c71b460c942fe8a0324da37d41128a5c940702845014a5d94ba19fc8c092611c19297633f91811c1a12c48a38e00884702842118a0381d63742464c5fd16e5108e0508e1508461bbe05e8df48847028470e84fb011208940328dd103970c9c97440a18396028437784231192038c91292b2919302840e586ef084606c41908095238e089c04480650cfe032c37388250dba48946e08b6d2565109e17a88c88847089c04483e514060c7c16491c700ca032c6bc86ed0d32200c3bd84270846294c340867d0d0a0c3452e82b705762df462183c91b7d35e68e3831f00ca032c37388250dba375404a867f25aa2db617a850311934b146fe46ef8396280c0e580a10dde2db40d880950cfe037426c845d089e0c4c8c091c7044e022403280cb0dce209436888c925de17f495b8d9896db0b2420a832e919302f46f846ef8396140c97040a18cfa1a0405086ef19a247f46d746ef814206c40e58095238e089c044867f0dde232406e8313065613649678d951b8211742fe80eb25d637b2464c6ef039619fc04a8681257d06c60d88df68ddf028433f81cb2302471c113808900ca36ec6c48daf064a232496892710ddd23266dd8d89064a072c04a867f01ba136422e92ec8ddf1ccc192867d0d0210dc1c28d6a8143072c04a91c7044e0224032867f1192037418984d908ba028466892cd1b6636ac01f84b101d64b22050c1cb012a19fc46480dd09b200cc18980d90d021bbc17680a11407294c97840a185e2190c33f81cb2302025426c845d006213548e382270112070c03286850d0619f4340864b01961b9c376882510061b443bd8e050d32294c0508427070a14545b685a916c215dc0ba81a7034208546538a028143022403280cb0dce209436e867f012a135426d81c7014235e465785fd1195) (q (ReplayFast.packedGroup 6 0x3ac281926108ba34d425892b70d8600341534231814204841668cd117ea49345b482cd19a22fd4340809103ba042c620924d250e08c4032867d0642382468c8cef1b6e00ec0c1808b23ea032c27a91c71bee3852190c2cd19a22fd4340809103ba042c620924d250e019433e808d0642032c27a922909f213ec6fb8e1c864302840908cd11276019437388250da20c8430388b719b90c8637388250da2019445b8cf2859b08c4050867d25560b349268321045207447008d14864308c495582cd0d0202440ee810b1882493466192ab04620b34048924d18821a040ee802f01f6042c3c58701101e13e427d8320901f497404686810122077408580fb1882493403280cb0dd6205437f880f011a24ba407c0651a0e33845428d8c8e031a0404881dd021603ec9268701101d0b360508d4117ea34b469e8d391a4e023427d82cd045207443b38cf4859b03ac04980a100ca19fc34080cb0dce1bac41288150da21d2c39982cd19ea0e4c57882a4859b03ac049867f0d020b3401792a505d90b36039809301420194166929500f2349401b803f04d600d422d8d34859b01cc0bf92b884630284090823119a22fd49268c4116d24a1c33e8b6d17ea1a0404881dd021603ec926848f245202840908065059a023406586eb102a1bfc49d88b90c0e4b6c9618cf29173019466e88b91b7124ee5b18d20859b01946db8d1919de385404581830ab24ab2118c0a12556333c926823103a2141c6234231a556333c340809103ba042c07d802f249a310433e878b14ba4aac6678091249a310434081dd005e03ec085878b091e48a403282cd01961bac40a86ff04624aac667924d059a1a0404881dd01f6193432183bd1882123c914893b128e4974497c2f116e50b363258643091e15dc0468e191a3238541668559125d2dce0329246928f37349078d0725d20234168493b999e02449268c410d02077401780fb02161e2c247922900ca2dcc49d89470116470a3c5c67f0d020374177878a999f123c91480a10cfa350469e8d27199e087c0e8914d1a45333e2fe808d014234b4075806523c221ec12f838b1a4a0b046974cbf9a2a32fc6764cc39b3e34646778cbf8726060c8f44c47814219f4114821f03a2482c67c4c4181d203ac92f92f096e7115427b808d0dde1a0404881dd021603ec926806501961b9c37486eb104a209c40a86d10d6a1bfc3998b73188208c66808cdb04624b0a620c6810122077408580fb249a019413180170076333c1c991d496e71a0404881dd0216493466e8d0316e6362260ed28d255e36aa5b9c18314ad203e0328d211b76369c1148393101e2dca380c6810122077408580fb249a02840908065011a13ec3038d8919ba340c0c1839302c61c0440186ed019603a40718d49243232ca4a3c0a103a21a0404881dd021603ec92680651b7638745b9808b238e1c0440186ed019603a4071894697eb0284921493b9b72251449d478b89ea028409080650f16022c06586eb102a1bfc5b986071b3e34645428cee96e701946908cf3150a369a3c5c4f501ba035c03280750f163624681808d0726032c9188cc296d308a46908d1916c7181c6814a85872632fa4a3cd632432332a4a2cdbb0bfa362249dc67d1b763624681869907262cc245cc559258522de01d818300f11f1e90986d08f17028433f86811a7a36dc93481dc83a308a41168d1d249a34fa050c0bd03a203ac07480a10f16493c96b8dd08f3b0ed4954478b8142074407580e90cfa4bc49278dc11baa36ac0478dd10f8e1a6497589451b9214148a78dc5095a2fd4620807708f2276c2bd8c1c8e5348043c546bb887e2d02213c2f514a907460e884f5238e0c8427f84fb23fa109a254c43f2531109e33f9244864319f452e8e1c85b3496c6ea41d1817a2dcc050808900ca19fc96784a919a24abc06586e9104e1c3439e879d0d760c840e881b11be246046f9893b0c0e4aec2648013002a136c0e782d503be0bc417a8cbb01e602e20e8d2d5255e4b3c044867f0d020f945b288b903a6074400880ff0202077c16982f105ea0bcc54288b705b24b843038e0d0ece3822190c6bb259e02240328b730952334495780cb0dd2209c3ce86e7104a1b74050867f064206c49688df3012a294c281842719750c8635d92cf011201945b984a919a24abc06586eb102a1e3437488270f3a1cf438680a10cfa19fc34083e516ca2da445c81d303a2004c00880ff03be0b4c17882f505e61ca445b92e10c320c8425285530b8d22de6798ccb1b0e016c62347298d0202841f288b90cfa2da404480d30a0e140c19092bd0d3202cc679805b1b0d1aee967808900ca2dcc2548cd1255e032c37688030fa21b9c412874b014236bc39486bb25aa36d445b8071095922de6dd80a10aa64a7c9598e0c8e5336bc9578dad0d7f10e419d46bb8d7612a46688daf259e2dcc95780a125523344044867d070a0e9c96c8d030b8e04046bc46bb895233446d78dbb259e02240328b73255e032c37688030fa21ba4413879d0dce20943a580a10a0e0c8434c85b30d5e0cea254d2cf16e6028404480650cfe4aac06586e70dd21bac4128827102a1b443a5870d0e7a1e74399872909521aec6f881b1230237cc95d8453229e37b235dc0a105924b5495592cf011219fc34083e516ca074c00882d305ea2a1435f86bb1b4d) (ReplayFast.packedGroup 6 0x1c0219ac5050df50b6603481a903a21bbc1128089014227a42138cb319021bec07380f50a0a0cd406542d381421a143408c9f1b7647dc70e82bf0b1e0c246c382f314a907464a28daa839719f421141a98dde089404480a10cfa06a464b8d9f1b9a38646ad8069087e03b40e581d11c2a0b4c02680ef117213d434942d39b9a356c07680890d0a1a0c33e867f198a085411e81e301ba286450a85c30c3e17243d941d18142325c0368d5b1c32089404486850d0619f434091c70d32032c5e68b4d0dce071c4128a190e4249dc10a92850485072e6e68d5b087e028464b806d065e36dc3a083e5011e013407788b710d906a6050867d03a20b4c0d481cb05b21dac63b44238d2a2c4216cc6ef014219f416c876b18fd0b66076843f044a022433e82d909f6108c02680ef11721a4e03480930cfe1a0406e82eb05e2473a211c225011203b403484fb01961bac40a878d014219f428385c70aa6108c637876724c6324a16cc0a10cfa1dac64f41cb8b4e1bbc11280890d0a1a0c33e8215047a03742e185c70b92154c0e58d471ac6492c654806901ce032c21186eb19f220543b3878d24c635620e5c225011210fc07682d9195e078c42d81ca85b3089404480690396078c66584fb0846032c65286eb242e205422a85fd0f1a12920e5c67f0ef506a616c8733087e072c6d386931b46163c46e81a88e6729746af41cb8e6603b427d8069044a02240e5473381da01a43778225011238748e3858f01961e7425486eb070a205439982bf054a097c6c342d9814219f464f8c7722a2326c21f869917990b4e37780a10cfa32146c68d4d05b2375403481a91ba20b4c3b5c04d01de141c45c42a780d20a9a169c069044a022433e8cb701ca032c37588150f1a08f406e85c70aa6108c683876724c908f604986850cfe1a048ec82ea83531bbc11280890c9a190c33e858f0d321e749548bcd077a06a44ed823f047a16cc065876b0fa107461978a4903a21aec03682d3011e03bc45b42d38d0a29243418681061a0854464894703a21bbc33e85070b86171c2e482d291931bbc33e8d891a9232cc034843f03c624bc3538a188d77028433f8681193e320463b860707ca48920e8c6bb03a22322524cdab16f637524ffc43f239d27a64f48427128927a6342830d0c9a190c1de80a1190236ac6c48db91a06163c1c9879d14920afc62149479a8e4b8c65748c994ba368a45cc5c30b8e01b445c486d8d022d0433e8b4d0142325c0368e150b5e16ac59f88b916851d066db8dcd0d0a1a04972442787ca1bbc11280890d0a19fc340830d084e232417a80e714aa21b452c858f0982368c06582630e81109e050868122a2109c633494587ca19f48a680a10d0a1a046428dd10b1e1e7415f83091ade295417b91dd196d0b4e2a98069044a022434286830cfe1a041868215125e0f941318945128e27a465482f501ce296416984c1239127a64f483e5128e1a1434182150cfe1a0421f80ed25622d244fe82f5188613046538051084632940ce914893d302843408c7725c6319a4a2c3e501421a046428d4d196e078c4f489fd05ee10ec6b782bf1b7d24be11280890cfe36ac6598d4903c6039c21f877b848e285450687270982292a386c6ed0195074603486ef044a022433f86810d7624bc4a283e5150a27fc2c78d5f087e03b45a484c101961ba4376882710061c3439e877b03a24a5c179838b1b060afc6f24a859ba229762c789ff858a1e724a2c04d012e03dc036864d0c8636ac6a4928f09521e741de81a9010924be34286830d020c3410a892f07ca25144a3858f1abe4b8c66449478d022d0452a843f05ea32a24a2c6811a9a32dc6e881e30b1e27fa497cdab196635246dc81e3087e163c50646bb81421a046408c8518ee45441f286ba91931a141868681196e33242c78a5518860afc3cec64d0c861e7245cc57d01091e2e050867d18fe31bc64f915119360e4c3c546fb8df636e245bc50701bd203e8bd809e8f171a645934701814219fc3408c7f1916325c64f83e50c0e2d948a887671192324a19acdb71b7613ec6c480690cfa1bac376881510061e343e88701066a36e2380c0a1190236dc6dd84fb1a5236bc34c858f0b66172493c91628df736ec6da894525450cd63b385c71b6a154c22a8945094908c66cf838b1bc10746169801104c6074c6cf858f1b45028605e80a10cfe1a040e88d3101220774018823124a637ca118c0a103a2048411883219b2a06c66688daf0c0e06c2166c065243508c605081d105ae08c4115821d24da37d2118c1d11b82028416b8d310d0202440ee810b19ce060c6208a570da2209437d86e7062e023407d80650cfa032c0b284f509f2154c2e38df483a3028433e8231059a01c46688c1d03a219fc8c0809501421a0419a83211a710cd633f80950d020cd419080a100ca19f46968cf5244e350407584ff01961bac40a878d0a064984227845d1a6a12c424f85530ab2171c69f4335814201949268d2d244e350407584ff01961b9c3758825102a1b443c6850324c200c4227845d1a6a00fc258923e859b08c4050867d059a07460e8850b0b8e15a462342cd8dde19fc1189181012a12ec0508681059a496469c8d9d01d649340ee810b197d0b36118867f012a1a04166832183ba00c492942cd8dde12ec05080651a8234b4693833509fe))) (q (ReplayFast.packedGroup 6 0x1cbe02991608e2701c4897470b8142326a380c0a1192d1bfe0508c928df7028464746ef81423222376c0a119091bae0508c808dd3028463f46e7814231ea372c0a118ed1b7e0508c6e8dab028463546c18142319a35dc0a118e51ace0508c8a8d2b0c1c3464693811647aa30fc8bf05a9109e10d844b084d130e59a8078895f022407f81e1039912a62f48034884f03ac0c681e1166a295a211c6d5102a1d3c19d43d58eb60d864048746866303ac52b421180de068c0ba420f84221a2c10742d985b2078c0f08efc85b33ce40f28f9685af48ec39e42d38baa459a15fc5dd04ad08062e9825683e701cc25741dd8faa1df20d8c1b120260e3486c41b187260e2c81541a98f021e92090c8250e15032e05086850c9a190c34081a90386493415f83b70242032c64b8df31b9a378468c926b08722ba40d88cd11b6e0b3c10082d8836306a492682bf0d02032c68c926b1b9a37cc6f084390452028464b80910362356c8fd81dd03e603ec67783d5058635fa0d8c0cb1b9a0afc6cf864d0c8606a492683b70cfa34649358df31bc210e4588868115d2229411480670632070c09080ed036236dc92e82f12466187c70c41b1a3aa0b3c8be40cb8352070c09082d3036206a4065921905a632ec8fd81f319ce01040e182d700ce370415f8dd90142322c0ef808d1b2a0e3c1908daf24ba0b0c5154321862e039c8ea82f525350b6633e8681148e291420c8a4e85a706a406584230d0202440ee81af803a4582065c1a903861934321924d057e0edc09080cb1aa637646e08321088a070c16b821d00ce02340908681071e0c5c5828ae9098248cc17882cf24ba36ba065c1a9057e0cc404681c30c9a190c92683b702424aa426081af19a20ad460e8361237a08a460e81c30c9a190c92683b7024203ec08582d3019635446a28cd508720e341ea40cb8452019c076843f0196473c1c682d924f50b4e1148d4d1b7e35bc670838d05a50d86046924d19f2341c213843f06c106be0d48331058606ba065c68101da10fc8e780cb15d21bac167881519ba1bfc19a42bf8352493405084a9192e37cc6e68d1905720afc37780671b3e35fc1c9825f054a1cdc3ea86e5098648648fd8cc503be18ee04380e705f2010c04d44c3835212a40508c970572367c15f8d7f04be37cc377924d1a32019c1c982a50e5e20943a5864d0c860ef46e681c302421a046ad80ed087e2ba419982cf05e249746db44a9858a0cc20d7d24d0c9a190c1de808d0386048495484c1098649340d786ef084e024434081dd01f6042c2548d471a8a33541c9825f008e0a9400b86c10e6d12a6340809103ba042c8fd81df04521bbc92681af095203b421f80cb239e1b9c178882524ba1c84121818119b20bcc66e44a9835e36346708d6f241e097c8f78334884f493467c8d0719fa087c076843f239e0bc4179925d1a050cc60508c8b190a108c18c8330884702348fd81f303be486492680a10cfa32146378cad18ce31ac18c806704520104211809b0dbe209c37480cb09f2453464d442381420bc417a925d19010d86668867f127623da198d24d014232141988c6f18ee08a421f922118d603f40c080a1249a31bc033808d0cfa47ec0ef82430e4a1c9c40a88030dfe1bb40b280cb0aa613d427c85c719350cd607e818102c50b4e21d83d4835f019c0348d00835302840d481af057a31ca0d7c1a901420b4c0d482bd035d0b661798d72835f06bc0d48cd1014219f464f914d066906be0d481af01420b4e15e8c8a835f06a4668867d0cfe1a040d78dcd1ab636dc21f83e5169a2d2470c8619168d080615a830883a305b408d41af83520af466880a10d7632120d4c67d035e45340d48d271a6234b432686430cfa34fc6a0869904020ed4697843903a1080605082c518e506be0d48d3d1a621bbc6968d23035e34c469381210c9a190c10084f7098234e425487670779080604680ed043e01a435941af835234b469180ed1a62087c69380691a7a02343778d3f24821aca0d4c67d035237cc100914d0142322c6ca86850c7619343218df50b1e072c1da8dd9058606bc6ba837b19ce0d845518abd071e0f1c68681a3131108f6029914884630bcc92342018352354c10d80891b8203b46ca8069062e49fc06586e7104a1d2c0508c8b058a3764222833a839702841628c8a835319f40d4914d039507461c58b108397028432686430cfa072c64b8dcd1c32385434c82c5076a378411884391621072e0d480a10c9a190c21181d105a6080464d8da3058a0ed46f284390716072a100c4fb0dde089432686430b1e1a643ce92a9077a06941628089014208f4078825304b6077c10085c918d616cc07f87d7039e1e0438a423d8cfa250c11e8cad01a2032c12d86ed0b92200c3e885b285a706a40e88423066a0b4c16c8db885a706a4211858f25c21e741698d88866b0284640915125c2326a0e8cdd103a2163c19a879c88471bbc1128089014219343218c9f1b4e387403680f500d2471c2c7879d255206e415f8385077a361c8b5825f04b6077c15285c90e6e1f5438987d3039e16c407d855302ed0cd604980a10cfe1a0464280f503720afc19a801f009a28ac176433581423214042c06d01090b668ee842685a706a40e882d30c9a190c16c83bd058a1e2a16cc1a909f60b64078808f065e01bc06f833523ba) (q (ReplayFast.packedGroup 6 0xdf26d3c5990d19055608581da829f055400e814e9b471c6c0f747a788c645da246c7a709c1120e24180210919367e07980b69b3b0164275845d090936663af83629b2b0d348bc4d8d85961f7c2f78d898c6214ea6c3c1711b0719d42bb4d7f8cea0eda6bec34b06fd35e613a81d89aeb19d40b883b688070b8420147a78fa21e9a6b9c7090a7905160a285509adf1024346424f849e037a6b5c1470701359e09681ee9ac71d2417e4d5f8d961c5a6adc2e10c25356636583ee9aa70b841fe4d5186820fba6a6c26b05d133ce046808b12b933be11d81ec836333cc0d88cef21c535262838d478a36037a4aec5e30c1923ce47986ad12b9351629185969a7f0cac1fd84369a6b01a43c892510d2234c6937800d054d34be04684fb0fb534b604780f101bd180697686009a4b016405a4d219a4a088c6904d259a4a3f7c11590709a4b08a4112822d1fc9348e07c8c809a43089c11290368943128468ec7c700f9346607c88b69a2b019c2ac87fd22ea05aa686d21f0db9341e0f3809a88430c6421f84209a070c6421f83e703ba1082680c59d043133f63e3807a99f333e474480e31e7133e607480e51c6933d602680b499e706c481a4cef87260e3c88b4ced8222076a673c5bf19c319c434f4c438136310c1224cdd822e0d340ed4cdb887e087c2614cd984520e4c0b14cd58ad205f2254c5eb0951333e2f68654999716843464cc98ce61a72232c46708ca1952661c08b063e455a65fc40f06f532ee2788209016932de0de825a995f14148bb4cad82a2168410a4ca98b761a72653c5fd0c4532962918590951b097c94a8a8d0549327e1a5837a993719c42dc86a0992f2be404e41a5834a094a649d21f2389323e38186910ef9066e0cd926698cf34446334c8b80de037a644c0e3007201e2642c0dd0a3932062ea825898ff0f9411281cc98f710441874c7788a2127a3ffc7ff12b131ce2b68c6f82ee31ae01881f298cf0e143be4c47848a0274621ca810e45310622f8488983b14342b984ac97eb026c0978b7b8df21b82549ca9304892dce28681f296db0d041f44b698d5e090a5b2c7212512090a5b1c5050a392cd6079820d09e202d2593c033090d2bc62ac816a950b1f6c8e24a5d8eea18da52cc4710261295e1c2842e94ab15a40bd4a4f88b607ca525c59f0d192926136829a948b19641f04a2b8d8a1d524f4c10902e9276e017811306fa0a6a3bdc38f0efa47b43bd49478f861bca4a2c10104361b8436e92350242058c0e6838512870f8c217493b884601e2497ca8f00f123de22d84888c3f022c17982610c3d22fe45f86d891bb479c03c48c9a3ca026a45fd22b066d22e610382090d1921ee2cd825888bf118422f865490db089c3ed485b80f2479c3bd482b886220a633885b90d391a4e18a82f304c21a4a413c0f90a39209629184750a7520762b684ac902b061c3bd43bb9a220a921d9c3b30c920eea409d2490941002604680088c3f0c5430f4321810e0c82407c087101d204603491e0901701a443d480981ca4a0a361c06b0d85201e10e921c900b0c6493a4803811a4b423fec4f924451fde3409184866b087419a47f1843a4b023f6c21d25251fa60438dfc8fc702848a8457580de15d203ec06500f901e6032807880f7019403d41cd81120732152c0690549027e043809e8147021c05142d581160b520e7c089039d074e04481d2894301ac250409b810e026a263c08d098d127e035849e894b01ac25244a380d6128a155c06905550aa603482a882d7019c0b5416580ce05920b3c06702cd05a6033816882c7019c0b144c5811a1312264c08d09910276043809c8997023426547b5903a1ed23e0c81d0f811d9640e87648fc320743f041079052041a3d4c8290f511c6641487188d73205435c472d902a1cb237cc8150df11f6e41292b48d632094358479b904a1ff23c2c8250f351e0e3c287828eeb1e143ba475f8f0a1d7a3a4c7850e911c7e3c2871e8fb31f6c3ec47cd8fb61f323e1c7db0f851ee63ed87b88f5f1f6c3d747998fb61e6238ec7db0e391f5e40487f68fab20243f647ad90121eb23cbc8090f2d1f4e40487e28d8b20ac36247d190561fc23d9c82b0fd11e063c088068f4b1e043eb479d8faa20123c6c8030fa11da640187688e4f200c39346b5904e1ad23c3c8270f0d1cae413872a8c6f204c31b46f3902218da362c80b0c6d041e3798106802f1b1400b46bd8d7a005a35cc6b9002d1ad635a80168d631ac400b44c381d20194261478b87ca089418f84208efb01a494e477b8202019c90344af843612ba3b5c40723551d9e049918a8e8f024c8c647418126460a269c09509a502ee04780ba816f023c05b437f8cb20dfa1c0c6590701135e04a84d68c2719fc30942b180e20ac2177c09305dd0b9e04982e685d3024c17442eb81260baa39ec093227d0bb604982ec8d4719f4351469f8cfa1a7a1ffc68107fd1a7633e869c8d4319f435046178cfe185a0bac06f02e905ee037817a82fb01bc0be40b5811e02d2059c08f016502e604780b882f301bc0bc417780de05da2a8c6570aa1185633f86148c2319fc308437d8cb20df21c1c65907050dee32c837a880b1a0420244018d0210021fec68107f91cde048913483af02440eb41db8122076a255c073095512b603984ac833f067c8e847338cb245c2253c463094d) (ReplayFast.packedGroup 6 0x1bc03184b1007e435c814909d22060c94074821d00f21b4436986d91a5e2a04915911f067613a411d809d1ead49b6936800f09494b3610580b2a597154c95780db019e01cc0379029213a147407492cb20d604043f891730dae01e401c803f1eae13bc88c52cb81b6033c28e80731bba4aca964c0391bea02725bdc1e716f54b0e0138019090d4156961905503ca3cda961c1e703c23c922adc6350c5e156a960c07300de3fd40c18f94a57b00ec07e88dd0fe14aee12f926aa57306f494452b788aa131295ac22320e14ace01181d7248246b221ac0d908694ac61ba813d07c14abe06d806d0cfa170c38552ad8d561abc48052ab872648b2954d2a71c7e387c0f18e3ca54f4a9c71281e51ce14a9e0f381e11c454a8e14285f696f702745bd8130a54301b40378e63044608747398e8103ee456a2aec3251d9d14fe33785210aba14fa250c015000a1282949c5e10bdd4836037806d252505660ae815924194a7e013801909110a8e94a86d105461f6a94eca2b06c54a666cc8db2a5273d9494992991c924a6e0c48e3aa53301bc036818f252f0604731529380de3d940368e591c7e061474051ed804600640a6840f02a13d967b28193030e06347b54f65a3da3e3c0c58f64a3db060c0c88fee82d70aac8f6816aa51f1534346528d8306061c7cc528780de01b473692871d154a26067825aa50f06047294db5882236d28a0c40f22814a16095927725073dec0ec527f80e601bc03690291d92061c84e484790a6211c24c884ca4f701c4037834b077149e685690870bfa429a4a3c66b128e46c293bc12b1b5d49d606d802709ce134a210c21f084149b618b8d34a4d70c5c40846c38d860a9a934c64f0ca609ea933c2ef05d249961a9926388120ffa92fc56d24bb06ac0bb525b84be496619282a6a4a70134077808492db25dc4b883cf12d9493e22e84d2a49719cc34f52458636039c93747a3898e188c3ce87a2a48702cc05b92418816450291fc58f03a548ee1168327259548ce111810102d548c607881f5016548a6298922788d619523ffc5fd0c0e1ffa912c1fb02a92b463eb87ca944b1f443aa49f582ee0ef2411c75f104619ea4bac9f515a225d40958a2495a3049409689d293eb26344fa812715a146761a381c7233947de04c91f6a44714ac33a865486cf11e42a187b70f761f4c3af85f50c660d9a910c479232b178c2f7462d8c5a18bc8ca521d87b636fa90cc4770bdd485e23c8d8ca41f17842f7920b89be481e3d787e4a3fb0d4409c8380a3f71044058830ca3ef07c438d8540a3eb016405d51efa23a3b3c2589122a3d73a7486a84b121ad479e86590d90c0e43728f2c5e30be236666cc87e6a16b0e3485a455d8f621ef42ae51e1824e36ba8ecc4150d3d47563f0876ea3a3047429e51cf8ede0faa8e4c095011e00b400d8f02a38f04742a051c588f6470e37991ab8f7214ea7c0c2850ded3dfe7c78f7f03c63bd2781c48909e522a64548f8107ca3c0a8cbc5f1231b1f4c3ad518b867e04941b25185867e0d92465c4fb119528ee6978a3a9e07023c0488f031f01460e3ab86f69e5b178c2f848a9812622a479681e303ca3e2a796c8a9011e024c77881e11e59164625f8590873319bc1cc517b8eba1ee46d75167a32e14f28b1c5e3059e455e25f860ca097148c09591949ef71d7c3dd4cad811e00a400d8091195a083a7b1c08f01260c3278dc52522713c0e78d83931ec63f640f38f029e43169c35049518b4e164a453c8a7005205f406a842f120a1aa4357896b1936254278dc08f012241247bc81e71e35242e16783ef0c1622f63eb8770915f1f4c2f748a9811e024c0488f1d2096079c7bd48a7917a00a40be8f21082a229c64d86ab1151229e48588af0832229a485c417083e242a828c09501261852790d16722f603542179167117a3c848c14f81811e0244799cf3322c53c86014817502fa071c2be808f01223c84066825920a2079c0d08f809e67455c7c881e51e65460e35688e2a2fb1db43b15163a2c64142497c92f0e4945ee356885ea2e31aac47451678052459c0ba48a991d2105c454516b920a1abc4a85167811e02440d081a7041d22f6014817502fa231c2be86ab1179458e7c081e71e41455e0f081e31ded454633886a0a27f1b2c1f4427784ee09e432a51358caa09e48bc512f9b3e104405a45c58ba6171288bc06904be1ac2871c4fb08aa17f425250718202376281ad0a303c641ba809c08d09f21f6a7efc0e701da3892793c25f0515387609f83829c330fec0ed4e158c0a0ba2708c26b05cd126e080822300ce457c93782d10d6a344424d82aa9c1b01440424e098d5a2f9248cc5e30be9243e6f480df012245e2486c90f121a11e448c490f88f611d44874cfd8e121fd21ceccfd093d0e5e1cb862f0739381618b831b1f5538062c784c49bfb12fc7934df7844604040e64df5925e1b826f9caf9013537c686790eb01d613ec6ec4de981260cac06f4de581d601e26f0c6b50da5376603392ac9bab0bd41318a969ba3017c01a4dcd88a6114488842d7862a0ccc16b8a9685ab0c5413082f305a9372617c91e5013d3716088817c9b83159c28684ac8f4f14243d34dbf8696103c1be4dbb87f636e6195842e9b6f0fec3a34db58b4602c410c4db38bc217c26d7c5210a7936b63d987dc98bf178462f4dab8276))))) (q (q (q (ReplayFast.packedGroup 6 0x2042760c28506d63ad68c685f69d5f0c744ac4df585f237d43f44e758b36121267cce77129710240ed494980261292492c0cf003244bc346480f862e097c17c880e9247033c00c92cc901f203c04f84970dc23444153490d81b201b401282f105ce243471382f31c55243617a82f91d1d21de17b8eaa8d8f009c00c86570911099643b86c700da09942e885d71d9a01b44868ec0922f0e14043880a921b06dc03680711d4e1c2c64c80d900c6008c00c80251f323b74346837502960f840ef84110416102c1c28e3705ce01141908eb48aaf008c00c86590aad225606c806d00460064012837523da052c2a7841108160b9c757483d907a19647c3483d84c60c74045806f00da008c00c81510296195c2a7868d1cce07ec9588e75070a126a2abc65702a10dde486891708ee2492132c8770d8e099425883770cae15e42bf8599014201cc03785d10bba448482190b1030e215442686610cf6206440b87570f7a156c346837506ca20f21bbc4b1014201cc2e885d72242382c4a4426590ee1b1c95685d104c9099e42a86ad10850996013801904ca22ec2ee90aa84cb2254039806f004600640748265224e4484821854f036e08740a8814d06ee077c49190c884cb03a444a807100de175c4a585790afe153c426882d10aa40fc8748499092a19842ab867b102e099413383172219252e050929f1bfe446c4a4c1b7125b47b4346492395264a5244ac0270032225445dc54f0911225603785d10bba40fc0c390aa90ef1b1c956806f255e253467c894b0932197c496867b10321f7c16588bb096221dc44a858b10a24a2496748958af6248a43bc1b70b16195c2a6802300321a341ba8949112a052c2f088770be522ee956894d1296197c33d88190eae4abc363802300323e6c0db858b0cae15343468375112a052c0ec840b11753e6e956894b19f201c40368e9d1d9f17f476749238a86248a7c3c3750d1933e63638cf900e601b42c0915d0b1605fc0db92cb1d9133e67cd86c70a9a195c956894d00e601c40378cf9036e06cc2bd814121ae40a484e892d112a1984881867b1f0e1fb267cc94910a233e4944927e99f34abc011801905821a341ba8cf9112a052c43bc285082221da7cec6ad12993e6e363854d0cae4abc039806d1d9206dc2c48553191f323c3464f998a9e4a7a7c3c8191eeb1d5c8c246c780e61b1c7e985d11ee9394e0398f851f2a083c7298efa9eeb4ab436380db019e14744a4894b129a197c33d881f102e1e5c3de84b308de11e4491859f0aa2147c29591b112591b1e36384b1255a3dd43d1806d0daa01c43a68fc31f4617f44a54f758d8e12c42e887a300da1b540378f751f9a17747cc928d25863e6c9598f869f3703a426d84ef1dfe078c9644e5383c620e2363c06d1ca63e6c3638f9d1c913e862bd84889f3b05fc2a9806d1f163e72363c5d10d8d116603680711c860c5c7234267843a2042132c26704ca1b1222bc5fd064a49bc92884a50026116422b82d1072a0e447cfc67b0d8a205a7cec1bd1c7d3e6e0368e530ba23e5e956892d0932252a7c5c06f00da38ec10e80711c8601cc72780631c8e395470280ed09fe17f47c584a5001e004c6ec4f8b8f1e49448b9926f00160592363c0db019e147403680711c8601bc71d80731c9e018c2c585890b3e154c29592890aa238fc27284ef043a394470f808d09ee03947238e551c0a1b1c8714c8f80e201cc0368ea300de39a406c8023003200941ba814b07c2102c20881fb070a0b9c73b8eb1191e48ca7c4c023003205440a68f7d8cb245027bcc79910413dce044880890b701cc037806310b63c4c81183212039216e07481870fda216c8334cf9836e162c2a68657255e01cc038806f0046006480390b70d1a4a2485e837521021fb40a58385256121f63ab836a903713a477d47a3804e006432b848919d11d3606d80cf0a3a136c038887d1f4a3f3c7da84ff01d6206c3d18fcb09ce13a43468ef90816021c8ad874d05f20b047ce47a380e23e942fe832509fe01bc7b780db019e147426d80d900c6008c012808d08aa1e8c30286071f5e0ba41788409248e1a3411185a303ae3e0a40dc0711f4a3f3c2fe832509fe136c06c802510363f2c22a87a30c0a181c1778fae903701c47d28fb501d63f3c19284db01b2009427384e90d1a3be40438f7905ce3ebc17a895910361fa243ec4db09ca13bc276868d1ee621f47be8efd1fae021c27f8cf89efb3dcc04684f719f33de495c8cf89ef3033c031802305e210440ed82590e9a3e347798fbb1efa00e419288088e9b01bc03180eb062e491c19b874d15021fa47b3ceeb043a3b9a43ec0cf00e201bc03180231f423d9c7d48eef01d6381427b803910fa0bc4208880f03b609641118f77843a412243ec0711f563ea406c802505ce18547cf82f50c0e21f27b9c0cf00e201bc031840b0812096467c8f891f423d9c7d48eef01d20874702808d09ee00e4407880905ea3de41fb8f9e99f301bc0318cf91eee3eec7cd8fd71e0203ac18b8187043a023427b8f698072486a67cc06f00da018c27f8f6919f23e5c7b98fb91dfa061c10e808700724b4a7b4c5fd064a13fc06c806f00c6009404684550f46181430382e91ed23bc47d68f8b0072038c0c3821d25a701e45479244a5a306cc94452cf8a9e409c88fc18721350cee26d807300e2) (ReplayFast.packedGroup 6 0x6dc03680730dfe1a343f6cfa91245116613286d500ee175c325833b08b2155c34647a38aa6161a325c5a701b601cc037806d004e008c32586430dbe49848de85770ab21f8c495455780da008c00c86590cae31a40db81508937175c346445981b201bc0368063004a11647338e3b036e0dd441a91ed05823ea40ef840b04164ac472d82e71c420e140258e610642397a22cc2c10ab213f411080cf0032126c89784e90aae11641ba820b10691166110806d00c611647238e5101da023492345578d121a1406c80cf00da006401282f11246490c7208e4705ce0bcc722449b8936036403680251c8e3aec7488e2d036e0dd441a8fa90816155c173887689371a2c342806d01da0c5c22b81591c9a38c474a81b7112a010c41e415980da018c01184510aae1044204840d106a076c7208e1f1c7a097c025808709360564838455790ea15e4439847910f1115e036890d080e102c41a8e4105f2387a19dc07704ca01cc038806f00da008c00c8ea31d3a39747218559036e175c19d837523da3ea4160814b0af2248c2058875121a3a6a19dc06d00e231f4374868c80ef09942d3807300e201bc05080770676435c7d390111b3606dc3d1892d0bba42240c3868d036e01c40398fa90582248c41d90b71e820be4868433b88ae00fc03b80a104ca01cc037833b0b92175c2ee881b01d208842ab8fc12052377434687ed106a0de4399840d244a248c72a906b03c63d5a41ac0230032054c2bf814a8fdb01bc039902901d2077c72a455781d2175c2e480a101b201cc037855719d63dc449c868d030e20d47db87ed1caa280c7e3838503be10bc2038073019e00640598efb00de3dc40c3893901d2104c72a8a0303c63f1c1f98f84906b01cc0378f71030e24e407480d908123edc3f68a03070a10bc7e34557814203640118019004a06dc2ab868d06ea47b47d4814b1246077c20581fb25620b9c1c2885a9037028406c807300c6008c00c80251f2a42746ab81b70d1a0dd48f68fa90296248c0ef840b25623cdc84a82e7070a0c84846433b80ee028413285a7067620d440d4f6f836e4a2241ac07325723dac7ca481b80ee01cc7e092d121390cee06d80cf0a3a115c01f807704ca01cc031822f01d2088440d927f00f2448c19d86d10a020c9441a87da9037088407480db019e1474039806f00c63dbc7b8818712723f5428080790da2404c3ed8fd1010e206a7b7c0a10b4e3dae0db87a29cab061c549ca9300f124b601180190a9a05342ce858a924b1b4403c491785f2027a22bc0730daa01dc88c8fc9036e028413285a70f461b5403b807300de40ec2ee90a7030e44647e481b7014212cc3cb8855103e19ec28a86ad0cc224b44d6407788ae145403b474d862e202222bc45702fe12c405086d504ca169c48b874d0f471e8c2c4491782fe01bc8139289223d115e258826509fa1b54039807100da018c22b822b0ab2245c86a91ef220217f4075926d1f71245e13286d50962115c0388917036e3e943a6857d1f763ed248bc2650daa12c403b84570ab2169c28a874d109a02843d1c55700e601bc2c585470a9a15dc346867506ea0f823a6c0a10f461d322d8c5b10f4a1c1222bc06f204e3dbc0db806f00e2403c82085fd10a501de72a8fb1108e099436a84b11ed63ec472a8f990b0e15342c4855709fa0284038806f00ee115c80785dd0d1a24948208ff306ea3c4419285fd0442245c1f04833870a202a22bc0771caa3ec42c484b104ca13f436a822b0ab2061c419893100e2018c2ee908708ae42b27ccc4b10daa036c067806f204e3e6428e81870bba426a7d8c2650daa12c47b5817f036e3e627b5c06f1ede15647b54f999caa12c436a826500e201bc81390d51f76440272ac4b10daa099406d80cf0aa63dac72a857d0a393dae27e80a100e201bc0318fbf0f463dbc7d2874d045617742eb89251f263ed477c8187010e3ee272ac0a1125b155c06d80cf0a3a175c2bc892c8dab009c00c8487004e006445d86d4907301bc03682210456396236ac51500da1b5441c8f6b0d8e11bc132806f1caa15643a68e3a9cab01b436a826510723dac363846f0e9a01b427e806f1c763e6427284ef0456394470f806d00e2390c0318e551c8e438c92892449f33021c0468e1f09d63942729c35d070a0f82633c25f054924e603880731f4e0c5c7db4849859e44c241ccf6b04ca24e47cc85d700e601b437f86c70d1a17742e480cf00de009c01180191c9e3dc47ca822b030e145489784851df615fc729884918ce20e40ed8099081220ea633c06d00e6393c0378f71030e03a40388fa701b200940ef840b0822103c12282e707c21c946338fb0927b008c8d6840b03ad24e6039806d0dfe1b1c13280db019e14742728f991fa224f47e78938927b099403980db019e14747cc84e51fa21b1c7e986ab12793f4e039806d0dfe3f3e2c792b31f093dae01380191ed612227e6c027003214542424f6b80da0994039807100de153c7248fc11ed63e8c27e822b0ab23f347c785dd251205fc2bd8fbb1f653f360388fa300de3dac0368e4900c608bc0c381c1105a3ee47d94fc38ca619242bb4fbb89fa018c115855910663ee607583170fb63764368800300f13ebe039806d0dfe1a327d6c0db01b2009c9308faba3e6032a7d4c02300321034208814a9f3717f492d4f8784c6)) (q (ReplayFast.packedGroup 6 0x60c2ee851d09b6440c07583310da62a0412c847103be1a3404e82071ead23960ef915a912b1b1c067801919761a34277912e8e5b0be412f831710f61b843968d111e4e394c152487b85f2026a19dc5890b420cea43cc583060d21de2ee928888e3033c2d1887a860f01cc183909500ee01cc03783071fea03f40389089213a047413292c100460cc418b86d1237e487c66c90a508e2077c43b8f3720aa38640ed908d07c6375243bc07704ca0c1c039909d08e2077c08e92c100e2422419886d924560c5c07580cf00324a94059447180e601bc7fa80fd023a4b04038908906621b4436991df150203ac01d81310a6e21dc853847508e2027479b82c12102445c046882f09d242ba43bc073004e006424284db09de027479b48758a6e1602439c0e900f1219e198831723992196410867a90b74ab44324851a55a20ee7ce88e4906b03641f9842e8fff4ab442847ed843a03a472a4427819e008c00c81fd129602ca183c307043a01bc03982212086086c7f185d100de01cc689806d0dfe036c06792b30a390c1e1328077031a03a401d80db019e01cc01187ed0a3a136c18384270ffe20ec7d7859f0b4613b40eb905510c620d406c807300de3d7481d90730b5a03f44a286e1224a48d466c483d8b5a2be4198483b823a01cc03786870d8e344c6fc8cc1043203f40f38b7b106b11e443347ff81b6033c28e818d00e601bc03184e909e23ebc32b8d131c0e02342c085531b8e383c27d8fb8884f036c067851d04ca01cc03686ff00ee01c46cd84271e8212be278868c884f01bc0398071202203f406d80cf0a3a136c0c680e900760e562d68b7b0dc214dc91a87f10aa61602183c0db019e1fb428e84db04ca01dc183818d01d200ec06c807300de018c03c86d10da61b6490f8121150248ac2d68f131e9e0cd440283851eb610bc1f983e3095e3c92183c0db019e1fb428e826500ee0634074803b0032009427784e9072a01e436886d70db21c9c9158243084e0c1c059840f0535109e074803b00e601c403187ff084e43b4877831b1a5d109e34480e900e601b437f80d9019e00640128317066e0bc4059924303fa0b9c21347ff80e6444404687fe884f06340748073087e0c5c19b8427062e036403982f3151a295c87d4427884e416a3ffc07300e201bc8689023221242f407e8dcd222d1fb61328077031a03a401d892f0b92099403b818d01d209140ef802300e601dc13287ed03ae41523f6c1e103be033c0118019016a166c27784e9072a075c039806d0dfe34dc3464395819e077c00c80b303c20634074803b00e601c4037806300460c14183840903b641d482d906320e641847f18453252a03f436a86d284cb01cc03686ff00ee033c00c8c911d92160c74382650bae0e540728e330d1a1af628a912e872b175c2e4806d00e601bc734818119221bfc1ca868c84cb01b4039806f1cd201dc76482650b063a1c10e80fd03020594381922b22e61bf403680731d0e036c067851d0d7a1fb402080491c6613bc76c47ed89b62a0403680730b5a38cc067801901660bc4038807300da3a8c75e831701da0cda2d6c1e70b591af626d91df150201b4039806f1cd23a1c0c080fd00e23a8c08e8063003200940ef8db50c9638cc27784e91db23b7c0248453025e023435e835d04be0a6c74b46d58116098c35a464b808216b6072809c8b07177495c45578df21c3a2aac02303ee0fcc0ed4459804e00642cc8e74872b01b4039806f1cd2087407e80711d4603640318395048a1c94391923524020cd466c83851da610bc1f183f3095e39da1cac07300da079c71980cf00e601b4011801903be078467c80b28723079c6234321808203945bd426580ee01b4039806f1cd209942ee8e870b9201c475185151d7a3b8c1908391072a174425b8ee10f2a1e5c2aa880d103e17e433d895a864301b4039806f1cd2033c0318019030208740768335246a1c9412281df03ce02d47194265a55a12dc4a687970cc2207c33d41598cf63de425a407781b60364067807300e201bc03680630046006401282650daa01dc0ac851d09b60c842ab84590dfe3b647348ea31c9e08ac0db8f6f1d0e192c2a985830a9a1a341ba87ed1f52052c71981df081607ec04380e5008a02741738e770dba3ac40808121063a073c2d688088c9701b403986ff036e3e242a68c8e88b3192c06d80cf0a3a169c037806d25723dac71d8e3f0ab23e2c0bf858b0b12115e2cf833b8a561542190c0db02b2033c28e80770daa0994039807100de01b403180190dde321c7248ec91d3a398c76384fd04561564228855d23de3adc2fe84a50f26206c7178b3509d21a3476589230ffe0c14756415980ee1b54132807300da0cec190845902b21774743415980da05642ee8e8482b301b42ee8e7f00da01bc2ee8e590ab238fc0db88390c9613f42eb8557062e1a3416087ed08ae3f7c0ac481b810e0c5c07386f088b30c8403b806d0bba3a02190c33b00ee1b54132807300da088419086ef190e39247648ec709fa11442eb8459103638bc34689230416103441a481b80da018c04380e50aba1bc222cc06d00e63b240378e630ab213f43c98ecf09490c8619d80770daa0364039806d00c600942ab85d708b23b6472781b7103638cc0228faf06ea47b47d4883503be102c9588ebd05ce0e141908eb09037) (q (ReplayFast.packedGroup 6 0x36c0368027011a1b0493087008d831b0437a808d00da20b427884e9192a1a32416c6f501b6033c036851d105e15fc24d883108ea3232360c6f5011a021c0368c650d8238d493a868c8deb0224043808b01b201b401180250dea388c71583f705ce10440ed46f581120234067806d0032109c89784e91cf10e5637e839522bd15761c28dba8aab0f74217449181fa37643ed85530dea155222cc7250e4248d43ed8395892a059219ac09f037a05fc1328077014212c41ca8335060e424c03880a1060e421c6aa80fd01b6033c03180eb06620c5c368921f08e242ac2e8851d09e213a434690ad2152109c697822320a50cd61ca8265096201dc01d809f037a05fc0388335210e3cac160855d01c641dc26d8df521050cd61ca809f037a099403b8459066a038c0758f2e866b157427284db037a05fc24883348abb036c0678027003214742bf8484866b00ec07e80631e5e0cd4160907a892300ec07e8331062e1b4436c922b066e124479c82c1011a115488b8f28892303f419886d1243e33643698a810076018c0118335013a0bd40ef81e5058241f483c8e19208d11661ca8265096201dc01d809f037a05fc07e80631e6a038c19a82c120fd0e5613284b100ee00ec0bf80db019e018c074821d072a175c28e84db09da13c44168459109a3d321cac0e904ca12c403b80a102fe018c1ca84590aba124406d80cf0a3a13a4183821d00ee09940318dc322161a3404684f7221e109c19290650fb607845b2484d83ce4b22248c0e90076237406d80cf0a3a136c031845901fa11c43f885530922125414f85bf1ea1157610e80e9007605fc07e8027003217242e8857f10ea157424284db072221342388f508abb087407e855d246a1c9412281e71e9921d607480a1060e23742aec47122190c1e3638306872b03a413284b100ee00ec050817f01fa01c41ca85d10afe157442684711b420c1c874484d81d223722aec5d10b92087403b80fd04ca01c47e68f3f21d2079c6498470872b0874074803b0aba20b406d80cf0a3a139426d821d01d200ec07e807110f221341ca8f3a909b01c443b80e9007621d4426487989fe13dc8784877810e02347a1487580e2009c00c831b1e8a2dec29b8488909b03a401d8063243520b606d80cf0a3a136c03880631e7e021c2d690eb219e1b7427f879b86361f6a2aec0db019e147410e80e90076028407e807100c613bc2748d9721ce1a3404684f721d6433c213831b20be37c48af81e10aa6477c2aac8750261124e2a985be88b3087407480fd06620c5c3688a8f243e480c3f88499092a34c219ac08704be0cd494a84911bc10cd612f808701c64a54368921f2406445c0b28493018a0a9a169c4e91c61027e04f8077023a48340bf8876840f15e42bf884c836315fc129409f80da01bc0d88077023a0b4c04f87030e0a45cc3ce8793040e0704740882d00da01bc731821d04ca01c474e807300c615748f78eb709fe03b4386420784ca01b4763845100de398c0388e9d01b601cc2ae91ef09fe17f431384a50d1e154c2ac85c51d99027e06d80cf066a177428e826500da01cc16981b1066a17748f784ff019e3adc0388e9d0aba01dc7638049190e1bbc03184db040e38bc043809f01ce139c34692a104b21f6c0ef86dd0139081e2788206866b01b40d8807700de398c07e811d03823a0410e81650aa60cd42c442078bba1a34103915a813f099403681b11d9613dc04684db00ee0b4c763804908a201bc73180fd00e23a7464386ef00c6027c2ae92b31d6e39cc073822322bd0b4e03b806d00de06c473180fd00e23a7464386ef04ca018c1838e2f0082116426d84e509da3b2c27b8455053e3a0404f86fd19b20b4c76282231ce61554346409f80e201b474e80d900c6009495f8a810daa131c756860505d20bc404f80e71d6d0b4e0d8806d00c601dc0388e9d00de398c3778c87060e38bc22c84db04ca139476584f708aa0a7c74080fd02ca154c2ac82d31d990a7e020808701fa08742d680e50dc21b7491a86b90fb60a7c0b1445981b6033c01380190a3a12142bc85dd066b01b403781b11cc6099403b811d038221342ac85d11d990c1e06d80cf003213bc28e912f08b21a320d8c1b101d203ac0718265096201b437791011e96225484841b180ee00ec03c8307066a1b4c54086d10f3601dc01d826500da1bbc06d80d9019e01c40378025112a06c48058f0f0bba147426d84e5205e027c815901f09fe17f418d86230c0e0bc430282e9203106c636386d323be1b4490f80770076099403686ef01b6033c038806f01fa177428e84e509da1a3443c816502ce030c063822311ca41b42aa81b091cb1b4490986d300da1bbc038806308aa129435a82a12566417243cc07701fa00ec2a985810a6e2394098433580da01dc08e806f03821b1c3ff86d70e4e01b4377807700de17242eb85d10d1a0cd47f7902d044209140f381e11e1e109c7ee433580da01dc08e806f038220b4368921f04ca03f419a90a108e308ac2ac8164866b01dc07e86d1243e1b4c01d826500e2018c3f88335043a12442ac84950d6a436c14f87da860f0994258807121aa1b6491586d10f36480c06c807300da00948f7910109fe17f418d833712b2188c1788e1521e9099603b80db019e01cc038806f00da1bfc132803b060e21e46ee90d72052) (ReplayFast.packedGroup 6 0xa2c06280bf08b2063410d821f04423f9481b901505820fcc2179009070a2a3222cc0bf018a01bc03686df01b201c40118ff31fd63fdc18382c1044e08b47828fed1fd23f647f883f3085e076c1c281df151a05fc396428b896200ec2e885dd00de01b436f807100c611647f98feb1fee0c1c27e8f051fda021c071831722be1f6c540872b0da201e41608fe904be0be443d81250515116625885d100e201bc03180e9031a11642488495207e403c78884fd084e40847f08317066202248e6449580de01b436f807100c60c1c2728f091e2e3c5427e808d10ce3c32248c0cf00de006489792c31e2111660c680e9007617240f38a92886b17442ee806f00da032436f826500ee31b472c8e6d1072126c22c86f5086a388222cc4fd00de01b436f80cf00320c1c89784271cce136c2748e5708a239ac07f81e10b1e13148e581ce886b01bc03680c904ca027c2ee85d11cda20e427e8e5900ee010407281e700da01bc0388e5d00c6398418b915f150221ec1608e5a86ef0364037806d004a022c04380891cbe388472b830507ee0b9a133c6570b15090e22b858a840f167c2a840c980ee03240c182668193081c064807701fa099408e80cf00da006413381811f5a090c2ee85d718ea39fc34686bd00da17741bb43958c7e18e42bb43779c4a3f7c1ca42438b12047406d80cf0b1614ac2a8859f0a39081e064807708de081c0c08855048612e43cb881f0cf6197c4294243819201dc10381810ffe081c03b80c9030209942e482430af2211a121c20701d201dc064818110aa087407e85870aa6059491a872506ed081e1038583013d081e04f846f0192099403b824310aa211c42985530cbe19ec40c82cb0ffe081c425884f0777148c29d42439f5a03f408e80db019e01c40368063030639f41838e251cfe01047ef83950a3a136c121439580da01c473e8317010e018c2e485d1250e08ac27e855910360b443d28385072616d4741868f0869099e0648266872301041c843778d5a092219ac27d0bed0a7e18b8dc8848720b412f8317122e203c370815d0775032606482430afe4a7a121c0c9048615ec94f42439f2e09920dec5d10b7d032619a809f037a05fc03b80fd04ca036c067807100da018c36085550486125410e83770a3a136c27480c91d423aec718831701da079c3258a810729032606d80cf0a3a13a426d821d01fa01b4031845100920a7c06480c109fe0e5454085ad1c710a7e06d80cf0a3a13a410e80fd00e201b4031829f1c5238b4632831701da11649168491070a20d4953429f81b6033c28e84db043a01c4036806303ce039414f84911d360c6c75446d58aee16021bbc17f037a1b0424a80fd0b9217442bf86d508a201241bb821d00da136c2748741018213f41c88e368e8301c403680630e823a6c14f8e2c8e83087407e807100da03b41c88e29106238da36ac21d00e201b47508ebb1dba0c5c076855909fa376224ac0fd019e01c4036801918ea39f47428e7f062e012422c84950ba23a2c11584fd0ab237647ef84e9225d12560368c7508b2036c067851d09d23a3427f893d1099116601380db24c2033c24d851d05a7139c346424381fa01b403182d308a21d0406480c7018213fc24a845902ca1c0c0ee86d5105e090c746482f80da3b0a121c07100da090c75446d580da3b5a121c0db019e01b4011843f07261084124824307c617240ef81e703c2076c28e84e91c450b4e07e80db019e01c403680631d423a1475d8ed1062e0874076843f08b2092412185c903ce0b4c28e455584ca0cd4360809f037a05fc03b80fd00e201b403185550daa13dc22a87411d423a1475d8ed1062e087407692aa8e8303f4038806d00c601243a08e7d1d06336437e86b504be20b61608e7a8e83012407e807100da018c3a08eb91d36336437e86b504be0b047484741843a012407e80db00e201b403180ed0e823a7c21f831910c211642a9855904923a9c2e485be8e8303b410e80fd00da018c18b926f245a1ae41c9825f05823a4a36ac07100da018c7448ea51d7e3b5410e80ed062e0e4c91684ff1dc9155613283350d82027c0de817f00ee03f406c807100da018c01285551d123a9476d8ebf043a114402480ed062e0e549008a810d6a1b5412f8eb31d321d046db82e71cf20f8c0f08df68e830bc41818d071c691c061f887408aab027c3808265066a01dc06c84f7105a20bc2aa8689019e00642049242905f1a2c36081bd02fe03f406d80cf00e201b4279851d0ba215fc4178ea11d763b7418b85591d0a218610e80ed1bb120be34584f3105e0f7441a482f823a01b4953820f10c611d4430482d84ca027c38083350d8206f40bf807701b6033c036882d105e147427986870b464acc953885a909b01b4953807100c639f473f8e711fbe0c5c1118490905f1c042eb857f0d1a01b464684f306ed20b627b80fd00e201b4416882f0ba2126c64c8c7518fa320c418c22b0ab203b418b8dd8905f036c067806d0a3a13c4418821d109a20bc0768c8325652136038806d0d1a31f418b8c82906301b463a92b2905f036c067851d09ee37642a985810cae4aca416c82d00e201b42e8849b193231d463e8c8318e208ac2ac80ed062e41c2416c0db019e01c4036851d09e21a3432b8c7518fa320c6388581043a03b418b855320e11c0606c8faa8d83)))) (q (q (ReplayFast.packedGroup 6 0x391c3db853a9d4b145426a4ea388f22e42750c50309a93a6e3568a6317562eb45808285067e0f1494c4e55a31a395274cc2c912b93a5e35486a5142d3a564c08a3c9d271ab45ef4e8b9cf2305a744c12d1c4a246273cc6ad174539de0958e209ceb17bc710ce210fc939ce23d85ee9ce31d6c3e98db29cdf0cfc515892c9cdb0cfc33686c49cd70cfc1b14c8f9652394c54440a98152085464782169cc32f7472fc6a918b5397617b895c9cb70a142f38e57a32e395619f83c106c5394e19f83c1050a0d8a728c6ad15a5393e35689f69c8f1f4c8ca4e4589c2481c8ca4e4380ae02ea6ccc3c51b321552720c33f078a0d8a71ec469244d38ee71d836498971a946254e3b9c421d7271ccb2b07822f7271bc5e70c32182271ac75f06d138ce02b80b49c633864714c6ab0d5a283a6fbcdf713031ab44c04e258fca1f9c3af87b91c4a0da246ec3cf11b9389631a85409c4703cc05a4e218f72150a235c46b0bd934e669c890d8d56243270cca2f0d5e285a70acba10d5e303a6fbca3d0d52285a6facba10d52305a6f9c47b231137c6356889a9bcb1abc35589029adf1a046b74de18cfa19c432a4dd583b20d9419f8af49b9b140c26c41458b3e12040a24dc9922222ac1e0800890cf24044518867119936ae28a8d3c9b43368435486a5179536865e686ad1899366e8d383ee90f7360c354887a9b072ecc3568c289ae722544914d63a4e647fa69ecd3d1a831aac35686a517ad34f669e86a90d5e315269ecbeb0d4e2f5269ccbe70d5e314a69bcd3710c71ab44314d3795ce1aa45634d299a5234c635586ad157d34a656d86af158d349e57286ad15893456017803105de037426c4d07806200840a84cf99ef614ea67ac3cf078a2c22661c11d06c932ee2988034991f092c0a84c478852310e33986a096f709d45b64b658f721f9259ac3b7152704440eb4a8d90321d5c16583650c6a14f2527cd730fe9280e8b4865493b714cc32a49858a4635148d2853a93031a9450c49598a6605cc6c1494d825a04ac4b8494b8c721a324a2c6a90d5a2df249ecd5104ea1bda49cc7b50fea1832497c479231124b61e09184925719c42c0492398421ab45d4491797ee1ab45c3490d8d5a2f4a472c77507dd23761e28b0c919708ec0f548958d5e1aac5d8487b8d4a2ec243cc6a517bd09c6138832905dd21d67c684391f2121ce085815290cf0f1400448638d4a2b2242dc0e51885214e1128cc2909f04244ed464b8cc2192a1c8c0e507211afe18c86be909b021c922484b88ee483a423c0ed242920f61158d14892b198424a40438086245a41cc227247d20d632b9222900b03b4402480389ee200a3fec06b0ff920c62078daa8b5b01042d6482f8222497a416c0f3225d1fa607187e89037022433f808d1a7a460469c808b1a52334469387971a811bd61a686f48e030cac380480f8276487239ec3290e7909560d38254901317f425047ff8b9609123fdc089011635423cbc5fd11e51d9e2868567149d1d3614282fc8e8333cc1428d630ff51cb61a983b48e57105492546f5880e0ff21ced2710002003c1ce46c78ca60ee2361c34d080e0ffa360c0f30171128625086c28d7b016c0a9464b8a42459c24a458387a60f3c4c0455588f6246224ac5210abd124633586610cce318222cc459156a0f444d34459879e0f4c4c24435984a11ec609426580720992213c11923590fce0d5925286ef097c19182a4866303bc67a419d809e04240ce814c860f116c255429f84e21d9a145c3230716202a132c0e31be601e20cdc0f1033507360c98872824310cc664842e81b7142c2e140cf822247c2064c5e9099e1842062c59d2285027e01d8de480ef09a4158406385c20c22029c053010900962fe9258801301bc03680c9013e09940628009004a018c95c8e5880c7036c067851d09620734037858309da3fca012c009018a03241328077004a00ec258828b02420a7c1f984db051601bc03686df00e2018c95984ed09ce403c7888fe1207a021c27b874d20410a7e09084f1039b12c414583f28243036c067851c804b031406d80cf0a3a01dc064806f00da009471081e7045e0024062811d10b6168c10c402581920024062806d00de31b436f80db019e12bc28e4009818a032404f826500ee036c067807100de01b403192b9004a12c40248e5d1cb20ddc28e84db1cc239bc076831709fe17f4090842709d2395c73580ff03c2086c004858f119639b434785c2824301b403780711cba398418b8e5909b60ddc0318e21101224f472b4025813e031495c806f00da032436f826500ee036c06c80cf00e2018c012829f1cba39641bb8e670a3a0c1c26d84e51c4239ac02081e709ee11542d686dd02421e142638605127a395c07f821b1012073418e83e305de397a14fc03b00de01b436f80db019e01c428e858309b60cc418384351fd63c1416080e31fda0a7c7f4443580de01b436f830701b6033c28e84db058210d40c680e9007601c403780790da21b4c9018a810b5a3c247cd8f18886b063401d807100de3c1c7fd883d1ffd0cc6037858301b201c47f9900f01d206348109041062e0cc42fe86d10db2480c915895924b6201480d90050e0240c2062c0c9013e099403b84350962031414585d707e701bc03686df0d190a2e03786c71a1d0316258803b0ba2177406c807100de) (q (ReplayFast.packedGroup 6 0xd6c1ac86490c82194c7ae8c8f20521d6c75c857b0fa6303c76d83e1123212fc861846f1e0a0a6a41dc83b1a713b6e7f08f3e90771aac054883b0af616541a98641067a1d647b5907706c61d6c3e989190d5e2e3c75c8c4788ee385241dc5e30b2a0d4c320833d0d5e2efc5878eb91c2a416c79b47598b2a0d3469445959a7202a441d87590b42195c20585e3207e1ab469e8a6917863ae41428ff5097e3b6c2958671188e40747a685949db71ab45e19079176e149476d503f815220ec3ac85a10cae102c5448285187a34f475c8c0f097e40a42958671188e40747ae859583861652814cc3d0bc630c483c8525205127d67cd840b07fa0a7c4fa4edf8cc640fa41dc0a91a5216843ac8f9b0816051c69e838106fa3dbc340883b1dbd41ee2d386a2a0eb11fc2a847598d561d62810c3d1136d311e2bd8c468eb341e43ac4faf97d60f344f34759815241d4295857b1e6e168432b8faf081634a47b58d391a7a1abc3388eb914e2407470a8285038612fc2cac7590f9216523acc7e10eb20dac1b1811d0c6640842a85075a0ea41e67db8d3ca0eb3ebc79b90751a7141de142906aa0eb34a405486570bc61abc75c8bbf161e385419f905aa0e710a43398f28a0772f2c1e08b249f5f02a4205814707020df42d08f9b1ede1a0469e92ad1dbf0f7c76f4c4788163d6c6238f989dbf0a5c14786591cba44cc2a8845f0ce2162272ec28f052e00d2054c0a91a79248e4c28c16815302a476380a91d9522565a78db28153397444a8edf112a40ec4918e5d0152102c69c86ad1a52178c5e182850a463b6c7ad8c478ad2311a76dcb071e9a198c76d4edf8d5a29a2491c8951245397605486710d3e22546298a8908522f545948e5d1dbe2b6a72ec89518a6178c6108c3d1512102c32c8eb91fea12fc23d8faf038635143e487cb0fc239727d7c34d1f62314c8bc87f705920e04306811d0fea1c247d748958d56225479b86af0a462f9c7698b8ea0e31e1436e506d8c5617c2527c34d0fee45e41c082c9023a293a835c6af14e11cee39d8fd0a0cb0f241df83cb106226aa831c3bf1062418a81fc33f078a3e7a58ec33f078a4a72054d03b015234e44918d290bc63edc7a6903f0d5a2c745348bb7160e0a142908edaa07f30c42909029965240fc64740a9a07622549568d390d561abc69485e3177e14845e58fb7161e0cfc81690290f9212fc5588e1503863ae43208f9b0b46102c8bc83ff1e4e007c05485111bd140ee2058659069a419469c8eb91fea248c81d86ad130a30f2833c3df106140ee81d8bd2a0471f7c1658f2d204614f2832c34d0cb2102c44a86ab0d5e3ae45e58be7130a2e82364c66f0d91418e1e483c713a941867bd8540a0bf3f743aa505b897e40a22aac28508f61554823d0470fc941268c68918a08f1ee41dd504396ca2462814c66f0a4a40a2367c6cf0fb9410609583669e530d4c794872c9f37102c0178f9aa07f19bc81ec33f145540ee5e18985173140de10b81b3042940be0958364a05b0cfc33787b4a0571e643f25029a33644b2813c5e11019408e08e827d0701293e527901ea04311bc2fa501f8bc6182a80ec681226a3c9a661ccc31019406e14291e4a0331d5c38350158a1616fa807c4bf09bd40261428e6a802f1e9400b4e998fca1e6425c4985897e11ec1dd89850f6e070c3eb8e9922f1401e3408f2722f200bc019853504ed401623d83bb1fef2d942fb4ff59c2a3fce3568b989fdf0cfc7f6c66b1fd314848e14fe58b7e1a8a7f1c5311bc13f8628584d49fbf14c432a4fdda346164a7ecc70907753f5e0788059042d3f5623a91889fa73cdc35586ad17853f4679085928b2b16547e7c5a70d393f3640c867a9f93148c23a84bf0a76137c3d687b69f8f148c2c940f18426085c07880b69f77148c89c4fb78852492a7dac3cf16012a9655f83c915493ec661e852318413ebe2a08c2088b3116456589c7079a2e3a4bfcf6b12fe260c1e48990953f2b4c55c83c9153d3d367a68f5c9f5700244474fa99f220ff27b7c09100563c9a7b5cf6b1f123dba7d3c65d0cc6197c5984f2b9e5615427d2c3ff0802024c7c84f9d8122024c2004cad819a096c6564f9b83aa3c9a7ccc40b1e8a075420581771eb53e5e06985be9f230d641ad80349f1b024404782169f17198c3308b029e7f460479f4f89879e0f041e6899a9edf2c3c1e189b89ed70f141e883cf132d37366e684f29ebb2ca41e08bd4963b19843318b1c9eb70d4c21486731e520ef27a8c0dd0b7d3d3e09891e30489330e28f8635198615427a6c3c5079e2c1a7a5c1c30b2d3d161a9842907fd3d0e22e84d69e8301540594f3f82ea15da79dc40b0d19323e6478bd49e7318cc1b44f37987a1abc5e54f2b827a1622794c29f07f93c9e8bc83ff06560ba2792c33f07860d8a78bd13d0cf53c563578a2e9e272e8c04c8a729e0b016c2a84ee58d5a2eba771c5251f3d3b8640b867a9dbf0a1472ace551e593b761a984049db70cfc94e4ed98a463b4a76bcabb156a3b562908ed388f248848d587e49d9f148c766c52118593b2e62786af17b93b261e6897c9d8f1aac3568bce9d8711ec4c24ebf85620b1a72ec7ad0fae155472e84e09d7b04ac29e4ebb8a4611e429d4eb98d024902752c5031d493ace02f84889d5b148c7534ea983860b248bc4d8d88f63632753c47b1c8f) (ReplayFast.packedGroup 6 0x480436950e98a4615024cac4191329439e281851ca1a314bc8d6500780ba05427d2d00717d5075601a81d51f49433e298846ca19305bc08d50c386a63e6a7efc6751fbd04ce09981d0986f124461b50bd859e0bea85bcf651d024a5c72450b19d42032a857c68108163722856c091012645e2843c095210d2906520868ca1570b3c1f4490b8bce186448550a784d60bb2850c34d06f942360888174990b03446424555985a155461c4a4194820852843c45d006941fe22e904b8a06134a3bfc3412095189631287810efd41f607e8164a0ef0cac1774ae595ca290a832d2610195418e23484d2a0b705dc1dc4c6398c62a62803cb7d082e2cda766c83b1d9a306a7adcf5b200d04561dc81150ca92b9655982cf15c9318e63182cf16f9276e33a89daa09304dc01a5045869e0d4401a503d86aa40f275ac07101b23ad2821c56f0aca195281fc16f038140f61ab8034a053141c28e4fb980d23ee2803cb4b083e2c3a615c53b077614846154ff5828e0e0a7dac6750a660d5c32a4faf8a4a16bc8d84fab8d1a167469e4f9b8cea46ea7ccc17107653dbe09d838293273dbc4c98faf15cd3dbe4dd8beb07a22b224c9c3cf13252bbe20c841b15dd269620b89a4873b01ac1ce4f5d967a107c5804f5b8836106457d4f3b821a043c32a4f298cfe1a3229fc65d0a7d3b9612580de9dbf168c2794af386820cfc5794eb580de10cc1d94c378cbe30da751c4111c8f19fc6e4c59d0d1936667da83c5153d33e63568b82991f3ad41b14c49961a26dc0b08bbc963b178c90c499395920f4c4c9497f92fe0f4c1e58a9a958b0b245624887910e3eac1e4888884cb0be41324ac589761832537ca91050a2b824fac5e11e090e5e34080a90b3a0e5c32b8f3a930b144c28d890e91bb3dac4bf8ac7078e2aaa2aac4bf180d145e0048910872f0e5c28b834d06a6237428b8353069a190419e83970bc626143568eb913ea29bc2918cf9148e155457f4a6f94ce2c145cb82851b3127d655e8a9b156e148c33191c4930b145c1a9834d072e1ab474d8ab88a2f145c6b183970d5a145c1cb89850d4a29ca4c2c517072e27d44c286a51b4234dc1428ea3122d261635686591d72102c3528da1130a2e8a4fac87b0a2f0e5c28b89f5163a312446ec6ad158a29bc586828511ba0cfc331882306c5312628b86ad13ea312451f8a67148e148c67c4c4993ea02a42058c490a4626146478cf91a8f145457f4cf98bc63b7a647c515156d312655e8b05078a2ed619f901a963b0e5c58e8ee493eb02a42058f5b0ce610a464d8f29035a27d258ec3970a2e178c35680a908162ae45d38a63050a20a45d286610a4a2c745808f5b0ce610a46478f988a2f1ab432c8eb90a2e2ed46248bc9173e2c3423d866307761ee4410867b077e0f2c41889b6989302a420586591d72145c6248523130a2bfc3319023103219ec1df83cb106226a2624ceb9172e11ec72388290fed2ed632c8eb9175e2e4c580866320ca3f342f187df24322e024a8ce5d06f51fde29185211769145e05484291936145a1cbc7f7072d226e23d903e8fef1a04054859d0c823cea1cbc0a9072e1fdc4148d628fef31241cb89510816226c3fb8da1130a1aa45d04c49872e02a4568c82910f525461cb889b1ac6226c4a88a4f94e21aa454c4951913621ec3408f7d1b4234dc142891708f2248e5ff891d8d522e3a48bd0430775226e41480a88f83245c44d4397872e3fd43e047f7924631323e0c40b10f636846b189851be9182616591d08a7f199c3348b20872f102c29f867312a2312441d839719f2306453c8c2717623d7458c439792a2312441d840b0c1240f41cb8c1518ba11ec2f0853b0d9322bc3db43978ce6196c2058985180e2c5c609839720ce070c3398b17123a02a42058f6f139e1b242d38ad10a26351a1cbc40b0fee0ffc527837b070210541df811d027614f44e787b102c21d843de83968c1320ec3398f9b02fa196c2058c19184e2ec46028ad3163230942f184bf20c637240e191390f921f2c3b287c10fae257430482c920ce0ff44ea841502c20e5e1cb855e9b9330943398b19184e196c20587f707fe3c9c8bc8381082a00cc164813b09ae25744ea87f502c21d943e0855f208a0e5e2fe83969893312460d8c2d1816148475349518c723ae229fc40b1fea14fc41d8951200e372467cd029152a2f9c60a8b3308f633e472950298bc626145d08a77180e3c1458b50078816306453c8c271762178c7828dc9163125467fa853f1076102c814903d0cb2401c0e1904908f614ec34e89510f61412634e85a70b261f2438483bb207f11e45f6503d959a261469350298a7e20ec2058c1915a6196428b90071632070c34e85a70d92419c4ea453f8816312460d8a83185a302c2f1852108f614ec3db87d30bea09f41428ad90a2e0e048338b25023a27640b0869d0b4e14fa4a8d1a312a13fd628a80a89ebb178c7824f3f88561a7a782c66f207a394a6e4cf991eb610a4647c1ad1e512b4621586a2922f3724480483b8a46149460c45958012233228bc80f1f31143e28b850f01bd02a605485951d8e313a3accad1227116563558ecb015302a469c4359a0920d8a054c0a90d5a1d642f1883b0b2a0d4c320833d1e9a29a475c82851fea0d8c3ad87d32432245a054c83b187a16541a68adb15120a1405485a106a6))) (q (ReplayFast.packedGroup 6 0x105c5b84af595ea2c2420f8b4495eb106c20c8af4934b2d1c20d841915ed26764ca89a5137526564ca899c9eb73d6c7d24f0d8bc2180a35bc0e90d6d3c1e78382f705e63c32783cf0705ea3ffa98ccbb1142e04b456353178ea23e3a7d9c43b087e1d447d94987939e261c1e789a8a62b03f48d3415380aa054a989c05d02a54b6e5c486ad17f14a1e2ee858aa16f016496d449f8026127a2edc5db104d26564ca89969ecb03cc278902896c30a1455e4b5d81ee44d258dcb1b16ba105c5d94b2396c22c8c20b8bc09cb3071c8d44e3f9eca42dc9438e3f030a3962988c03309113e3635688f49e93051c20785a11f193c7604c812d03e123f629181270a79217e438885f11fa238c46988b511830b3c04a808f0126024404c8f491e3a12fc0e388c0a61f1ab482888fca2e31ab48b848458b3a4c1a41fc845107e21141e9888c908b0f3c1e8884498f7023c0498c7aa61b1ab447750558132138a826c2cf0d9644c2797d099030e409278fc5251cd93a4679781e5209938b61ea90bc9c57415478f4e279c563a4471382f31c593a4617a82f71d214c2e06a842e9dbb024c04884291db943d604a80930c2d3aae0f182449d1f43d44b54d958d9604a23fec0930122101c6ca47298ffa1ca441c4e2b9c563a3c17c8eaaa6130a4c7b753078cfa1a32982c40d05260c22091c34502460d92981c6ab176d4c063558b06a5ff11ec8ca52fd98ea11146414af995f21fa297dc9dd0d5e26e297cc6a913cd260e3568982a5ef0f4c56044cd899a18420b2c0fd045605926c9c6a51781342e1e283cf160533fe67f8d93071e342a67fc38d071633fa979d2f318614bd607e8166a5e71abc5df520789c6481c2fb52f18c660d8a4bcc6a512f11f1e3e391fea5df2d3c2f752ed864a0c5c6e952eb862e0a9a974ca810b594b9e27784829a4b13bc69252e58bc239b2971c65915ba04b45194d99845241f254fcd99153e2c641e08bb09b6318f43098db11b2e37ec6fc8e030c0e17f462e52e18b7a1a7296ec6870c7a195c049801b005a023c04a80cd01ae185c2448dcd0a394b6e32b88f6a5b3264414289e0a5af289c09589f6a5ab00bc15852d38d5e3142968c6410d1242b445352cf8d5230ea966c65913c604ac57052cb957604b450552c986824b0e16783eea583029c1884ccb8cae104466552b98ace129a234c46909b14ad632b83b9022a20d40bb4b27803e2c9a959c05501754ac635689b093b7276c01a4e6980ca39a21a1c34306c939a6033806b1cd13d3e07e821d1e9d4abe345830c9ed701347b54d9f80ae367a367c5230bc611ec2f784bf0d9d46668c48521233116462928590a54f0b8420083fd022e075a3a8d2a70ea2079482752ad85f2039c8bf52ab8b42154264fc3d9193d4a9e0f3875092df25c44bb83c912dd4a9632c837d0d0a1952829c6a513752d1e5f28b47083e2c2a404c4ff10113e1628284ac9e6318d42af4f239e4607940f08f349e473c8c0f390529e3f3bec7ca81e31f091d4679881e11e3d091e12387270ea1125e03584970fb54a860168486813700e404d529f8202059279dcf3b02954a76285924e8fdb00e43f6529b88c2121a94bc2770e8d4a3601c807aa4ff007493f5289868e0faa943c18f045e3d9494d90b685af098417982d68c3f3bcc776861f1de149fe0188486a4eb06040c48ef49ff740041c58ffaa1c3438486b8393222943861c7838d21c149ce0888176a4e303d412d526d803a0212007c00f1463005440849df93be2f5c4dd82351431277e9368a310466277a936c23f047625e2930c5010c51496692982c6a48b04240bc4a9da48a2bfc1e78a9ca48b0f241e28ab6a48704b48c248bf81d622fc03e522da45a29da920d045006a04d41be523f880e0e0291bc1471b7d48b63568a60a44f142c269522585922db2911c5030c2133be1a38cef082e1c5c36583eaa43b017c8435215965e2f8c1e08ae085c70b8c16d80a8a41f024407c9236a1d700ec07f81e101d2073c875807aa41b024c19480dea3ff13dc22a849ea3e703fc10d81ce84f30bac17382790c212bc61158af0a3db03dc2e89028a3c703cc28184e9016a008426951d185961e52790c4151e4146468c881ea902713fc12f8812a07312ec308500d80e601c40379039201a17f481951cda1ae472e2ac90daa38b01c403791bb8ca219141dc51ab86821b126a9c4091aa545a60c091689dbf02c476f4f6f881e3dba031c40900c5010e0738042a143101c85042a380d20a8a8d3c0672459340e10f8d028d7f0c641f3922b0d7d466e2fe90e324920aa2409c5fd102600928b4c21d20f9459e04492b4a2b742bc054514380ba461c0a6514184661c6a89ec12503b144d60278084a25f1034149837aa24f04b40ec5125881a1a32242c05d0909448e8dc919103b1447e88d8b328e37148c093853d0e3646e288dc6ad16194466047809509e5443e1db82b30779276e81e89da955b2ab458883c515912a8e551910f1579445e0b683b8a2230edc1578432a21f0f145824aa3879e0f24551510d8c8e192408d510b90b224141e6889ea1f72cdc5f583c115cd3dae07780b6954b1a944c9497f9e9a2a9246ec8dd110f3dac4bf47c18f82221c1e78866955b0f241e78aac9b33366454f45178d5a145a87ac6a9120943c65f285e717d143be3288645076d43b62bf8d3ca1d7) (q (ReplayFast.packedGroup 6 0x30499f8efa8183095477e8f010052008c0e780df01c2030477b878b1dde01a40888ee90112068c07d80310bfa13fc07c8eeb04361c341f38f7f101634d440887110f3a3bfc26c8385002a181425286290b5e1a3c4a481d284ab3c040148023039e037c070878b1dde01a40888ee90112068c07d802f09f6095434784371df617f407c8eeb04361c341f38f7f1f0e1c443ce8eff1de220e493a8628886f073c01881f304aa1a3c78084fb0052008c0e780df01c21e2c777806902223ba404481130346154c2b88eff044e163c386878d0b6d095678084fb0052008c0e780df01c2030477b878b1dde01a40888ee90112044c0d180fb04aa3bec27a81730ae210dc77f83e3044e484441c44f584aa3bec0e78c6a84ab3c043c58eef0bfa00a401181cf01be03840608ef70f163bbc0888ee9034603ec27b82551efe3bfa265c0f91dd509560348089044e202c38683850e2210dc1f18838839f09540e78ef109ea1e2c77781111dd2068c28285071df63c0477f85fd044e3e1a12ac2551c3e03a4264ca351dd5095607a8eeb01da3bca0e7c1111dd2073c1139324839f140c0888ee90112068c27a878b1dde01a4386871101f600bc77e81cf05de0f8c41c9324839f3bf478084f50112068c03486f103520f9c3ce8605039e163c77f850d194e3bea0e7c4f50062007426584c908a6136c2438ef8818304447748225082a1e2c7778113034603ec0118029005e3c0441980e101be141428385031df63bfc77e85fd0d32163c06088010f4249844018605108e3bc2060c5071dfe140c77e858f01821c443c681cf0b66077c2e4823904aa3baa419cf0102223ba4112878b1dde01a404481a3185e49bc92888330aa615b477d85fd14621292419c1111dd202240d182250f163bbc0348c2f07ce1e7401888331dfe2dcc2fe84ab1df52dce34c81a324c2181496248338f163bbc0888ee901120894617803116e63bec2fe883305163bd2419c833035a05ea419c78b1dde17f40888ee90112068c1128832a58b04447748225082a1e2c7778113034600bc4238ef11f0e30be08981110062140427f8eff1df615c4255484785de498c174478ba65e3bec96a83ad1dee05cc1d881111dd2008c014878b01c2037c28185071dfa3c0477f86a10b1e1a649628c2e8f174cbc77d81111dd24b541d68ef7074e3bd41c28f0100d6089404481a3004600a401784ff07ce1c340ee922b0f1a4d0406f80f91dd63bcc423843b08420bc43c583e305ce3bc29a0c4ff044a068c28185071dfa3bfc2c78699084a1abc2d9532fa5aa05cc01884aaa4eb0f8c99742b9a4ea0ae470f41a383463c0299fc03122ed4cf6931829f08094cee34e93398c8a184298fd2950ea508c66e08efb00d603d4775806d0a0e03dc98f82c31dda3c0477984ff063603b499c85fd04614ce607a8eeb1de603b4780831b09fe0b0c77680f700d601b499c82319dde4834778808b04614ce607a8eeb1de603b478084ff05863bb447992baa66f00840425321858a49d2938c27705dd2a1e07680eb1dd603d470f477981d64a523a9c2b71dd91cd615d8eee88d312b477d438b89fe140427d8efb1dfe4ae477e431d85763bd20d1c31b1de505ae309846882cf0e3412f8323054a1cd4688917324de002c0b140f582ce4c840b58ef7058a3bd4779838b01ea0c7477340f581ea14140d18085004245da0b5c50502d50dde2329176863b08a418c8439063a387c075818b0ea50c7611480f5037649c47068eff1dda0ddc3bc831c86ef34441bb9320863b0c6421c82ab884a1a64780416b82d6059e77d81671e0105ae03680f51bd23bc41618eed1de60c7412f82c5053a05ac1528731150e0b5478086070f4e3bf20b5c38501ea3bbc77a838f1dce08440d1926c802308a4033839302d649bc1688d1100220aaa0b5c00b001a05aa99acee7075a3bda999c17f030e4cc60ba8ee6952f0c541798943152d4cbe30282eea65b0f8c0ef81da843f087c18c87daa4d73bcc0bf80e1039a4a540028eed263649ac15b8eeea657022c18f926ea65313d40b88f851df613f40de8efe9ba3117c6e8403780e2328c650929500f23bb401b8269007e00d422f8ef8a64f3bd41d38ee6a4e306ec2e99270a63f087410d931ea64715a4939531f9dce3ba492dc11103564812924c2c31dd9452618b93209c0b00441524167a63e38147738ef3229205fc0dc8ef502ce4c824a4c3e3086d059e18d84ff0bfa0e3c15487350e7245cc3c9894902cd45268a480f500a63be498f80511dda4c843c8cc090bfa1e44348925a9c0b3c0498f80f50346014c77c82c322923bb400e82bd04223bcc7778e05070a30249248c66a63f154c98f93231dcd4c7e2ac931f264b141c77f5323834605dc00e9148a6430af4777531f8aa6156477f85d30b7d4c760d5823c9f0f022c7c3531b8442087477f8f7f1dcd4ac6045808d1de23bf42818de8a0d70aa44059203000224927ffc4e51e853e962728ef88c4718143114f7f8ad23b2e28381bc9af315a477f4c098bfa114427f84a4980735e40944247887e087c1234b7781be141c34e4b5588521a7a50ec37b235e016c0a649cd939a28746048c03173645045aa4987930e2ddc1e883cd17412dde55b83d315992dc635592b0968f3b1c7654b31a0d62a223a8c7511efd2cb65a38b77082e2cc257bcb2d17be) (ReplayFast.packedGroup 6 0x1e0078007018e0974131855302ee4ca40be4007801e0a2c003838502be3b9c0be81750ad2069c1008efe82bf0a2c003807d1dde08ac10e838f1dfe3bac77a85d1196d05761c2800f02fe05749984007851603d470f8ef3150e01f47778317004a3c0425084b11df20aa439c8781000e057c8cd8efd0c463ffa0afc17f001e154c0af8230800f01f4777802501ea387c77983170552480c36887390f021e4c1458a871e02003c03c800726361294775855300463b9c1158eff0a0e17143478626851701f477780251de60c5c07a8e1f150e003c12e82630aa605f40bb838502fe41aa131c28b09ee13f477e82631dfd0a2e779807d1dde0c5c54381ce84c7141c07a8e1f04c612c42e88fa50a39098e779807d1dde0c5c07a8e1f150e2024780425d9dce3bcc03e8eef062e03d470f8a8700ca3c042fe84ff051623cc408880b0fb600140b08924846305dc773407d84ba0ca4778832d1dee3c04779807d1df61e9c1318efc80fb01f411891471df9098e543860705760adc77a84390c3d01f612e832d1dee0ca477883131de603d470f8ef9007e12c454380f51c3e0aec15b807d1dea3bb436c843905e60ce212ec07124723bf4118c0711de608c477f8507241a3bc478086071de22a1c349875284633bcc0078f0104620694110822b1dd63b9c0d3817484630c6c54380f51c3e019469786d1001e0adc776929502fe495477580c12665059e18d926e823304640ed40f59de63c0412e8ee701ea3bac07b932104623bfc28082c31dda0874033806d150e452415e82c51dde3bd41c78c6702ce344477b92b124dd097612e855305863bb478081ab0ada08f477d82bd1df21e44777425d801e497212ac56d02ed08061108eea834b08ac116933482330f8c21040c1830e064c993407784ba2a5c7784023834e05da00ac0650e2601dc7788eed01160c7c01e921a80230884809400f834a3bec12a8f01034a3bec15c8eef0bfa046477f8011040200540608ee70346008c014800f043a34647754011802a0ae477781a51df6030477381a304c63c042fe80111dee0cac7788eaf0e721e4c8718c0905a1005608c8eff0aa6005410080dd037900560608ee70aa6046477f80230052005410e8eeb1a32174c7a8401585723bbc16b8385063a3bdc0d28efb004a0ae477780151dd2068c7c38dbb1de10c760608ee705723bbc1c982d79e020ae477781a51df6068c2fe880b034a3bec15c87971ddd0ae608c8eff05ae0ca4778808b03463bcc54380c11dce019c1968ef704521f6c39083e703ba49bc91a80dd01f60c74775843f071a37643f882b8871b08a42a985bf0b8e1724347824902c2109218ec2d7065a037408c8eff0ba6339c8a642d782323bfc10080c11dce008c0148d190a0e3bac06f821d01ee387c0c382d70aa606f216bc1a51df6030477381a301f637641ce808d09620b4677e91471df10806011802901c222da08cc02f04023bbc16b832d02320e14158411984023bbc16b832d01823b9c11581a51df6156400a8ee90232045c0d180fb005e328c650826305a2022c0468ef11dfa0fec13882b10c1e0ebc32a42d784c63bdc18e81a51df603ec0608ee705ae2bc491a82011dde08ac2ac80151dd2045c03381a3005e0b449958ef106520ac478083b71afe19cc34c8936863b080439a42d784023bbc060831d1dcd08061008ef2851717f40074201950e0304773822b034a3bec2ac81a3039f003c012c5fd1e01003e69a800f0949005678082011dde03047738223034a3bec0d185fd09fe00547798a8707ca0e4c0e78ef6802b069477d82011dde17f40608ee701f6008c014838d002a038416b80df0726141c2818ef71dfe3bf44a18728802b069477d84ff04023bbc2fe80c11dce088c044806703460f9c37886910f260f94779828b004a387c00a8005094a058490d43e5834a3bec27f80c11dce088c0d1808904023bbc2fe880a871b069477d84ff04023bbc2fe80c11dce088c04481a3070a202c16bc1a51df6030477380fb004600a407080df0a0e140c77f883d1df908061008263950e3bca100c26301823b9c16b8329065a3bc477b8ef304020c761c6831c85af02240608ee70446068c03382630e1a45cc0d28efb01f600bc158838505a22bc42a98ecb1dfd098e0d28efb04ab13fc7804201834a3bec0608ee70112088c07d81a305a2156477f91a702fe019c8af920118fe0f940ef8d0304023baa0e7c32b1de63bc45438f86834b141499f416f82fe061c92a8eea81833c0477980c102de3bea060c1cf1dde098c70f806502223ba4060832d1dee0ca47788a8704aa034404481a301f613fc1f388532456077c16b843f08723bac0d28ef485af2a1c4f6426382223ba406081cf1dde0cb477b83291de20f9477b80f51dd610fc54382d7056a3bb20e7ca8704aa030406e81111dd2022401881cf1dfe14041318e1f051645dc77d428b950e17f495d924884c7095403481111dd202240d1926f24a20f9c348816f1df617f4012880b002a00141c284a52436154c0bf817a82df030406e8c73006205bc0f941cf871601a45438255018204447748089034600c41f3869104c63bdc12a81111dd202240d180c101ba00c40e78efb0bfa202c14583851dea06b452a426381ba0cac7788263004a073c77d425582223ba410d84c8839f15cc0f940c1839e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197c78648bd89ee4ada45dc1b52269173e2e78f64916f167c83a485387be4c22427c0e32519211e0f091f2907f01c4906483d8ce24b8241cc0f31a49075620581d4822b0d5c08a4325864a466a419ccf51c71205600e884e902320fc885465d8cba30da405c5050b6d16c62d8907c90132a8c81d8ad890070394755480184464a7a275c7930db601e222ed2351a22381466c409b85ea026a02cc05908ba13ac24347a181ce2322363c6470d8d1b262f086c88f3b40ac8954797878e1e3620b877c8f17486423b8e988d931b248c44781867a20323bec34707311dde9298e3e8ea71b2449747398b364c1a39ac6731e8a0d4c2148b348e53178423d86c91be51c8632b8da6848f03b4123471188f6148409391f68e07143438983fc8db304b42a146b780be4c4414d46938be246342b84691955a43ea314cf2f1d89189e043806501c63da2311cbb3025a286230fc67320b5171610182568b6f1774413457380ba22ea1d8c3b11e0e3c2a15cc161057109ee172827a82a301742a7918702a115c61a083688abb421480581871d39143619682b089eb071c11984172372357c94444cb8bc239ca264c3471019128679c85f088d30a1421bc7df0eae109e97885f0832f019c0328196884b42cc85f83932001091e1238804884706348754421824a04ac50443e582ce17b48c7801f02950f6e1a08c8e8763025c7838ffd05f2405a1d7c01f005e05321d6c32d085d073607581cd088a108a1c6c4b107190e8e27c8e00873b016c02b8216871b34748ff438b80ca0c5c90d433984b20ca6068842e863f033412c410f821e32ea18ec60b117a0fa218cc0551c450b5e08581d685a3015405a42b9824a0f0c0ca901923090ace23284aa85572bbc58142a992fe3d3456d42a78066032417642a5836a2d72151c3fb084d0a2e1ef8f6e84d30b84204830e84c70a54188425d8286002a118c481040d089e1a583db027e0dfa100c34b07b635d20eec4110425073e1a583db1f3506962068293193d068e32f816f8d5a2f1a0b3c0310042052a0b1c163144204945674163824e04ac4f9415f8c8e194c1db415da536184207ac12d2506150a061c659224903062078d6a80ff1684795407d8386354203bc27d123100de01a913308fe4aaa00ac4f3001f03cc059400d8ca219141da400781da059a002c995133a106c20f899e8003068c0af80051dde003c00a8ee7000e034407a8e1f000205fc0c58ef507460acc21783e100170d3491f400180fe003c0028eef00020054773800701c203d470f80652436000c01e91a71dda0e140604001802a3b9c00380e101a203d470f808b0112030c000800b1de23ba403c83fb0da2487c52b8162800b03d470f80051dda097c00380e101a2003c01b86d124060a941c2800d237e3bcc54b8ef1054e005477380771b760a8c1118ee8801b0014776825f006e1b4490182a5001e001c07080f51c3e01940ae800d0fb500de0028eed01ea387c01e80151dce001c070803700f1001600a8ee701ea387c002818b05823bd2006c08b011200347788ee90aba0a92002c00f002a3b9c003807700fa001203fc007002a3b9c03ec21d0995001677980151dce001c07080d301ea387c03287db24de486c7dc86d11a2200142a9807f054e12642344077802a3b9c00380e101ea387c045808901863bc4774855d23d1003e779800701c203d470f8065002a3b9c77b822902de49bc91a87db0e42003c777839300ed003e03e80f51c3e003c01e8eed018309a400380d10561003e03e80151dce3bdc11480f51c3e019400380e102de003c90d933301823baa0b7cef7000e132c07a8e1f01123ba400080151dce003c0c38cdb03be075a03ec07d1ded04662e99014818303e4003407d9de601f40448ee900160e1400a8ee70452001c07a8e1f001e03e47758187087e058c4d0870303be077408c407d870a00547738229000e038407a8e1f00ca1f6c9378721246a01de00a8ee70452001c07080f51c3e019400780f91dd63bcc40a843f1a063ba499686b6806f061c265402586a646b200ac02500fa3bcc00a8eef004a154c6bc8317000e13f401b8221099500de00380e1039d0056012800701c2033407a8e1f001e00540ba8675075601dc36880370182132a03bcef3002a1ddc0078175074e3bd41d68ef708720c641c292051dfe06941554015804a01f40bf800701c203d470f80150da24c7a00ac02502e205fc0b78eff1de646fc00380d1002a3bdc15b8713056201dc776401589fa001c07080d101ea387c116801482df003c66a4025800e038406680f51c3e003c0be817702fe3bcc0128eef075a0e9c1d883ab1dee3bd418c8439084600da012cf851df60094779831701ea387c007817d02ee4ca40bf8385000e0384154906b035a480c06180f91dea1b449358eea80fb15b477d4007800e3bec282807301ea387c779807d1dde2a1c0b782311bd23bc48a78ef9007e08043cf8a8f1a2201e40ae877c8403001c77d850522ee113c7c282011dfa3c04039816f046237a4778860702be003c6518ca1098e136c5b1825d1dfe08841138eeb1dd245540fb81d684bb15cc2ea8f6682df3bcc03e8eef062e2a1c1008efd011a03d470f806502be001c77d914f1f0a3be401f856d243605bc77342319dee08a41168ee7183a3bfa100c0070f4e3bea0afc38b1e01) (ReplayFast.packedGroup 6 0x1cc038806d004e0064870838f09323a7c46d84b11f42437a46fc8cf1146240446688f110ce22242ca83cb1086235406c842f1b7e1a7a46acd950e6642843b5827d023a235447584790bc238842f948cf91e236fc4668d951f5a0364038806f00da0ee41d986c724f6471419e864106a61054444843311621a7446f88f90c22184c164929716da1dbc16388eb0fc20c04610868d09ce233a46fc5e711be16e442848df8b4e236c4a3852511bd36fe47888510b2a24046df88db0cea228c1e5857d108536fe4808dbf0ce61a944834dbf919a1264480865b0b2a01cc038806f11460f2c4218e01202215fc1c48dbe9c03165448083cb108623341c3857f1b7f23ac46a85e11b4f11e47f44d95877e16526bfc407227535e689f87dc9ad711dc04c92069abf149472c4d51813211dc2714d358656250a697c09101bd21d679988751f664c5a692c50b20c534463fe84329a0744cc2a849db9fbe276a673c525174d0776126859d03b92d3e0738041169d171e34f85c699b704843514cd9893238aa66accd50436088c7f54cd59eee3f6a65dccbb1ff2086c7f34cbb8446087482c4cb7996e3b140c28e4a996f060c0c58fbc994f3db481281911cc9323e20482e1061921d67d9841508723a4443a4c558e7a44dc1da486d811221b261ed1b50cf5292e32b8a4a97eb0e3c85a498d8d3a03dc814494992924bdc4c64b4f81fe07945fa4af1807603a40c68078959f10341498382944f0a1494c49f787b236fa4bfc6530a5a14bc72e80c092db11ec7108e728e13104451b841114660fac5148709144e148420689f7081228041a0866b0bc21b143d8892f143512ce8c491d109651c26206841113ee1024500834107d628a4345897f143e2b3c50d87090aa2147c51b866b15ea28ca384c41112fe287c20689f70812280408e87090afe25b40ec875b0fa62bc257acc210bc22d3a567c41112fe287c5678c3c95e328dc62a8a1a959f10441f58a29191e149420689f7081228041a08acf0bbe2bc43624acf95ea2b3a647c411145930f650d87dd187931566108a32987b28cc51b8c218bc24862567c4110e1210344fb840914020d0450b83eb145228e45678c2113f60f0420b8a2d0cde149426487630afe0e644bb4c21882237dc3848c0f8ce630262e8869c95e319ac51b4acf8bc628ca4bfc5150e11232e29285a9128d1c5e1ab81d08e13104470c43eb88220fac5678c8f1e2a0fac5678c8f181210243458ca716d630f40e388cb079a3d344ee86750af630847d8812d0e2e1dbc3b987090e3a1f342a08d671a8a11bc26e8097097613cc6074717838e04a44bf84150876315435091b90b4e3f7438b48cb919632dc0928af0996f30f4496c1c703b21d543ae86cb0e3a04a422191b8919730f40e38537025a449c49687550eba2ca48d186cb0e3a19d44654ca78d5e323a651d19103b1323e56783eb17aa2b3c6478bca994311e473a4c8f959e2f745678be30bc21a2c2088c8f142e0bc48ac81c717620fac6048d3d0ce2328c23785ef19421f72651c6710a56071c2a8857b023a26e411a81eb0e2e328636591d90251323e6048acf08220bc450b812d0f8a1ec43dd91a30e3e45640e391b90b963f1a38dc2350e3531fe0e38a30986f2af44f881c7155d24b649682751461232e094897f1196105462a8c3d1f623f42578cc210af62772567c6ab0d5a30dc6048af107d62f4432f8acf17860d044d88bd10cbe15ec5d485230f8a1ec436285e1179d31ae338845b25c245da61bc3eb08121aac617c6ad16853076021923d24f930261f5840d1a512dce3b784791fb12cd681e80350bd620d257bc01b25412bc61f58411081a2bc4714812d1a512bc61f584110d5a10345784af5a28e1842578c6ab1ae634a4714857b024a26c254bc6a90d5a25a24e8c08f061526260b9811a8b07160c54b83cd13450fae2be83ea92e30a3414a803482c7058c4e8812d13111a5e04684fb10c10fae1f586a907d615e420684090d2e25c457886ad1052279c5be914118992bc657886ad13a92bc61e68233024a1ab45ad9123183525c64b88e50952f160c559497192e21ab455949718d5a2b648a089908d2f0fac208840d1c9e1034208896d07d615e420486970d5a289a34bc6970eff1ab451646978d2e1ab450046978d2e1ab45434697a5061f121f5c5790822103420482f10d2e0fac506896d141227f44f8877f12e10fae1f588291a6d0fae2bc8a9707d62e9c43d89ab167a19c42dc86a107a204940e3841518050fae09683eb168226bc0d18acf87a22ab641181d887d704b429187c50f621eec3dc91a30d961d7c41083eb133e0f44316867a87d70d040e381d907d6164c4c984150b4e454254bc57917962ec45438beb22b21f1433885b90d42071c3d884151b291a5e208840d05e21a3c74b887b1a6e3684352812d0a4645643e281c70f62468c36585930d2e04a2543ca8725ae049c0928ad2950f27544bb812d1321295e3b683ee9463105c9444a21868247924b6c96d144227dc1e989f0944325b41e883cd142d27ce23c80f493db09c418549a1a4fe15424ceca9d159a2e841e08b168ae3150c7bd8570932b2bd457b497f883204a24a4c3cf07a226ca4a1c6490c8219343299270822f045c0ed49378a7e19bc59b49258a4a16bc8cf48038436200a211c21b084523ce20492a69193)) (q (ReplayFast.packedGroup 6 0x16641e3817f0cae4b6c0a284590e7635bc3c68b8f14ea3bc45658233024a0dac3ae871d03e2026431b478d8d5a2e0c52f8ab50cc20a14092882306d51cee0bf814508b20f1c39d8b8f15962d4411981251dfe328a39dc14502fe116446f8579078e1ab45c18b39156a0fb633081251559051646f85990cfa030c0a284070e41051696d814511be0f1c5a88eff0af22fc453a8bf30a4a0fb45fe87590c6f14545f643ed91be15e45f88bf30a4a2d445c786571e1619cc5fd8a5d1625051696d83c711be15e40bf86571be205141e5885507a619cc5c18b391e162e345c281c70a4a1d6428a8b7e828b237c2bc83c725b61ab45c18661167237c45c281c70a4a18dc0a28b8d1dfa0b3c3398fcd0eda1cec20a83ec8eb31d648b1463791be15e45c18b850a4a2ce432b8f0b0c8a19cc5c5861315fa1784164834711ca18da363c40b0d8d0f1e4cc895b12a2235446f85790cae4b6c33e80c5078e393c47c8cf912a637c480482850eaa1d843c68f0d171d25464ad88d511be166433e80c3078e195c0a3840f1e9236fc4bf92db22764aac7eb81c31c9e25421e3c3cb078e2e3a4a8c8df0af233e447c92db028b37c40a28b8d12a214945c2495b9dda235446f865725b6256c33e8e4e92b73bf496d88df0cae19f406286731e1623e44ad817f08b237c44a982850dee1d6c1b08f0d171e2ff422090bc9e1b0d0435692991715256e47c817f08b237c44a98341050a1bdc3aa86cb07d20b3c4ad4f0b8a2a3c1e34f869d12232444447485590aa2bf2776c8d51dda237a77ecefd15f93c060e3905e9dff071c5f94efd8d5a2c4a3e0c525038e169c8d44299859e2572148c40d0aa21f04297852d05320a4401a4cf999f22fc277dc0d304a506c60d882588b7b16f406f4ef9a35a085a77bc14713ed3bd60a390a094630a141ed4145882e28c48be877c806f051401b4ef3a26e1a82778cef1159524c620889309de30a1453a4eef8e5e494c6804eed8cfa168432b8eeb881e1a32774c3af07010ae611982b89a070fc444740098012340a697c0091a5d276e00489da966b002459a497f801225fa4b8c00912e1043e004810e9dcf002491c4dd180123742772c009243900de004803696ef00245bb4eb580123ea2757c009241d3aae004924083ab00240ea4e9f80123b9274cc009210d3a5e00490448a1f0024287498580122612748c009207939760048e5c9ceb00247c84de9801237a2487c009121d34b60048d2c849f00241274d198012346206fc00901bd00d600480349cb300248994e5185c23942729cd5b05c2191430a90150d3935fe32c8d7e9ca3223c34e4e4f8b3a102c0628f29072d392e2148c9a99fb33f42a04e398bd23f8a478c8f10c2d26f623d89bc9c3f49cc1db4d7586a610a46ba4e05869a0f7c897427584ea394a700cb7f1be62e0a415c82b193537c652f86ad14e936fe32c840f1e51368e1d2817a9b1b36347e64a5d8bc20d1c3368a5d1461241e483876f07dd36563248651069e361e34f87470c251286142812d0f8a1edc3dd87d30ebe128246fc8df1331352600490510c7218f434f861324460cac96f4a978cfa451431c807123f609ac54b8d2585de2fd6195869e952f0024208867d228a3d8c8fd863d24460b7496f4a05882202c476f821709763d2a4ccc999171e1abc5fb49998d5a1aac5c3496991fa049c6d148df8a2a237a4adcbfd0d5a2e3246ac8d51435254e56586ad156923e647c8b5092a30d1c2f182cf07de1dbc41487b50cde2e0a498c0b1061d249e0048d4892230cac33e827911d64a5a447c615111e184a46fc8df16fe1ab45f64907868e198c3da48df91be24065f986ad1709237e46f8bef0d5a2e0246fd2db08f6237c5c78b8b0d922e0c3558829170d237e23d86ad11be2fea47cc6ad167123c632a88eb8c8e349434e48dfa08e4a4a46dc66b0bc2297246ac6ad1409233e13e811d001523365f7889b17f1230e32a84a9801212a2458c135115f00244a848ab88f62e02451d0150c21223e2f49226911300240a1904890ab21544e383c7162521561e483d3133121460848176884b10945fa8ffb20052106228847c9027114440947c180320e023a9c1470182194c95546c79e5202a2304c12712d916562cc93068a2f11e42f0875285ff026417f40d9828e4aaa00cc6530aa1002600c83bf001216543568910817f105c799407388220c22038c41101620c42037c0bf00f501b62f088ae804f051c20792ab0ca60df200cc5950a2e165435685950d8e182403680d9004e006445589110f8210bc461841700e62224258806f12b612647d0893080df01c403788b120611f0639990a10ed609f408e892712a611e47fb85428d8f1654036927b0ce62a5a304c60907920f4c420460991560f1c42a406d8f8216540368d37079e1aa44b4406d8b2a37c42ca888f079a0f3c42a88510d8e24c42bf89270a4219cc037806d0d3a256c2d385d32362070430487be911f24441e7888e90cf219c860407380e601c403788a291630e3c86f48a3a1c240ca444c07100de01b474f838f1cc91b1e03780710d8e01cc8618d870b723ad2433c5fd2189210e2f0896c8b2b240406c8595119a23c446788a310ce0f2c444884311aa22c421788df120e107c8068901119a23c446788671112165445183cb1086235445888df120e107c06c842f1b2a) (q (ReplayFast.packedGroup 6 0x2dc22d9c67d1ef912d6331867b10321f7c9108a04893b198c33d88190fbe48840a24495957e402453443998d4a2e8a0e2c017038a2b446b942a18cfa030a0e2c1c50d5a0a821c4c6710cb20d347d842a1802e0a841e5857916e10a86150801707120d24331867b10321db43ef85790d5628147148d3d14d22c7433e8b991496101c5e18f7716850e2600b86630cf620643ef80d90af211bc8ca8ec68543103414982a1077e3f9a150c6ad0cc6005c1a4867b10321f7c00b8579140a2c74149840d0cb20c443558d3d173219f425741c58cc6221c33d88190eae071415086ad070f2eac531900915710a860e28887002e1ab415083498af23b1a150c6630cf620643ab87df232a11bc2bc82a11e2a40248c2897b024a27aa150c5790a561d5c955811d230a34a2116cb93163a2e020e2c6ad002e0fac33188870cf620643ab87df07c23f9c13e8f2d1c822b020adc3c9079626da00bc0170b0d047e301838f0929041e19f902e80d319647804017963e1ab400b8d63161a31245f089b7177a0f2c33d88170ec21ef40348b8c802f1aac3568017110e0a845838a5316122c2c5818afd0932265c58f810708de0c1c8ca87e50f3212d40c8818b0a9e05ec7b84107910e0efc0138fa9020e1fac3ef822c820f291c0ad8b0315fa12642f38997077e180c2ff861d023e041c8ca87950fca12d438e8191032607c20adc0991a8d047e57e84771a8d041e45288a10fbe3cb48ca847304fa012c1408c670e661cc457486b50a52047c0ad81c50692041a150cb1f1efe1ab450283cb135a12642f382a10fd61fbc1cc87c30c6a0e242af42a1879626b424c85e70c060e1c1c783990f7e0a842af4399901a0a8629289ae802f2c7c33d88190fbe1aac3568017160e2c24116cafd163a351a00bcb1f0b12281400b867b102e1ef43b086ad10f226cc5dc8bd902c201a624c8fea802f2c7c33d88170f7a1d8440f87d510321fcc3ef86a50d561ab47969195163a11cc0258fe319e6178c00b85151729005e24e84990c0601a415080170a2a26a200bc1610732157c2b085290a4a08b400b85b281b325fc06c449d8bce186c24e85fe9fd70e642b0841520f53fa692c83109fcf0c24188871324b13ea67d4896e9fc714545ce4a538526103418886570b321c846b793070862294c06548b1869a22c2596c02916590eae32483aa926f198449b4c6b98d60c1a04dc0e3013505ae285816a87870f0c8c5497f9e9225fa69ac3f91a6922de29688b69f3b0c5c956438b81d60e2a50ec34b14390e3601f838c843f03b410f4eb5a2de4a5a562caa9242924c67ce8eb48bcb24c45628ede88e711cc2f285ee9fbf1ab455b4fdd867e46dc33d4fdb80aa013c4f682c69e63194c1b78f309fb311e423b89ca9d271a9474986ad10f6358c76a8bc08a5f194c297852d1cba0dfa19ac59f0aa222dc19a4e9792fe22dc7d643359d2e11bc19a837e96a711e423b8b529fa31ab4352887b10f23e444dd8ba30cc60f2c6c64fc787963c5a056c0ad00c13b8e1a38ee29a23103c7fa40d581aa34427dec6531e6322dc74bc34f17e208c474b439982c23cc41cc490f8856243a673cce7174922be1ef8e97115d3ee65dc8daf17553aae1a392c2915f3aac01788ae91630f7c20388b121413ed6096917b24853ece33e8cca8c6f1a0431b48bf8dde332a3d0c317117d098e18b87a0815710440558262965b1024018801d1d6a0b6e16d80de934b26945964fb185ae40726fec099038e37f258fc65f163d2aa655483c507922b0a554cb0b079e2aa27d6cfb1052e0a3c7d64fb1881e32fc1c181431d2d3eb620788891d2e0df27d4c3cb07a627e2774c34f1dd13e9635693009f4311ec5d14f918d5a3e1e3528b108eb30d1c3ac4b1f8cc2198c58f4f4f81323d3a7bfc3c9079626d277ecefd06113dee3568ac29eef0d1c16791a09edf0f7c3b54f6d81e638ca7b4ca6b17b60b3c5a24f678d5a2b027b2c6ab179d3d3e093800094bb449c096917a85171964833840f02760a2c3268a5c9e9b0f147a64aa799ea2a9c7a6c3c915813d2e939910e9e73198432f86ad17753cbe35686ab14d13cae02b805b04313c563558abe9e2710b49254f0d8afe01fa785d1af0d160022780c40f1b913bfe3568f131301322e28d851319153bf6719830c9de3146428880de931f0f4c1e7898e9ddb1a0472748798d5a21e26bfc6811afd387e8c78fb484f309e430a42df85be0c226f8c05506210eae32983ab0aed1b0e93986c297e305245f84d9f824a08cc7c7472d86a61cb470f933c806f04f401b4d9b817a4192651cf0103b12fc609c8034877b0d4c21483bd24e605dc202802f24cd2e2e1ab911695bf2b7c1e78bde822b045482d4b85852e089a5c1c10b02992dfe08e92aa967306047a74a758a4641840ec4a5f828a2814491495b8d4a256a52ec24d1a02031489d8d9e940b1a940a2895b8d5a2e424a9c4110162168c10a49518b36030a488c5a314090f1e1a382cf078d23e613b82ec91cb2a4c1de48dfa4fe002246ac9110d3d228e670869f0d46215632288a28ee3178c3b787710fc20d843eb85f50e9a1374306478d9cda3b823acc2cf12711cee0e385250eb11b1e19f9298878f12fc29281c71b36165a0a2c99911be05141e3857f138d18de66586570b421b1a1e3c999028a237c356857f134d05164cc88df0af2) (ReplayFast.packedGroup 6 0x25e258ac5e10bde308423c8b53162a105c5c94c0d886227a46148017181930a669e86590bae3ca20c5c18b143d307e00b8bb4982f3ccc6fb4c0d9eb6062497c89b88c5312c484e418b96b22c5c60584f517410626314818b03260624732418b9fe2062c7414c0185263f9a5f8d1770f4e037413c4be18cfe292a5edc54d1e512ed64f2897713ae27644d189e1139e1cec4be47119876305c62d8c290e2228f25cfcc4d182e316c8028c28971b43d44ed44cf899e185a027ce0d010a013c1c14b89901e162a1c6c0eb0719272660f84751819270e23b8479180127064f485768b5727044e485ab13852e1e10d821d0d76493436f4b719db600c426b4969813225a2586c54f22852bf671592a909623c8c0008afd03c63e0a57ecf9309623e52574c03109112b460b083b08a5b194c2968bf107012ad62cf84f2915f025426788ae8d87368c3614a578c26185404a84a8948f0174244497992f225da515c317127525fe27390e6927703ac49d494da20644042588eb6829b00c4010814c8c0f3d1c7af86071ec1250e06e85c6920f00ec01c8000849303a412448e984be3e7497548c988f238849104887859e29e240bc4791fee24ba3e1c05d0ae600c40a644b388ea12ca3c0c5b9199112d625a8a1087df197c3308bba823f2e6423d8ba8802f047c88d83ef023e005c3c086ad16122c042be888716051e063e183ee8c6304b41b543ef823e3e921e5c4392179047e356811f002e2f6c69c8817177a15fc5d78be10a2e2e321c4c7df059617bc3188540823f1ab408f430f8126023c187411f802e047c2be83ef0f02005c08f857b071235cc3558e291d8e29a45a185e3068e0b3c5e18523038e241a1c4c3cb07de1e0400b811f1a82101c3fe83df11624284298838887df0f2c1f78017023e16cc2be8d3c8f03005c08f857d002e047c1e58781077e34f489788ab838a4c123c0c57b07d6198c3558d731d8e2f0c291867b1032178c3c09022879722ac08f80170afa0f2a455c11f002e15f44648017023e0fbc4558663070e1aac7148d731a523b1c5e1812d067e46142f185231455232600b857b023d22ae1f58f630afa34f43388a9711433cfc77848178afa005a1f7c11f002e15f41f747ef88ee22aa1f7c6ad07dd1f5663d92c101bd0fbe08f80171d8e1aac5cc857b1ae63a9c2918bc287971aac7638d2914d20aa45da43878d560aa208fc6ad023d08b61ef88a10c9a44ba0e2c6491a6a1a7a08fc3cb0fde205c5ec85e70faa2eac5dc83bf038a0e1c331801710f219f45028499114208b43df87eb023d08b63b6822d1afe0fba450c659081a2b3c7028293225e44ec09f849d8622127405a43cb8faa0f2c50288958fee3b4a443ced514090f2e33181c50faa205c5d283cb0f7e1fac5028bad093223241c787f70abd205e0e287d50cc63f341e5c515045b0b2c3ef83cb04591fde3fb8ce68fdf1f543f783c51e9a3b5c54f47ef8faa0e1c40b8ac114222eac3f7812d0eba1ee47dc4817838a1f543318a050cf620643ef92170a2a08b23f7cac11422490c5d547d5838a1f0e2bf80168ea7178c97741c5838a1aac7638a051ae60cd676a8bb6838b1d4c1df8017038a198c52f86ab1d8e45c45db85e317a2126419a87bf0fd6180c1c7855f0c3714945e1433582821f7c30d8b1d0a3e0cd45cc47538cc619ec40c87df0ea63b1c50292211ae51d4e331867b10321f7c0e2801702821aac7638a050c36465458e851f08de081c5cc461b8bc6198c2648f6f168514e618c8310838b186c331867b103214e469486630ea6167c33d88190fbe3b1c2f1919508de07123a9c67b10321f7c3558ec7140a2c745cc461b878a34a229cc61b1a52198c19f8f650fbe178c8ca880d0a7235ca30dc2cb1eea186a24ac6ab17510b7e019897108120b7a1c3c017092a0a2c1c383c5002e125455d8ab51e9a3b54317c57f153d0e1e1c384950cc619ec40c87df059614541e5c5370e6248847004387892a167400b824d0cc618bc1c3840f0426070c3a9857f17560e5c33d8b3d079620641a38a56870f005c24a86630c5e1d4c33d88190eae15fc1c34753849a36d42bf8f17045b08b45d5462f8cc6047409e813b1fba2ae224ac663092a18bc35583bf002e2ea45db82a90a4204ec207837d07060cf413e8bd1179e179c44a462f892a1aac317473197562ee45c48fd5173518be331867b10321fcc3ef8ba9176e2f3c6c685210bc646547968b99099211bc13e8b430bca0e5a30dcab91b5e2aea24ac5a1002e04f424a83bf0d5623a4154840f004e0df43b58acf1d2e3f5c2378bcf067a2d0c53481c3232a0b3c6ac87dc892b198c33d88190fe61d5c3ef86ab170e2f3c2f191951e5a2c74237827d17321d4c2f2849482b312640ac454386c618bc33d4421929a10844d543ef94222d147b4834707de12d60e38bc4893b03444a18308838b1d5c19f8cc2820f1ab458440178d5a041c00b930110523e1a0add18f1bc1041e3568663038a056c33d8819059626dc0838a15093a2ebc093854317b611e45c6449d838a127400b4107820e071400b849d175e198c0ad8bdb1b1a2e7c2d98d62820f198c0e2815b0cf620643ab80170d5a349c0ad89b7020e2ebc24ec5791a710f2e59e82cf14c507160e28017093a21e400b81c5093a12d41e483cb20a5127624e88291d8d127624e83cb1052)))) (q (q (ReplayFast.packedGroup 6 0x50c254861111d619546f0865b028a19ec40c86ad05961cc490b8494847f049c3fe84070cb23ca4451842b1de216920f5c23303d5072e11f8233145d049e09387111eb61ab438881271eb61a945888711169a106c09389951a7a00147ad89a50bc23e9c1df8bcd1eb6072c43d85791dc60aaa0e5c5231f3d049e25e831d1a7a1c4421880050c32072c00283df13ce28f459b871116fa0efc6d084f5038e049c944887b0ede15e43b2877d1875072e0e580688c331aa418e44bd8d5a0c7669e8711097a2f745878b4b068e0c749828a5305922f2c5d88a5f16e60fa218ecd3d063a19fc03488f8863b12f45ee8a71161e1c445a5834717d62f9c2f182cf063a18645f148f9897a001450b8bdd0e222d2c58783df137234f45f185e111f236824b7cc2114bd23e61a38beb0cd20efc0e392890ede1d943da877d0a4623e45df44bd9a7a1c4400283bf002e19fc03486a5162228645a684bd0ede4a240e38da0897b2c4433184bd0cf523e62bc887a8a8f30342a3823f145d1fb620386810cb23eaa3e1c7211a791da616b8f268e23101c600452da3fa052429688c28cef0b5c8bc45479372303450b451797fa2fb425f8bf288372d341a38b1087af1aa45f143b193ce28f454c8beb04661c42158c0dd056108ee206831081730ec40c18e26809f08ec4bb400581720f5c1618005009e10342078d3d080e106c9178431036a06ec1bf835103b6305a1ebcd3d0a2a013c203840f081a001405c8d3d0836297c0bf843106ba120c3608517002e05548898f591da2322436b876907ae111c8824517809e103c203840d000a02e469e8a5f09061b040c885dd0a26145c1bc81c119da2bf46fb4517858e1c4c269c6130c2a17a4269441b94be15f428b421186fe19441a78351083e43d401a8081058e1c4c30941918f4e08345f84185a2322c8a05cd0ed000b36ac0c2846f0172013c2038431081a103c3428af7164e49fc24180051a7a15e433b81b1047a06420d8c6591ba20dfa0c8c57902f22bbc8fa865103223bec60f924f0c21064657785c90fda3374799418f937e26f44e24185809e101c20681b114be106c20780b91a7a10c41ae8191245e0b0c28a837f0a8e0d447e2818f1eb2431c88281db04220be48378185169d064628a8a5f083610c42a391131f8a3b4436081911eb225bc0f291f920dd151e52f8fd102a9063e7ac91131f8a428c0c78b528837106c4ca8479000906c605c804f080e10c4207868b12f22c8c00b8091011e03347ad886b03623cca05cc0b9009e103c0c4c54f0f8500164d28f5b000a26549498fa71f8e3e4205ccb5d009e101c52f88f9081e151c1d7814d023a10c46148587080e0de452f8371081a103c32c89c1002e17b41768c490a2a146c0c480b914553126342904293832fc42e882c70e26184c3278645138130a64d2841b132a178465048f98b16151e09c8d3d0af205e40278677080e103c1bc8a5f029210c420686850cb230a400b8f5b16ba151c47c8515001e06245154c299a7a15e40278677029204e41b886850cb2151c32a8a57012612a2515c97d13c2273c23b8a2a92f300642a8828f052e25e25a9c1e712dd145e4ca89a50836145c155401980320dfa591c52f0aa106262ee81888fdb25bc3f6490ba14a441c2229114910f2c5c429c6ad15fd0dee5b782cf15150a2e4bc8550809f013c69e828b0b3a1964340868c8517013c69e86590516214c1bd913b0c9a0df40a38586830b444c0c29030902b221c5ac437b9a7a013c2ce86591e520dec149828b10a6205414b8431002e16747ad8587028e009c1be80f11dde0cf40e18aef134627944f3897d1216278a429cd3d0a2a34f41bd8a5f009e167432c8f29002e3d6c2bc8293214e09f4218848302aa43e44298b2306fa04740aa8d591c4231ea591c297052616741a88373235a03c21bdc04f1a7a0dec32686591b912c5673f90950962424a314ce810c52426a577ccb7194d28ae87c90c705ee3d624a8cb0f137229c45688bbe8fdb3b1484c90250fda3d4a443cba1162e29dc4248c148bff17842ff8dad0be1214e613888716b5133e14988531fcd107e15384ce841b17a430840c3841a030a155cb230556107c5778b3e923b2f8c3548c608bb7256c48e404f9a7a2d4c027422d8d4a247205dc1c719dd013e05d912f0c9a34f44a88d3d017644bc1a78293009e08b4982831105ba0cc475f41559852312461140bb9a7a14540278ce71a7a15fc52f8483017610c40aa80171ab23d6c6148f590bb6429c6a345db985237b432c837b0ca6192447c8d4682ab055443c8e6082ab297c0278d3d0afe120c32c8f2919ce02ec218817f162a055443d84791eb2444c16182b71da2437c8828039088e28aa0aac4310afe120c52f8b1507060dec66181550ca21844268887b1bee11e47ac85db20692c5652f89a508362c5423c90471b41356600b8e609a8f43e458dcc6315db37dc3548a7101322e8220dcb1b1eba106420d8aec99cf0a5c70e4cc387060dec09a813f0ca20d3c87a803498f730a4626cdb312323172624c47508f23042614c47708f2301240ac81502f1303611a823317a925e632790f51cb108ee4ee823b1371013e4bc80f7009d25e64bc8c019a7a2d4e3408659093525e66008d3d0bba30341be83511a7a05d41be864d070610c432c8e3f000a045c89d8e431e66) (q (ReplayFast.packedGroup 6 0x23ae35586ad1c5234e45cc8b4314d237f45e1473b82860aac00686731e260a2c91b873b19521ab442f88c98a36037a39dc2ab02860a2c00692370d5638a43568d39168e2e645a18bb714d21cec5e1428b801a050c14588eb02862324006828b11fa37dc43c86a50d5a21ec8788ba30c1226ea47ec1cf04030abc10048eb93ee047443c86a50d5a21ec878896d17452326145800d1d26256a457c5dd0381187e33e80688517050c30f82ab06960a2c15b8f9b1052162a08fc6ab0d5a35cc5a38bb7023e1b245e8461f851600340a1834b0556196415b8115101e0aac0a1834b001a0a2c15b867307723c4c45741158ce619f430f918f022922be2c086ad10be322a145c28b02860aac6be811d001a256c43c887b1192358a100c43304011c4635286ad1b42358c25f8ba28517050c1558d7d001a0a2c08e8145105212f669c8d7311922d1a145c143181e16020aec5ed140500360ae828b115e12f40ae81430556003406ac2b701a90036145800d097a0a5c147815d02860aac4758711027223f2388c711083d23f625e828b11d60aac2cf815d04fa061423786a510f21ab44ad85f717821e745f2428b897a0a3c0ae829711fa050c155867f041a0a2c1bc87211a8123f6155814302ba12f447e80d511d700342c340d5852e0a3c33f834b0cb219d45c683b9076a17a40b980d51cb90a2e8d7868b051500360ae90ed11d605740a184bd05560034457cd7f1a79003614b828f056e25a41bc8135115e107c30880d5001925a68d7868b11f2107c0b68b8b221a0ecc3228db70c2523ae0a184bd052e0a3c15588eb028246bc345828b041b121c93f8e9904191dae10081cf0ed603541578031116210ca245d18709163b9410648fd856e12f2475c4bd02ba09f435288790d5a368443d9005174512f633f814306960aac32c8d7d197e12f44b488fd0cea23ac0a481390c322cd40498a5692d3050c1558d7d069619fc30288fd12d2052409c8835261e12a24b4c143097a0d2c1558cbf0e6635f40cec3af029a0674825861491fb050c15587331afa23f439ec14902721cf415282c68e7b1cf452b48fd8b0e12f60ae8dab097923e601684892231107e254841f00691dae5c2867f0696196410081cf01aa0ab425489da897b12f401985eb0a6b412c30844bd85561ccc0a1834b1afa32fc5c28141026a06f652b819d8e7a1d1c0ce83b282bb050c1a582ab0cb23edc3398f1320a21a740ae828f052e1b0c4938ef1063a0adc5c5858882bb414415581431f6e0d2c32c8d7d197e05740de8149027212f20dec6730d3a414478983af05ce185428580df0a36162a0aecd7d0ce61a7c8288fb7069619645c28141026a295c361873d1d6a00cc7cd85348287196409380170cfa0574203849b0285057600b81270ed60a5c14790510cfa19640ae8e59037a292c2df83790ce233841038eb5228e18520dec31d0379057600b815d0ed61344475c5150b15134614781270cb20c7426848d59c221d1c06890290d451dae0ae8127002e0aac3998d9506fe1dac0a4813914ae219639e84e68ed7161c67083ad09cf2d74163415d824e005c82882ab09ce21943b581410a5e36541be837f0d160a3c14b85510b7e451c0ae44e7824e005c82882ab0cb219c4670857d0d3a050c21788d5065616cc0648d230c2a139c7948731058639741bc903e8e63049c670842f0656184c2f5873090cb049c00b82ab003e005c093867d0556196414b87f7080e42840a1813522a6144c28d8a571bd21a8a3fbc127051e196426845bf8a2a14443fb86130c8a16fc34e47f78e8e3f92268c7f7037b3c1c3be8645041a184c26881bd0e8e1a8a3fbc5150b011df6783904b26711d969138cda803f1ccc398801f005e0d3c52b837f0e7a06d416347318e661cc41bf813f036a04d452b873d058d1cc632486511b0d1c4606a90f502ee43ba381c673085a0abc1da419d833a0b1a361c67f095200d471e86108c974a942a884610bd9152634586850c3217b401a86550a9244620d8c52f00124a948c781b08c3311fc71e800f156912f6339867d0952195495a82ad1cb1106e33990731e8a10a471c8f4a85570f6400b82ab096a106c2d08dbe896b0f6409386590b323ca428a840706ea3c1c32386450aa241fc308441b87b2005c093905105560f7c32c8143096a19c4670852b063a106c34e8eb504623cc48fc8a550236295a25ac3df0b1112567838645244614742df80d119b5106e295865906de04e40a484a91bc10c763388f0685fb198c6c642ab85560f7c2c542ab87b2005c09382ab0cfa0f7c1df80691052145417e89cd16ae1ab45d58bc5142226cc53584b512d10bf658f867b10320b2c17e86ad13fa267c59e91e1167d0bf61658b1f0d5a1fdc17e85e109922c144fc8b0111fa265a17ecbc7175a26d447e8a1285570f7c1df8659024e101c0a18739069a19f403482c11052002c77486c3023a053495986770e06121416486ad163e1fdc15582fd0a7a1ee443242fd941226ac5808a63174a2e4c0b080990fde3c42155ca1117723ee45ec8bab136629ac5848b9b02c21edc04c864b06c20bf478c8f111e1212644094143880e196479481432142153411fc127080e228c3fe842b0cb23ca4778834d0b4a419c2c54143880e0b0400586591e5215340938659047e1ff4451842b1de20efc1a6867d026e) (ReplayFast.packedGroup 6 0x50c05c8acf1b2a1fdc1bf401f8fee007a0a1c0b9159e36540a140bb98222dbc5198b2b189e30fc54580990175050e567867d0cb20dfc1be828f052e1a2c0a188eb11e2193c2f484870aa1050e32386450aa249fc06040c3875e030a08bc96310d6231c44189211182250208ac293081a1274897401980321622061c14d02b900662c380c3017200342cc82a1176a051400c8115069619cc3818ca92566003428d80df04a6217c43588831242255c23b84f4822b003400c811d018616641508bb50a720aac9598145023a062c0a185dd0aa9006605c80c30cb200641a58d7d056e045200cc019052e0a3c00680b9018616641508bb50586045c2a880090c8e0bb44538e3e822f02e4161800d176a49fc0bc85dd1c7d00660068599054202e406182ab176a0dfc00c8649022e47d412e817b05da38fc029831901a210bc43a40c381860d2c05c852f06e60dc47f38d95018514be06180b9159e3652061c0b9225e1964061852f029a1df2297c0b9225e196426880c3017244bc33e86590a5e0a3c1bc872111a914be06181390292003408e8711095202e489788650c25030e05c912f0cb2030c268c6731e0d030e05c912f06fe134405c837f051e44bc32c80c311a9046e1bf8297051e1964297811b0d85235678388d506dd030e32c80c31e0d25461d78768922f14ac4d0415b8a66056a0e2c1c513710b6616c90569153229c985886b118e22a445648df8236295434e48db9c9e308c6088c3318b2315c61f84bf1b5e179c3db87b10fae468c3068ea91f75222657d8b2b149a2c948b18b328c3f2c6460d8c19184a308c5ad861f10760d1c46d461f9632309c53c884916b5165670a847b1ae5158e79b8d73122e34e2286c50d0d3d155623b84f513f628e451b8a29140228b433685e3068e149497744f5846602642a78f348703166446f436f8c8a184a155ca71142e2c3c5d08bbf16962f2c1e38be6838b29c450b8ba11e9e2ec20a1ca3317ba2cac61f84f516dd03669698be28187166432386450286154493f8b2701833a6430840b981720dbc16083d9024e0f7c06180c10555030e1ec812701b202e4061836f06ea0b041ef8659038a3ba40a685ed1bc219c42b1869c838b19f494740d987be161c1ec812701720dd41ef86590b2a162205cc0c305820f6409380b9081a4c140e28380817302e406c42ab8c3e162a06cc3df0b160f6409383df0b0e0b04005882a81730f641ef812701720b04061855506a205d41b6800b058a003432c91ad055603642d08fd6855715e412b852b0ce22dc40a2888925f6385479b8d39168e11dc25f82ab1f96063485448898cfa1c6e2a5868c8ba71abc4ee45558a5619c433e86590702378434585510a5b2c9c22f85ec81730b0400580b9081e03642d091fd096b46b47eb40b987be02e42c4431993f627bc5688a2881730b0400580c3001a0f7c1ec8127058a02e460442ed8ba61a7212ed1370d3d02e65da8599028a191c2a8846f23ea49fc593817905da254405c825d232a1f743f286cb0f5e205426f8555097e1e7462240b9987e28cc5b78b2b151602e427a425d98ba30e411dc79d2525030e16083d9024e19f412e823b0632030c25a43198582097411d8319096b0b0412e823b081a0f6409383810c920a842e7869c84d309a44dc4495942e26e45a58bcb17621c6c5ea427ba3c6184212ec3d9024e196424a834d0582002c3fe852d0576097409b84a904f6222471c80c107be12d433e8dc90b0914b6160849500160d3425a83d9024e19f432c867705ca265c2968f290d3a454c2d2452d80160d343fe86590a59265e160849500160f7c3228997029a14d24cbc495096a0b04005865917b523ae173874701ba23aa24ac65907b2049c24a8f0691d7171c350471190d6216446388ad120a13d44a0449587b2049c33884948a7329c452d897d149a27bc27a8a828287008432281430c2636e435144b5880e0f6409386591e0e0f640938671080e12561ec812707be196424a84b50b0d09a64d1841713350036134800d034a049c33e840d0526196423fc4af062109a600681a5002e0a4c23f8539069a002c20181f904d114e600681a5024e005c206829305424c1418882dd0b9e10bc351447f801a10341498539001a069400b8127081a0a4c00583810c92194419ac69f1b72184a155ce4d1d0a0604733428b9b9a01540074143a44e1842006c00d02860d2c145840705561ccc14790a10cb2456c3b4428b801a050c1a582ab05160cd4388847f005600b406b85ed1b3620d223fc57b246e167c33a834b0cb223ac0a4813916ba003c4cb803308fe15242798c9f24520adc05e83b4932f00d472e8969855a0b1a4add1c1076923ae45b88ea91fb3c4c778471185161454388858a91d719648d78d7d0d0a387c72e473b8cb219f47898e1f143a1a2c8e48ef08e23050c1458335039e45c41578ef0866b0a2c28a83350b11152632c81490272152219ac335051634f40a0800d02860aac6be828f235e1a142cf8b85069619cc8b881b0866b0a2c28a800d0d561ab46b98d39168e0cd4502428b8e7600340a182ab051648dc43c86a50d5a358c77f8ba3172211dc3888e448e770aac0a1828b0e76003491b867d0cb2387c0ed883d09aa15e447e8e4311d523f6155814305161cec33e8659001a387c91b81db107a13542bc8d7d2566))) (q (ReplayFast.packedGroup 6 0x45e33890511b2a046c2b4869c810b021405fc10f0b01021600280190b3e045c0a08185090211bc0a2810f001a04dc007808501224c2c456886b118e241418f80be810b00340028fbd06fe09f45a38c4d0fca1e6469c85e3010a2f8c8958bbe826f0014108828f0b7d045e0878588822b1434454410f8a2a001205cc68b13b600d420f846b08c2005200cc67d000a196400c8293081a11fa00cc00d07b20f7c00c80b9105602ea06acbf505d902ee24a85d31e6e35cc3578a2f22822daa05cc01907be161a00cc3df07b219f4002800d0cb2006433885790a562d1c52591f906da0dd432a84570462177c46f846f004e17bc0428f371a721f745388a17161e2d2c3658f76810b17bc69c86af0fba2dac544904d1651009e82885eb0d85006600283df0a2a1622002c02700321fb40024027803202e400290a1026e1ccc14b828f069a419c89787fd1f5a1a042078659083605d40138671021e38e423280a90b7215da013c00d017200141a6912f2142047400c8ef50d02103c32c802711b602a2013c019000a0d348338659017244bc3fe8fad081e1ccc20d8ef50cb242bc11f401f856a256c0424005817602e400f8005034a00642078c9f04fa3bdc00681430312398200fc0190172035400c801f022a3bdc5c4401f822a003405d811704fa009c0a28b4718f6007c3ee86cb0fa2205469c86af11122dac4248a88804f04ec00c840f0172051c01385a1122e12d209dc11704fa045400680bb0542006405c81150b1220c41a8813b081e009c2d084b4822f045405d8019081e02e41c18d11023a062a08ac6590032103c42240bb817634f405d8019017219648288fad006603546ca88d5197d035620781a5099d02ee00c840f0cb2391a00cc0bb0032175c2d24019817602e400c854d214102ee05c865900320d34399828f225e42842038f290ed1006605c8019000a02ec1a580d504023e6a06ac00d00320454241814301aa02e400281a5017619d41a58c5502ba4acc0a684d7022d035605c8019000a02ec06a8019017200140d280bb022a05743b5819c82bb02e400c8005034a35f405d8115001a03540ae4179869646bc6be86850d160a3c14b81b0822b006405d85791a7902ee0068179017602e400c8005034a045408e8e61037a21ec0bd8ecf19f905e60068019017605e473080b9000a069413e81bd031331343ee87d102f724746b18da11bea12fc71b8c6312b905e608a81410b12003400c80b9000a069405d8115037a05e495981891f0a3a840bd41bd9cc237d423b892282f70a7c0bd891d1ac636846fa8607097e212c5768bfe82f705ec5fc4189822a05040a480b90a3602141634179822a05040c44115817602e400c8005034a35f4006811502bb429c7218483028634f475281168287055446641179ac636846fa84bf1ebe2c6c87f41158172006400280bb1afa00340d28117052e0a3c7858f431a7a15fc1c081db176a390c2c482c30bba37dc6b18da11bea1d4495484bf03260b6205dc0bb0286045433f865906f21a3424d85a4828702e400c80050176050c1138586828702e400c8005034a02ec08a8587026a06f42c381b512d2001208ac00d003202e400281a5069635f414b80bb1d1e390c08a81430c8a12a40b691111715050e05c8019000a19fc1a586590c22050c71e904a828702e400c8005034a35f400680bb1c860d2c08a8647028647e40e841438172006400281a51afa0a3c00680bb052e122c13e8e430586076c08a81910b022e7c45781a71bee2bf42ed4115838a1aa41d840bb803219fc05d811506f21f0a08ac0b9003200140d2873d017702e400291af1afa1a2c1478297041a25e200cc0b9017644bc45580bb081a0a4c0d280190ce20df205dc115028600640068659063a05145a381550175050e4148018822b0514006865900320c742bc8b47003e20f408a814104ae4bec26a854f0396385479b8d3908ee12fc85441158032003432c831d028a15e45a3814304fa04520a1c17914e2285c6b58ba0822b00640068659063a02e40a28579168e14ac1c1868b0aa211bc05dc15d003f385479b8d3917c612fc4254019803e006405d813f0172045400c80bb0282007c08e8143031712f40a241438176007c00c8141017200340a1834b0e06045c1bd4143828a04740aa82ab0316187c76785410f6e1ec43e986cb102a30840a1401f8172007c0d28293081a44bc324837d86120b74176c42f0d3d007e32c84d1003d050e5ba8a37188a31fc597401f803202ec0a080b9003d02ee00c814301760d2c3398b85017235f414791af0d160bb413e8acf18aa1c0c33e800d0cb20acc6208145022e05540bd856306f719cc18ccca911910bb605c8acf0cfa003408b81b085432d1c2ca8c4d0fca35cc3dc918925e5094e1bd8c5882f731645b78a8b1866315c167849921f902ee0a180b9159e003405d817b03160aac30f889b02b905ee00680b9159e050c05d818b0556187c08b8019090605140bd827d18f61f743f286cb0fa21ee440a88891faa30e453e884916bd062e6088c5916de28cc5958c3f15160f1c619417b81720dfc32986490ca20d3c1a88ca90a1a1354256846d006a020416340bb801a050c05c8acf055600642bf80bb028a05e6623815d9c2a3cdc69c86af097e39145448099145d050e05c8143159e19cc32c8f068287) (q (ReplayFast.packedGroup 6 0x29845568d6f1675056605086ad140e2e4c0028185156d05063399051051d028600280a1029a3edc05086a5034a195c43186ad1a7a26042cc8d6f14e60e0476081250afe26ea050c6ad02b202840ce81410d560c2c1b78bd10cbe0e0478b919486df0c2c2bc836f06820df41c091950fce1f4c3af881f03b2049433d86610afe26b21c0c47714090df65068a0b0cc214940a284770ea50dbe2bc8b3f0cc219ec40c87df163a0512185cd39142a2d242bf8579136e0fb45de41598d5a06740a0814d02b20c2c8fc836f0fde46543f3875f224e07645d38421038e0f74241906886df28247568a0c86172ebc50a847b025a29d45e4415993fa061459e40a18d5a05040ce830b0d4a2d345f48341203629cc69e8381140a15e4050847717ca2f0432e815886171ab43528b4d14322ecc5f492ff231a449a0cec6ad029a2234352837c82831ab433f8605029a05041b7819d0d561a94987837d06820e043398f130d3e1a7420a892716ee2f4407985e1028a0c2c90c82c91af10e063528d3d0e420fac5028bc117ca0dfe23b879d184106760a686050d4a4c3c1be81a50ce618149878f130d3a249c0ce437d959234a41bcc673051d0dbe45a86a5169a19cc3558b43051f3c4c18c4141829a1a942098141051e0dbc339837886f70a1461e43798cae3c1a1b7cac906820de2147c67f0d561c845a141418d4a0dbc0a08b3d1572298c1a0828525322eb20a0c605029a11ec355930f051e0df40a0837b025a29747608a651e5e15f44bd437b9e260dec55f437d93e228c44f5428f955e294414789fc86df2b245398bb3036211ec760411b8236184a0a6c005029a0e1c0a681cb002e05341b786ad0d5634f4583833f17a24a641428f2f00c6051442584bb0c2a184416e864505d90dbe0028d308527342c55d83c915410536002814d133a2374352869115462b140a2847718421f943dc83bb0c5d05360a682930d4a00141b742938d4a005c031800505250de65f28a2714e50a4e149814510522c7c1ba86ad0cf620643ef8469184229b21bac6ad15863c5c61042938d5a3e4469b8be5052629ca0a6c0050d4a05341b7ce7910523f7c3568b1f15fe2e741b785e10f190dbe5cb85251729053600b8a05029a0db641481c5103207420e2c4770fbe1ea490c84df0bbe40e20a6c00510c605341a886ad17ca30843f3875f03b215fc311414d800a053440c875703890d464a28b4c869f0014431434d8656184a18fc28507a20494234836b10321d6c33d87d320d9063e7ec818e85bf00ac16f42eb8af63c3214bc393052d0b662a9893682d7193c0b542b580b63f6a159ce4b07790aae0028a4885430a143b8429f856e27b20b1c1df02c50a5e191845c847f1aac11f4293850a1b1a147c12d1d810a2e8c692a2847f270c4e442279a4e0f3c8108d2684230f444d8420d879e0f4c4c54201885a0abc7cc41d19e7219ea0e7c98f15860f444da41cb8d563fca0e2c6ad169a2b244dd913d143105263398353085205220dec525235506c63118ac8834b34dc43d81851301067671481851ae5062e330865f07de0f3c56a4189838205c42c04185825a18b4546867a82f704b4830924282f32be4644415d835a1b520a6c67b0cbe38220a4c8e524c50506304862b1b1904fe11585b0827719fc4614139986630fc62c8591182104de22f80be826b0bac89b89431de5049e2e8850f085a1a8208dc5e90eca185208ac9d9097e273a087c7a70c2903c66088c3f097e316206ac9a70d5a271a061c2e106de394205fc26d199d02ee1ce80f0817319f413b8d24804f03441958efd09e20c3200cc7cd227100563568b06801b0034590866b165d0036336866f1869002e30a86110c8a0352002c00b000a00346bf9078801700343fe8005024e002c33888a0801700343408407000a292c6bf800b1c0a1612005c005001a101c32c868114963ae41a687fd002a002c3b48951006622c2005d0a10582002a00ac00d080e1a040028a4b1afe08fa006c00d002a0064093880f021e162a00cc0050b66003200ac005001a3bdc2d98126801b00146d58019001a0a4c206912f260a1924328834f1a4a09ec188400d800a006433e8659004e0d2c381800d0172021405d873b1c3e04fc0e782b7002902ee002834b0e060214339867d0cb220d40a486190bda00ac47e40b98cfa00640138673001a001405c80bb069619640618135027e00541bc913b0b010056339834b0cfa196464f868b11f2310405f80351c7a005205fc033051502ee1a580050282292c09c905b055a152205cc34b0e060212006c019004e0d2c38180050cfa19648d78d7d0d160a3c14b800d010a387c05c802d11f217b441a4085a0a23bc2006c027003235f4147800523f216fc05f8673069619f40068659028a0acc0878179011e24d4435895f063e3362013c019010a02ec08a80271056003408d41158ce20354415865919c20bb430a83ad01a225fc79483790e62139a05dc019004e0214415800d23f202ec08a811b968e35cc0a281179e6e3b6469c41158ce203540028659042241446ca8e390c26397432790c88177009c042882b001a02ea013c0850ce2001433e86590b3e292c2958115027205241b886191bc2009c2a7828a822b021433891f9000a20ac2bd8257003214ac2cf800d022e04541bf828f0c9504561a781151f79) (ReplayFast.packedGroup 6 0x19cc2cf8657000a4c1c5aa8412812b020c69e8657015a051470a8f37012a34e2056c67316aa3c1a04ac477232a1f943d7900e8013002401bcfb31a7900261df8d3d027a025433e86730106002401b86530e063bc201bc65704620aaa004c13d116e02b4004840b072e10a40ea4009827a22dc0568e910e0619cc2bd85a1006e0bac00482ad24d2021409a40378ce619f42378545027a22dc0568e910af6195c00286550bbe17bc3ee91a30d9604cc01b82ad237606ac163413382da04cc1db81c3082a057c0c48ab115ae04a45af418996d604a456d415f96ce04a456c40ad827a020424080ac812b020c59880831a7a19cc2bd8657000a18dc7838f371c2a34a469c82851e5a1f748d187d10d3a458c2d3859116bd020e04a8083000a204204ac095010600140af857f003600ac14d81890a2a02820c4c189011e0244126820f023a062c0ce896d0bc64c3a0c5c59d2391062644983cf11b1057e8b88082823f06cc0d388b70766057c15782ad04621c5c13780de8107001404186a50d56264c1bc820c815719cc214872c81070014055857d0d561ab41df8095015615ec6b98d291e5e0a140418a0f09422f0a041cd3d040220f406f80830d561ab46ba8b431ae63a7c502818908f204742b840bb86aa0ab47cd40ab800a02ec28a80aa817705fc4cc86ab0d5a19e404a8d291a7a3cbc5e88bb7050a19cc2f084991b661f7436587bd0f66492c34e8603082a10a42d38b430ac2156c094877b07d102ae00280bb023e28141bc86ad02921a94055887b0d922f0205dc57f000a02541df81a5031606c405d8d41028a1ab435581cb1a522f445db8c210e6a2f0c2f087dd037a2d0a05dc13d0b4202ec0e185a10cae1ab435581cb1a523cbc7948637121a2d0c16782a1259106c604a80a10b42195c35686ab039634a469e8f2f140a3ca431b8bd1176e2f4c5a18673050a11dc12e8499059e42ec63590b8834b02540d28d411f6e104a0d2c18b08161ab46948387140905c6299898881571a9405541278ce6049a053c4090e69025604a80a70afa00143528829132502ae57183cf17c9029e04a80a707d63d8c47e8d3c814f00141c08d3d012a0fac7b18171015619d41df81451e2620f45bb87d5014e09f414682b7061a430c8dd82ef0c2212ec0e58477241617da055c0950cea00141df80a1056e0b0c1c08b8b0af61af48d98188812b02ac2c38005015602547d98aa4829311e423b8b928157025420881a5036202ac15b83090622029c289883e815710440558f63077e089c1bc8148844f10442ce836d17163ca4254864107720ed41a68c8a839f19cc5bb41b1812a10447b18d3d0ce63c4c5bb8f970d39069604a857f1f66350204ac1a50a2a001404a8380834b001404a81cf0bc2062c22c80a1130e0adc61086ab0d4a1f7410686ad132619cc7898141044e0acc1854095834a145404a41498d5a21ec50288951ac502560a481a51a7a23f4049801b005a023c04a92af1e050696002814903621a9435681a5174506c6002858106f2067435681b111b105262bf81491a7a45c447e4149800a028415b857f1a8234a41e7818b028a05241c3c6ab03962f445db8b430bc230841a087dd0c361b121c0c6ab0419084604989d0841b08341084271861209c4163436f838a0dbc0588017191e2a5c6d5436f8a2a00141b743358c8e193c19a436f86de3cba131c04104c50db6321894a85cb13342e141d585ca0752067c19f019e084a0e2c1c5000a0db41c3437d800a1a420e2c005038a005c1be839307620e0447943b1838a005c1c9837d1a9214541d683b10d562c7c00b8af30d5a2d0c5838a0f17862f445db81c70bc21494379919d0f9a169c2cb84bb26750ec60e283af8a2a34c21d6c3eb19c23ca4013842e87270db469e437d86da0df4797438399c20e06215808486fb0db41b7cd290d5a1aac142837c86db14540e242e585ca24c20e2c005038a2a741b680a104fa214c19f86ad25322e721b6c1c51fbd0a3e331867a838b1ab41b6838706da1a94348801710520a4c554828f08ee07143ca912a86db1a941b780a104fa1aac1b6837d960e0cfc1bad29917a10db60508375002e0db4147437584fa3e4419f929917c90dbe54d86630d4a0dd414743498f7237ca050c0a100021ab45cd4001800a028476386ad0142000447786a506f22f7a000c0a114222b041a48bb9002e2a9c0008a6b06fa29745d583ed063f15fc4d9400181420d245088ac1154e0bc404c831f14221b042bf8b0915822ee44d983e1024a058400092451e1d0d26356836f01420d221bec06316890dbe00280a114222b0418f89490afa2d1a18fc185175508ee1f58412829b20a443c40a1814205340e5419d91a60f3c448414d8142053435688d306f20e62050c0050d5a02840ce8d291c520c7c3558bb7140a11dc11d8bd0863f1aac502847717a24a4c3f287b90db215ec5d4428f828a2e42050c0050d5a02840ce86ab0423084455f419d851e15fc0ce430ba3460c2c1e889af135a06f44cf430b95762af461b8f1a851f1ab40ce86a50afa00140a681a5036223641bc41b1800a06c447a8378836311ec2f086c9259625b20d2c87b0362210c5f2419d8d4a02840028993029a19cc408828e82b311ec2a040a1800a02840e581590cae02842cc86ad140e2adc2bf857913522e5418f81250cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x30945708a91080e0dac3ae871d0d9a15e461a8be3031628dc203895f0afe278c119819503e2058404c8b2f024e304a17fcbe301b200145708a91031628dc20383d706d61d6c1b083e908960bfc1f043e9831628dc203836b0eba1c7478e83e18a2a304a1ebc005052329bc62b41478b42051c148418b831603620d8c0db0c29062e0c58b7518ae06c43208eec836324740c58b75081606c41eb811f07fa10ac4c243d797c624740c58b75000a2b84205859d18ae06c45488285080e0f5c7db83e1165e35c472a8f2918b90f5e0028ae103162dd462b81b115220a142bf8515086a120c6bb8eec8317062c16dcbe30d5e06c4628418b87ae31840028ae1080e315c53786f70eaa1b2c54882db07d23174167818a87d30f5c63082db1e26001462b8a6f15c2101c5fd83db08ee021460942db800a2b842038c5714de1bdc3aa86cb0eb61f4c5488be3165e44c442482c918ba184c2ef85f083630b6c20a8be303622dd420b8419165e492c63042db97c60b6c20d8c2503622dd428a8bfb000a304c57080bd08ea103451b80c518ae120c1f48dc3049a112c6aa43e9984a101c96681d90eaa1b2c5b682c900e647ec13e843507d1106e16d800515c2195c2cc8d6f16ea145460980bd018a1c8451b83eb186a31140e3852502521dcc3e691390b26165c62e85a70b5e12ec99d8c60881b101c89387550d9604a40e38c4485b7247433e82da880f00240028ac485b714546098bfb03622dd462b8477000a2b8416d80c51996120c6f542db868228dc48e88290d4630d42d38d5f188906c6289868108121c84612895f0a3614545fd8c1308ea0f5c630882903621edc3d684e3012e0b6c18643f78cae166479443ed824a15fc4f143e98eb61d743e987b91b1217d21efc0e915090f667ad836f13290f4e0048a9e87a3002455343cf80120a4c56b8b2107822efa1e6c0e50ffd0f2e22984dd074641c404e43c98a0e037a1e3c54f200d0ef60028d36877731dc251911d0bfa43521dbc3270a0248ec34c8624873b2dec0ec43938eae0b2c1c94235824a08d4891439386ca18d475e4333903209f48c142e5971e2fcc5ff8acb14362d440e3878885c7241c03d4079920e01e214bc06b011a13dc937426b862e319a116c0ed05f218ec1198332823f09ac1168db70656047c1db839301260e1c010805b00ae083c8258d19267634f2116c3870042047c1db839320961844322869f1a79047e1db839304d6168c1c3801d0042017c028805b00ae13cc2888dbf056e0b048bb822d0e02047a116c05700b60074795839d1df20b8c757411f8b4613cc30785190a22024c20582e7062646b4107825b02fe0eec172811f1f32297c51a8d210459047e8d6820f04b605fc51a8581023e348452f822d845a0aa43538690845b39a48f591ef051a25341168627109a3b1414b8e62877733847f243b7870e007402d80570bba083c68083f723590ed600488dc8763002456243938152429a1c3c26b000a0a6a185c28506150e0621880ca86bf0a141a082cf12320d643ee87e70d961d241e583e88617001455542eb800a0f8216fd21f2426156427e849f08e10ab67cb90288557007457442a183ae3c9a146cf571c5e12c47aa426f971e286c4e38d9f159508b628084ff2241089e7e08e4909623efa106c3572325080696c897c83ab00bc00e829a833b435c27e90da801300140ce8009112e23bc1e78956833b00140ce41cfa4120c320dec531219e036c2bb41a5885234f20cec009037a06941bc819c82e30d5c0b841bd834a00245ee86a906f2316a0d8cbfb186a30947ea8c12834b00245a3419d8d4a2b7a0c9c6cb03171cac5b64189a44a184a0b6ca39025a309a041cc25025a28da004c0050106002440840d7838e2b6205dc1c70251029e0b388b68107035c05d8781010600240b680050312264c053845908f234dc35492931cee26e205dc0d706f2002400289930106062c0c4866b0bc205b405385211a6e1aa44dc92770f621b141af80ba82db035c2bc819d1f6e0674041800901ae00142cc86571ade064c0c48993031611640b68faf0f7e1f7c6d982851a6d067606b800901060de4002818b031206940b684590a4a00144c985af0bc2251c1a08d3682bf11e40af419394e23b2452140d7810600140048189033a19d469e8f1308b2001406b86af1de226e42f0898718421e2c3f281930fb23f3c2e641a58b062d2a0cec0090b11062e56b89d7079a2efa0c4c9e317c60f34570416d95b227641e68bca81af2f544ee83cd15b5029e4ea8bb1079a2b4a004c0090106029c482857d0a2a24844af80d7005a07cc49a891515ee126423b84472211029e041916b0013029c1bc80090afa029a004c0831246020c004887b000a11e448e8d37022e02ec2f0835f1fd902ee08b80bb102e08b208bd2cf177d02ee5ff88171875029e004800501060efc0b680bb014e34f478981451aea20f423c811707d623f42418d2901b2385461087dd0fca1b2c3dc818917aa2dac2248447087a0d041f49093059234b4186418988f21abc1dd8bca822f05141df8d751e26020c17381171de2046a0b6c0090b01057e24c866b1f9e4662090c3531aa5029e6b980098afe002204ac277061100261df80950af6002469e80a71e2619cc34f81cf1f2e048209ec3530852354a099c2df0069025600480951a7a) (q (ReplayFast.packedGroup 6 0x136c27485ad1e79059e2e481670bba42120b3c08709fa01ac0098fa30302026c11080e503ce2a140a8c3131dcd040e2a98559019a49cc80540cd8ab2033202ec1ab18dd0116002814a80270174009837321a9004e04d801311763a740818f3d0072038c2ee85d1210a436c0a890d902ce417402282d682cf078c1e541518026017402284a70afa15e41bb41038136004c02288bb1d3a06046c78d911e820b4408190b3007a17742e884e90936421486d90d9060a03a411084f9011a433486583150599042695c90da8207004c04d804505a2166c7a08d8f1b221a5202ed0d70136004c45d85dd0ba2421486d810921aa153c02e81a120161564081848280bb011441c8f3d0a9e017400985d121b617748428181161a2e0c272905d21b2078c2c789728213004c2ee90850ba2436c04d88bb1d3a03a40ce90d7030212c401f807b0da2484c16f8c772016154c08481a102ed01160228f3d0416004c2ce8d8f1b221a32022c04520ba07ec0098d8f1b22126a022c169210a059c74e803901c6011486a8097002616740ef85c90302070c40182150e4a1c8c20792351502027426d80130302153c2e88151090a436c0d0845b2016435c080847082d317740094167808a435404d816882a7437418d90cc808b01140718152808b004c0b3900b008a077c2e481810bba421410e885b040a43320b3c0130b3a077c2e481810136363c6c881090342481486d88bb1d3a17748428221048a1c94547884f1dd6059a0a9c2a51d39043642780e3192d041604d84db09ba321477390d880272664009915d210a162c0d0900b043a06d474e80e90b02154c08281810136363c6c891eb0a0a159c5b1821f21b64374866810d0a020c6c8b3905d045a33740a9422d8b4607ec34641539d3a03a435e8153045a3cf20f9c4db16c5041608280130b010416009809b02d204142414169836a014a082c553047a435c00992c72016040c8ae908482073a740c084ef1e7a139486c81f309ee1154071887709b60dc42528c89043a1b4424b921f0f0a1fc40b484c70206041433685e70c3a18021b8ce9d01c600e40c084ea847b017447b80138302026c009854f16c6147481490d721b60a948f5823d19f2156480581a10b1108f62bd883d0b55080e17c817883e71f1c42740138b3e136c29b8d910a9e07cc00985c51495004e86a82a51d3a06046c78d91210a03a400991eb0a0a1a3486e90cd063616242a98567043e0fac86d8501040615b482e91672015080e1b881fb07ea104a0f9c54f21aa0a9474e8537036615ec84280131f0a47aa009c0e9007e060403d86d10da6487c3c3884108fa435c22780130a0a07cc2a9856d0fe2402a0c0c181210a05fc2ee820304ad081617882f505f2432c08f90b2840706048428d8f1b2208f410182050d1908f60c09085047a0eec74e423d830242140bf823d054a177419dc2bf0676162a1ddcfa3030628d4805437388b615ca12ac45b148d06060bf809b04aa3a741b9900b030244d47d1437386e6095474e817f05862d7492990b31f463cf4866808701ca079c31d86dd105e4c8c86b90db033a437403582210f350dce12a8e9d02fe026c1b983ba878f026c1ddd26d240a436c7d1809b20ba0784706925321663cf407290cd0c761b7492f90d7033a01ac436831b21b90dce12a8e9d02fe026c89a4255845e05fc03a818d0aba3e8c084825506e50dde002814e86e701d41178373033a435c0c68fa30aba0424074817f02ee154c00283c721aa47ac01f8d1d18ed059e08483c721aa00e403a91eb0ada129c255927321b2059c82e81df07950dce84283731d39087e2b5837681c3079c649916881a7417492d900a819b06ac805409ba1ba03dc74e80f31e7a00e407c908501c2033410f90db01a647ac04d807b06e705fc2ae818d0ad20f8204dc0d321ae13fc866831b01ee3a7403280f31e7a021c07c908501c21b4404d87db04364172069c21f21b6033486a90cd063603dc74e806501e63cf401c80f9210a159c06984a721b213ec26e8f7320ba026c644421f819a433418d80f71d3a01940798f3d0072021c07c908501c21404110884d24a22a3c10f91eb059a034e07b80f901a605fc639855c843f3a74842884f02fe15740c68fa310a2154c2b683bb21ad026e3698a810da2433418d80f71d3a01940798f3d010e03e484280e106e6087c3ed90d3043a402c54991d703be026c1fd90ca86e713fc27d90d70f4e4362066c3d721ae13fc866831b01ee3a7403280f31e7a00e404380f9210a03840668373109a2a3c1668af102fe15741f0c8511f4508b60438e9d00ca1f6c3a5915f150200e486690b3045a0b321b9c0f9210a088417fcecb21b5033607c9085019a088410e90db04db15a480540cd87ae435c27f90cd063603dc74e806501e63cf401c808701f2421407080cd1b1e3644426915f0fb62a3c540874b059a2bc40bf855d05fe08b47d185650ade05cc859854f04da37441b9900687af433418d80f71d3a03cc79e8039010e03e484280e1060e1d9c2b690db0aba140411082cc85ff421474e855d031a27a47d142db865237a20f8c28503e217c2148ce2d0ded07c68c686f680fb0b2403e418b9bd2171a093c18302f103665c386e48133148c0968e6e81070b6c0c58a37000a2b8406c809907da020a04cc0050522247406c800505fe) (ReplayFast.packedGroup 6 0x460a9810921aa014c110802321b2004c7d18181009a01ec79e80e509ba16b40a886e10dba2a042d49235002203fc8b4806521ae402c74e850502ca017203dc0c702a604240298221004643640098fa3019a435c05b829700f648d406991ea819b031c0a9802321b2004c7d1805309f202340c0809b1b1e364408185530ada402c07e816880f7054c0098fa30212435402480530442008c86c8181016e0a5c9288a8f00f50136063804d02a6008c86c810921aa114c0098fa30092014c27c82210302041479e810d21ae02dc14b80ff24a22a3c95f84c508ea01ee03d91ff019a3a72086c02321b213e40098fa30302026c6c78d910206154c2b6816520161bf409f92bf0b9207cc262410588a613742d690710989040e255802100620414278868d03fa040a082cb63016a20b46e440ff82a6008c86c805309f20884046806b016e457a063c04d0046436408490d508a6014c0098fa3030241742c788470e1e1c5491a81a90746136c26e84751e7a108c74e83f324a60cc47b5900b03ba078c400404d80263e8c08490d50092014c01190d90302013482e80ff03c2163c0828130809b02dc0c080131f46008c86c80530442042486a804d0b92054479e80c720160fcc086415189ba0e42086c5c902a6008c86c805309f2088404681811d3a01941ef81df1525031e02685d70b92054c0098fa302124354024802321b2014c27c8221011a060404d8d8f01fa2ce40638dd903be3cf42a9855921ae12ac01880210207076c6b780b281a70fcc0818166816f03b4866404d82a6004c7d1810921aa012401190d900a613e4110808d03020134069810d02a202dc74e806524de2a3c91a807b23d614140b284ac816f02dc79e81530046436402984f9044202341f9922f20160bc403392472199054611b823917510436026810901a6288c0868241141104360c0810903f6054c01190d921aa004c7d1804900a613e4110808d24de1be409880fb03ad02de0a9810921aa008c86c805309f2088404680131f4603940f384dd03f602da069d0d5004643640098fa30302026c39b81d7040e007407d80b501a501360848013021a0134955863721a1013608490d5004643640c081510a22013479e84dd02ee06ac4e5404d9b1e3644026882d03fe1a320a8c1530212008c86c805309f202340098fa30302026c28e85a309e60fcc80580fd219a16042a98860820b155c42340cd80a6004c0818559019a0412084c15300a60544805810900263e8c07e802321b213e4046818102d3218486641098aa615640844151a63a043674e80e900263e8c01d802321b2014c27c8221011a06040a982cc82130c1c86b40d39e7a031e26e8320816f4ba48af4053816e436c01190d91b82435c22a84f700d602340098fa30136363c6c885070ba2147426d805323d6034c86690dd01da0c6c8af83e7257e2a0491584c70b5a18148f38f3d009a12bc1828805016602a489b90d280a7436c28385d10136147426d802321b2370486b845509ee004c7d184ed09de3cf40f385ad0dba1e1426380c7042a014a063c0231b1e3644346820b23ce017c1808386816f436c05b85d1018d034e10d821d01a5031e0a285c0816f370486b802321b2004c7d185530ad247fc0ce900a8047008c0b481088047031c79e8023210a004c7d181e7040a43540248181016e136c0a88e9d23d604320b4c023210a08840638f3d00263e8c28180e50302026c25385530ada059480586fd01c22a042e481690a3907ee0c0806700ca20dc80581ab1d39031e27480c6833b45d48b44105878e402a063c023210a1e9c05b402380463cf428184e90b6d008e10280130046031c0dd85030bba090c2db40c78046154c04b808700263e8c0c0809b1d3a038c08281e520ba031c28485670ada34bc86d900b062603f41158dd90a024372063ce9d0aa6081486a80131f46060486b91eb05c61b44909921f18ee031c0ce907d04d9041674e80e300263e8c10290d5009206042ee81fb23d6041408641fb8046004c7d1820521aa0124405856709b6436c04e8d0d02c9008e10281190046129c8f54023802608147d1802320ba079408c8e9d21aa01240c0810d09b607ea08cc5dd03761622011c08700263e8c0c08023201603f408c90db04563abc18984a721ae06742ac8dd9045b039c866411188e21564382879318ed008e0888022843f10447944215835605da0b2c0131f4606042a9856d02ca402a105ce9d2166060413290cc840b1e9c28184e5016e16dc84241fb8a0616da0bbc0131f46079c0728181201608740bb84db0b5a0e44371872716d105de8058177043a004c7d1818103f6435426e83910b92078a0fdc55320160c1c86b91ed2395078e04d8b63205247320bbc21d00263e8c0f380e50302026c8b480e10dfa48d42e48a810e4a16b426d9029079a436a0a8c0131f4613a40b48f3d0dc21b8c540808701ca48d4393817720ba054441784a72016154c8b4417781ca004c7d181e70302086c5b4880282a3004c7d181511d96154c2b48167a2d2402a0a8d0d700d6026c86d819d044205448af40b7a1ae140c04d8d8f1b2205dc74e91ed0a3a436c0b38f3d009a02dc062833082ef004c7d180e902ee1b5c39381e303be079c8f18f3c83c7140c04d851d030217242e882450442436a0bbc01315e23e8a0b4c0131f46))) (q (ReplayFast.packedGroup 6 0x29fc4ff4095801222fa022c3eb1be205cc02240358bda02fc04a402581aa0d5c1aa834b003a14ac01280c1006a15ec05792ab0ada0d4c1f58121056e0ecc69a8f6d0619048611a8270815f15ec057801d06a6030415a40af86960d5c3268ccb029500d62cf9119015e15ec22b80350296118c76f4025804a04ec060c2c10cea14ac012857906a6193400e83eb0cae048418440258af603540608357069602bc22b814b004a254a09dc57b01aa15e41ab83530ca2193400e867507d614ac32b8f630276494c13889711d42433a09dc30d0243321493840d58cae19341f5871a815f0fac29580af0462016c18840c18af21934665857b04ad0076105801c80bf195c947401d803a194402f80210a5608c429a40618cfe332a012c3570049017e00e835506ae017c32880c080bf00741aa835707d6017c1878035116e15e4002852b255615ec06a83eb06aa0d5c18780350ca201841f58fc307560e847f440d580120d4c05080d507d60d5c1aa830f006a194433a85670ad206f41f5867500121a7c12b804f073e0c44087d2530c51017e00e865121ea0074328835506ae017c0908579021e08b42bd856706760d543288357006a433c285865100120bc42e1814503c60b0413d80f7056e00443a8894d051a098c113412187d614ac2d092ab042e3a641818616821f007408783a90af219d43508d3c821f00741aa8357006a194433a852b0aee0186231861080bf00741ab83530cfe332c0ed401d8cfe0fac29588350bd617a4105857900c204ec8568403027a0b84090810f003a00d40d88958803b007402f92ab03ad04ee030820b0cfe20d41f5813b0b4247e40b882950bd217ac7b1803482770fac32b8f2880c3082c33a83eb0a56195c1878061027605c410d852b2556018c8fc40618af6082c2bc867f106a00141f5852b046208b4955833b00c6018411ad253062101861f5830f0cea154c03080a5061217a417882dd0c1e0284041804f001232bc5bb8235057618a4137423580120e1493c823505ca39ec2589080846b08d411c908321160e348444239846e425484b8b15102508de075831722fe09aa11ace7d1d0a3a343c88e86845b0fac32b821b8a963ca210ac035195a052a06acbf301aa2b2c5a88bf7046a286a105c3eb0cae2f6a0d8c20b05c206c2105c43301ba170a103c9df0d4a013e2a3804e840b34a437b810483ff440c88a843f213907f66718ce50d1907ee29f82d9187502ce05983eb061107de25584ad00660ac20f9c68519960afa00ac015165107860048430825304a40f081d883cb3cb469341479e92051a0f1c83d1e26037a0e5c9a30d5a267a0d7c1191ca506a63ef8389119e17da0cec0090525064e004899c830300243484177839638520b4c0091065059e0048cf480f703e403d409d8cbe02720b2c00906f9003658f800c82bb00247c440518012202200fc051003d054e0ae858a807b00f416641518ce60aca09fc4110fa904c60968523038e328c7908c02825f0ab434e411987d61a7c0138ef0822b00241544111850a178c1a082cf0dee24f41ac875b0eaa01241b087d70d961d3485e860b0c1a2db407381e509ba0c9c27d822525010436167800903b2064c3aa4109a3b242aa082cc2f16d5040e54381c512e9017602e8a4c8003136c00040ff809a0dba072c9831321034e4978b65184103362cd8d6e813319bc04c40c79c96368205cca39145a12fc50f40b7822a2792051c3c116650276332866b1875026e52d8a99083229c202ec30b1655014e0bf804d800a0ed2023c055021607e40a540418066008414d40238f2e45f442440138b361674050401180223a74020802321b202340098fa30302011c2a9804d21b613e42b6900b01fa08ac0a980b6809b011c2b38040808f01042568505008100460208011210a004c2ee81bb0e5e202c2c58457023101060089085146a435c00890850136402c02980410ab2436c0dd88848083014c02680131f46008c86c90d70022421402e86fd257e2a0445e804721b6163c82e80a303be07d479e8041045a0272051c011210a06bc0eb4047a1ae008c86c84552016013402e86fd23be2a0402980131f4603f40358011210a02340c08d8f1b220b0c85980470d6a02e40ef812f04fe028c45c8f3c81730044842809b190101be1fd907680bb008c86c90d72016013422a84f700a6004c7d180fd00d602340c092f508e220046cc838521b6417486982c32166011c02e84c70f3e1ae41308dbb219501760118d8f0c0a479c1518d3f07f61a6c05c405380ba014c0098fa31d3a013480580fd0046436486b845509ee0044842808d0302177486e806f21b608ac23886fd0e0a4afc3c984c7094a187405bcdd901d64332037c011210a060404d8d8f1b2201ec27784ed0d1a054c79e80e322ce41740fb825880bb402c86b85530ab20bfa029c0131f463a7480580fd0046436486b84f7002242140c0805d21a901360098fa3201603f401190d921ae13dc00890850302013486a84dd1e7a014c74e805da3d6044486d85070baa124c0248c770f1e1e4c8b986db00de41f2029c01123ba4212026d00b09b6435c008908500a63cf402e804c80f71754814405d81c6004c7d180fd0046436427b8011210a02340c0809b0bba40a40f190db0456054c6ec4053802242146c78d91117220e2026c72f1d39) (q (ReplayFast.packedGroup 6 0x4c0c58017038a018c208807306da0b74176887a83172eac5c08bad176205d601a88190fbe308428a8b9282e700141e9413f976200145d58a6315720f4c2348e9b103200d2086c087021904ae7978b30806f0ab4351403580121a9435686ab02562f5c0028f131a5205cc41e8bcf006e29a40108d73006a061413e813f1c5105ce355812b00121ab40b98bb6825700240e885790d5a20a400486a50cf62ecc0028d37025615f44dd412b825618b20b9c6610cf504460fa8d22810f021c0884171810e4c520b4c08707bd00f6043803c82bb021c1c54007810e001a0a5c0870599051e04386be827b021c430413b810e376209bc0870d69048604386b08227021c378410f810e1c32085c08722bd0406043926e81bb021c35c40d9810e201a06bcc1514ee0b3c5ac40d59c7e070404440cb8b76062a060c92d024a15fc04440bf97be3e845d940b7850a395a05ac6ad178902be3578104814f04ac1c940a5814a0bdc17c8da8814b35a417a8d6c812b195c2c3408d805211e41e9408b995e03dc99b408993721abc4ee8515000a0394045899b067e02244bb86a913ce1abc4ee89d9012a023479f88290d3a072c13487c113ad025635489e7139e0014072808b13360cfc4f089d90cb619c44eb80830a4a2bd44e3408d8d52279c35789dd19521abc4ee88591191022e35789dd0d52279c42c837881130224357851513b902260028089040225f44f089d901ca05744e7808b13ca02341cb81ca811b1bdc5129162811702244be86af13ba278435489e713b20014072882913ae149404580ad133627d4041408b8d52279c4e78005011208044f086570c7218f44ea869d0c26184423d929d023e35da044c6a913ce19f435789dd10b2332c06286390c7a1454044869f0d3a146c1a683c8811327844ea89cf08f602dc75084831bf5021e04a86ad014a0254044808d015e217447680051116029c00b88a506de19fc468808710de332c46b8ec311c1021e043808b0e9a0f5480440a7812a02fc05381410195029e002888b11da02bc42e8089011a23ec0538cf310de1fe405a8ccb0f9a235c6a288e0814b030405240cb81960252057c0af1bca145447340cb8d56239a060c09500120f1445240af815e029205fc6a5121102be04a81df11da071400480a104fa0224045893d0d4a22cc7db8908814b00144454095920602fc49f8903014a21a40448087015e1f3c38f81ed0466215c2bf89291ace0252052c089011a03042ce80cb0e86468c36587d1014a24fc4628d45081624a432b8f2912aa33cc4b040cb81962204043808b12aa1d3404a40cb81aa247c0468087127e032c3e587ad12aa138423b891281ab035434080c1010e022c0588955127e032c3e587d719e625841708cb10189035646280a50ee61f3449f80cb818202be044808d1a8a02ba060c903017f1abc4a740b98d02030c6a49144816b0234043808b0d02206c05c8cb3016a331205cc81b25161a04058929100de0bbc06580dd09a902d668a91bc815f165c49485250af224ca053c08701161d02052c7fb012b001444e405b8092071400b867f00b6017e027836f0d5a1aac6b9817705fa2c1a02dcccb1e5d016641e8ce109a6030c16d405580923cba027c0050d560452022c2850089012669e86ab006f00146948285022a012400a833f253200da024c0051a520a1408a86ad1f6e04141a08374808b11a440c8034806f1aac3568bd0806b002433d85430c56465a015c681070100a61e8816915b900867d9801b003a007c32b83ac803f006c1f58be10186006e00e80171f6615ec2bc8671003a0fac29582eb04ae006c846802103ae042c5b8801f1c7e0b0c11a402187d6195c014401b8af2013c12b801d05d6013433880050a56413c010802b1f1e08c400d8b71003e427c05c8125008900ae02d8055004b0fac188401b8042006c2bc804f04ae0074175804d0ce214ac1188b71213e3cfc05c8b77014a1d42010c579009e095c00e82eb009a19c4002867d07d614ac32b8021004a194479d802b1cea0d6c0538b71003e427c05c81750eee1d42015c0050af200741758025009e013412b904f1f1e00ac9298035008a04941348036808b035c55940378cfa00741f590990652292c05a403585d625dc71f811302e900ae3a88e188043095c026802d011e00843a8886a804b195c2958de10af2007433880050cfa0fac01280298b3e4c1a012c04f04ae0bac02683eb16e2427c28b80b90a5a0f9401a875108ca043a010c02b0052085200fc2eb009a095c00b80b7009e427a00ec01d0af200da00ec57b0042009400e86750a56195c00f8835017e04dc2338579008a00141f282c304ae19d400482f1056e0ee4008856900921a7410340498c52426c7408f8f212201243d040458582008200fc675058219f43408009003e1bba010c57b07d60094022801d0a560c2418880210d06154402c8046804319d42958657106a09dc2f6802108be22dc9558e22808b01141f5805e808b01141f582350a9e00741c285530dce1bec36f804b00ce0254227831124ae206c35d923302021bf435a825f04c21ba466886ea812b025453d8046812b19d429585772302011e05e80ca808b153c0b980450ada15a41f58235012a47c41d3814705e20c440cd80471996206c37f870b0dd2476c06586b30dda1b9406c84fd0646) (ReplayFast.packedGroup 6 0x33a2035cd5504421a1c34486570cb206b42c385530b6a1a646f5819f074a033c0818ce88077297c00180430c72195c31f803b1a3607440a9811b1c1500ee0ff8d5d030e08746e78e1b063603ac52f803b1bfe00fc258814b1c1613ec3d38e128077373c18d8657090613942778e130292331a001c03b00d6353c6f180030086195c52f81270a2a144c2418ddb096220746ee412794be08846de80eb00ca1a1c344865704ce16040d0856d25ba07f46ee84b11bb6120c27284db033a3bc46ef85ad0626404c36e406b946a000a01dc6570086000c0358127090628d46e18dff009a3554110844500760684674403b8cb200a402980090cae00ec26181df042d049e001806b009a1a1c34486570cb214540938dcf1b864b1c15584e509de069c6e5821900a2075c2c78d2a824f000c02681a10086000c035800925a23bc4093803b120e13bc67441278626014c223893a80d7023452f400394be000c046806b072a010c001803f0366195c6848dbd0456379c18d8501024e05fc9438166824f36f4075814a800701ac1ca80430d0e1a2432b80031a1236f46ed90b708b6120c7598cb9148e136c6b881fd05f2049a001c04300d60e540d98553037a370c07580531a1e08ac701831b0a0204ec001814a837b01ac8a783948367297c32b8dcf1bc6014c0d984db011a37fc85b845b1d66331c1018d80811b196432b808c8367378c32b8483037901ae021806b1f0a06cc70541bd837a37fa0d9c65714be160408dc4b10a2a120c6ff406b82363424021865700d606cc52f8581096214542418d0e823701ac2ac811b0367195c2c086570cb2145452f819309660f4a08dcf851bb901ae021806b0cae1602035c6570a2a120c52f85130cb20f3c6ed84b1095a3772021cc990236010c63686570b0214542418c8d036632442ac806b037a321a0d9c6570b02144c25640438236326432b8395091e297c02185150afa120c0268c8d190e050c52280351ef212da021ca5f0a0a154c636822b0cae19642c5817f0436321c0e08c750366209c63484db20fa1bf45408043011a3232021cc830cae42dc22d8eb318ca010c63c41c1990e297c64186570cb208bc22281c1002600a423c82551919086e0bf822b00ce320c0ff81b718ea31a483e9235193a085628080068237326432b82150436161c2a9856d0b1601ae64884fd00d6320c32b85150bba120c63a8c8d0442114464e800724a2129415d811a843706b410acc87009a002434386890cae19640d081a718d24bf401482151b8a084c10bc1c52631085632c80290cae0f4c97e8c69009a1a1c344857d14be013c23c9319191a4b9c10c420b8012321a103c2210491080632b92e3184502960528cb519560bcc65841ff8cae17748b641e38cae162c2c385d10729074632b81ad0ada161a071c0eb01c632d20dec6570cb200a41e9847b032506766ed84ef197106160c289d282cf342464381871a9d052627d8626823731f464885fd193903461ec8dd681470024051408581a2021469c80d1010a05240318017006a20643ef8166810b017c068808502350416002867d0d3e0bb434e834d065618f430a8c8505a608ec7a8408580be034400281051e2602120a4c0d11d8d046e0e28ec6820b028413e803510321d5c0048d291c5218c46b9405f81a2017c068813f000a00d440c876d033a3c4c34f8fb7082a052454b811b059234a43558b6d0209067601a88190fbe03446b98d391d8e059e9108998829303440a2cf2f00923b1a068c145027e034401a881f0fae059c35681490a2a3b7498788b511de21c4469916311c5059e2088f6306f1041e0e28106828b051401a88190fbe052428a80a104fa3e346d9930c82930514789813f0631051609f80d1802e1a7c65490510d3a249c28a888f01a237a209fc167027e00147bd813f02ce00140a481e30ce2196c0a28f671fbe034c0ce8d8c82cf001409f8add027e00140a48acd0ce22b5c04181e301a62b2a0a4c515125504fe4958515037a07fc0f1892b0ce619c431c81491d46028413e813e829306f40f186730ce21ab409f81450292059c5cd8bb91faa1ee441081d082930a140a48a650d9229b209fc6ad040204fc57f8b030e522c2a09fc6ad078a0cfc72092990eba2e741a4813e84032e6c5e28b091c821d743dc8825028906f649585150ce207fc3228611094e19cc3098713037a3b3404181e3028a050c241849921ca462489485f90f6239b410080d3162d05863de8761067e3c7c0b0839b0bf6157a0dec6711d9a020c0f180050ce6196c5908c33067e178436287dd1ce606f4603420196563fbc61941ff9256145433980170ce2078c00281ff15ae2b746938ed5159507fe339801703c619c40ff911f16422cac76a8b1283ff19cc00b8083036219c476681e31cda1ec40a1853a83db0b040e041e392560014339867100c6020c60d8ad318322c6461185e11e3e1f745f78c210a2a301202fc05f168d076e0d88082839719146ad41bd9d9a30645908c2d18660cfc73686f323861d543d887cd08de14f408e812d145224441e7900914f906c62f085e718b1066e07e813c831739ac37b8aea82eb242c0ff84390876425209dc22b027505ce10888fc827f2eec356808280c71ab4009cd73175a2eac0b98bb1000a2ae45c0801325320cfc0ba8b00802704fc5d88bab04fa)))) (q (q (ReplayFast.packedGroup 6 0x1eec0ca871f03d6088c0e9870f246a1e8c919403f807a30fc01d803d000a014c0bf81631836053c7e9847913e63efc5b38587018e0baa01ec0851b4100ee3bf8a0c803f007c729403980060332018cfb7020e003e0028385038a2d1c1c286ad038a001c508800f17722b047da801300620f0c18f4031870a071400386631045003e1c281c50d5a1aac0a68bce800f001401440038006001c16182c50356013404a82bd1bce00442b6803d0bfa3772003c039000e000c34386410d12195c52f82c30ba2141c15291ed03c6160401d817f03760af40408f9b001e122401884e90432010401f8d71011a35da020c507000603dc31c86410d123384487810509b100c652f8657091201042a98003057a1a1c8e480f7058618f431c86890c22005c018821300e20f240548313008646b412e80fb1b6202346f38d091bbe1a5c6a740438862010a018c63d0c22005c34384f30a0e000c07b922f016600c46f48043165a04ca021cf5b01a202346f5403199c20cac2de400f800603dc52f80750d0e18f432086890cb218fc0648017010600c4236846f001e12e410c87950fbe1d5c69e929319c2243c0148add04023752018c0c9006200cc34386410d1213a4188821905420a9c0528b30807300e4003c003000e02540458394800f000c16182bd058a05fc0408043000e35b46b88d8519f636046b28cd7063645841c7822b0a02012c6a14043836a000a003c0030376000c0408043001e05fc15e82c514be18e434e86590082015c0ef8007076202340c08e031b2e343c6ff8ce91aaa188418d838f0456012e0768170800f010434386891bce34246f18ddb03fa00446a7831b00ce08ac280804b01fa097c0768007021604dc37c8a5880af000c31c869d1b560cc2021c00305860af416286390d3a1a1c344865722c2086401f848311ee14541ca8580807f1a241888a5f008200fc65e808d197101066e1808d1b7900fe01f831b25da369201fc2f9183a0004527403d800601349298d711b7a00444748cb88077000c0df8266801f195c973400394be003c01e8c8d000602346434003801e000c32b803b192217442c0856918da327427f8c830636162c0bf855303fe06dc63a819b18d100f600780030cae0aac01e8c6d0ad248140be81ad041500f632b848309de003c0ab86570906136c01d8c91190618f4344865918ca039c64e851509ca078c18d84ff0b023254308817f183a154c63c91671d660b0402082b718e200cc643830d18fa01bc67f8324801f003c01dc0030073195c2b385d10b01003e52f80030cae003c01c81550ba208fa01cc6570906000c6e18df900f617448148d550b02162c0798e030aa615a40bf8cbd063613fc6878039039a04f46ed80fd036e33a2007ca5f0006195c26d803b001e12c46e385d10b02383c2b4831b1a2600f46bd8c1d198213a40468e071bba13ec0ff80d91aad00f6258808d05823772007c6570006370c6fc85d101d616042c58e030aa615a40bf831b09fe343c8b38d331a1e370c701831b09b6000c0078d7701b230746aa81111979003e6878dc31c060c6c0bf80eb0a32000c28386570cb200f465e8057001e0bc4058833710e61d3c6748a8f013d003e02b800f246207e40f6403d9b86380c18d84db0d0e19043448659012e05e431384f305e208a406d81d51bd6243c8d6403b89b6000c32b86590076371c2e884ef0b1633040bf817905e20be435b8d7a8077145427780e309ca146400185070cae1a1c8e482ab0b1605fc2c085690aa619043448659007a338448785bd065a46b418990370076348c98984f7120e01e40a586d11976335490990e2807b452c001403b9b96385c68b8d3b063613fc8b340038cae00ec001863f0c72120c28a914f02a500ee00181ff0076297c02186570cb201ac25880e10a2600fc6ab8d4b03a203ac67b8d6104560c6c28082c11a8600f40bf818322ee341c669403f94be12c432b851502aa040428985c903fe1964074803f02fe063416080a103be091c03281d122ee341c66640658d0e1a2468980cf1bdd00fe1108a5f0cae05542e484b1077e019432c803f1c1e344c18d8501035a05a4072818f030903a652f84b10cae14540aa8101044203a428d85c900ca055c0c3803f1c1e078c18d8501036e00f40b48ceb1af6077c0f38e33198100fe01f81030a0213e43d38e16820708840ae810306360aec6d24103844203a40a54101844203a42e480651b8e07446e98d050a02061c080810f0e4e1ab41034101a5da0aec6c540e18086000c01d81ff0c72195c31f81530b02162c0e8855302fe06dc07080651a9633dc66980eb045641f46b092350636140408040e18006195c2c581b702fe010c01d806b007e03a411080e119be33c418d85010295038601d82210cae162c0bf85810aa6000c31f863902a60744021806515e21b44547921f20fa341410a8d1e80d707fc31c86570c7e370c6aa80eb00d614540a985810b1607442a9817f036e343c95e8ce880d707fc6aa82211b8603ac31c86570c7e01ac0a985810b1607445b1855302fe06dc68780f319d232f42e580e080d71724035810309f21e9c6fd410383fe35542e4806b1c06074468781870442370c075831b007a0b046bb406b83fe35541108dc301d601946fc84fd1c06001c18d923502261e940358d0f03c615640c381b720fa) (q (ReplayFast.packedGroup 6 0x169401d4017805200b4004804f00a2005a016c049005a00c405085a1005210440358ccb1d42011a018c27d00aa00a4024806104fa00c40e2803510321f7c02185f680ab001400b803510321f7c3ab80be806300b435683990d5a01240168029000a2adc7d9803100aa2cea018c0291f6600c202ac02d038a02841998034809300a4024801700b6014600181c4809300d440c82cb14be0144000402d86de00d440c802d009209f421b40519d76018a024c51506de00a410888fd1a8100b600283ae805300a40168c4b000a0204008800908d2218c016c05101021f7c00280850b4201a402a808f005a14546e6804908de465443f406980220de40a240558022002404081450d5a01545308469156d01460a285150cfe01a4008800901020144054886308d2312a054c67300f1020640c80a880ab01443f98055000a02142bf8579009a000400783ef0a4a02045578a3f1586458c2f08d270992022c54d408180a211a45288a6d0682409a02ac75700a20d3c3528c4b02ca3e045a6402980aa03142cd8051000a104c04080c7050a00a462540c7818a166c0288005082600a469b4081818a01440028413038a00d440c87570fbe00242f8863306c6020469b40c580a2001420981c5006a20643ab87df0012028413e8f2d018a17c42fb863308f60d8c69383f700c503160e28009014209f401a88190eae1f7c2f8863306c63f7a028c05500a2102c2ce806b072d01460188c4b038a01440268035103211a41de40bf884e0792028c051028a1ab42bf801280a3051402886a50a6e02143568a7302ca05140e28035103211a469b81a91afe1a9405f40b18b3a0112015c67d00e1008e1ae83b50012001c015840b004606040588b4b161e0d043348a5f076215fc1e985e11b4e15f41e740b186ba012e354818080470d741da857f07a6001c2be813f00460f3a015c02b00a2001a015c35d00120ed42bf83d3049a167400380b11eb610c452f84790076012c0158d9d1bd902c61ae857f07a615f409f83cf06ba008e52f815f0761001e5ee8e5f01620314044800515ba008c519812517ba08cc003800122463edc5b740b1818a02240028add004628cc5ee8b2b01620ae461940b197ba1abc4148c4e8047008c0588b6e804719f45a38071168e14545458b47000a2b741a083e317ba255c011867319921e040458f13026a32a42d38fe118b2094c078824f0272423c3e784430eea42aa011cb2b004620a4619402397ba105c54583e3018a02240028add00461e5c62c876300f21db43228188818b2d1c0038001019228cc2bf813f018a2dbc0638b551655031e0648a33000a2b7400080070afe031c6118523028605ea064c57f016204fc063867d195201c40a1848300f203c412e825309aa43fa063c515168d03160028add184602d609f8130816704b460140b180ae2d1a056c0391a7902a601a8010814f0a141b540a58a46471a007cbbf014a003c4d686ab0afe2eda052c0a5177d003e5dc800f000a2aea007cbbf26062efc0078053014e005c5de80350bc620643ef87f308d246547968a6508de09f42f280431729029e5df800f00a619fc038805107de29941bd8b3e814b02146c9400f82fe013450586a51782001455d800f006204945818b3f12ca00d2001c0031d45027e001821e812b000c169408d80060832045c00301590206001873880f7000c0ad407980063c1a03ac003063901c600180c480df000c89d406b80063ca2033c0032289019600188b880bf000c8ad4057800642ba025c003148101160018d6e807f000c139403b80061a32014c003260d00463568a5f00220004014808500263aec3dc88210d4a05941478b108053001452f80110006016c2bc8f8b038a005c751857f009a03fc33d88190fbe1d5c01d8477005100ee57f8ab720122982014d293158629b48048b0a80233b1c3568b09000a2b0401480110af215fc0008bb913662f64292866302c23b82008c08510f1000601d80b5007600440008da100be3ecc002803f0096299c55e804516090046008816f0075004600180011b4200ec02f85a1070a005c794840b1f6600fc0c8805706de016c783857f0c8a0bac3098713023e004443386ad0002368401d805f1f6600145b08a6680af02d401d404b8d5a00ee79b80031b4219f401d80c5000100ee79b800515b2012c5b38c3f15060a1401d8c0b120211dc01f83da80a3000c776404b800600047768c3e808711dc52f404180063ae201dc5151e6d000601d800515b200ec7e98001010630fc516803f0afe15f40208c1b14be30b414289f301a62a0c5b380391815010601d8a2d007e00047e9857f1836297c0968366807f00140284001800200ec044403d88f2297a01dc03d1fa615fc00086ad135d000652f800300a63f4c01d803f0b3201040928001187e010c0258c0b1ade2d9c0ec875b0fa63084041404b8a2a3f4a021c001187e00ec020812500a62a0c142836b0eb61f4c6d98082800302d47e981a3007601040928053038a00d4556881910421f7c38c875708d221f43668123068609f414480010142010c1198b410072299a021c19703320654021847301b9010e370870f0fd207a411181d280830014020403f800a00fc020cabd0d5a2b6201fc03d007e11bc0bf803b000a058c0298bcb183608cc71d80a701ea1b6419f83450e0e) (ReplayFast.packedGroup 6 0xc00885e300620004002867d00e214540628193017e02a401385b90182022c09f80c70262026402a8023110d022e0008515006219f403880a9017e00140c980c50b32011402a892d024a024a013c67d00e2145401880a9017e00140c980c50002022c20a802700aa071c49680b3024a031c049c57f0111022e28a8031017e001c00180110bc600043508c9b188604fc06088870b32024a001c515000e022c0a080830bc2000c00288290062000406280c1018602fc05488870a4a015419f902d038e105c8e7408b905200c40008007000a035428a80c50182022c9168525110e0a14041857f25ca02243aa8f2481ab145441481070062001c00280c50182022c9168887050a19bc19f8c5f0105032e31a8525019e406c0164031815e00c400840af8002020c25f80af000d00c626d80070196035401840cb9052136c077813f0d3a223c28d80ca81df136c33e872101de1a7434f8d0300f103be00380d58c8a184404184bb015f212c52f4031818605041768ca90061029607f87208127149400280c50cfa40b4782876f245a332c02280a918fe0152012c021105200940108a5f0af221ec2be8089009a41041de406f928a0332036c5f50f7618cc71a40258042297c012867f105202bc08883eb0af2000c037887b1bee000408083bd025a43a43db803980da020a012c01104fa008452f8829015e04441f5800106120c4416480970072145408140219a7a0014694802104fa0a14095867d07d600ec338869d0b9e0092010c021014a03543d5405f8fc236ca010cd3d0ce2020c6d987e70ebe1a7c0088d3d004200040028d2914be10a400b805f1c62024c07781250af60222077c0051a520da41b5833f022a0236357808c814b34f433880211e7e000441e8a5f20a2338434e8383018616f40bb888f0256209c079808308ee0fc41fd90551b6601ac71887e50b42083c3dc80a51ae500860008d3d000a34a4338801b00420044670869d082a169c06a876f0f9202ec5b68e310592185430984bb02d6177c6528693228e2dfc6b940d58fc202f66d980828043006c0108082803f019c00f40219a7a00146948341000219c452f8db30fba1f948f286cb0f72045408486af1d7604ac0108012815f0a141de40778f6a1dbc0844065873a1104148401f803605dc69e80051a523ecc09f8d73003e1a7434f8083000e223c20a82c9099647545b6401f9a7a3ecc6b9800102ee00447e48a5e803702bc066401780ca1a042048027002e02f400f801101aa006c52581770612102400084bf0d02292c0028fb3000e09f403b833d0086246469487dd06b2468c08a912d079d01de2048efd061a03bc03b401f804e02f400f8d3c817b102400b8309017a005c013840904fa001c0bb830d0216025c90340d5804e34f205ec68100ce001c52f802708123d8c05e80111a7a011449581ae817b000401380939db235ca00bc0170656024c778401785c2004400385e314be0b240138409000205dc8ab847700721fd404b87e1002d00e62f184bf22ae11dc24640278812015c01c80270a363bf203bd1790cee2a4c16080d4804f015c2048045004e0fe44c240658bba01dc032811f04ae0f7419c406588223d8c05e824b00ee06e4126811f00ca19f4099406580021044904858d039e45348fd84d309aa07d43f18064817b03e412d80bd00e1047e08f81a500ee049c08f812305d5049e08f91b28247092c09140778bba03e412c8077024734f42088f6308563ecc4958b7680ef177407c825908223d8c0918077024e04ce7d9806512560c341958b76824f048c03b85dd01f2096420881cf041200ea091c5dd01f2096409192090b1a47ec41341239f662a5c495898c823f176402240778d0219f40f086ee802f01dc1884011802e358a003c011000d046e00881b081af004406b40d580220352044c0110111045e00881fa80bb004402e409b8022026a041c0110105044e0088ae482230044527410f8022045a085c0110b29041e0088ecc820700446fa41018022055207fc0110e1103f60088f5a81f7004498c40f78022226a07ac011107503c6008916481db004444f40eb80222262074c0111159039600888fe81c7004448240e1802225aa06dc01112cd03660088b2081a700445af40d1802230c2067c01115ad03360088b4a819300445ea40c780223012062c011159903060088c06817f00445d040b58022246a054c011143d028e0088ac681430044559408f80222aaa046c011161d02160088b18810300445444069802229c2031c011110501860088bea80b7004461d405580222d62028c01115f5013e00888c68093004457340358022285a016c01114f900ae0088a42802f004400b8be6804719cc21483530cfa498c39b808d03ad005e0028d270056008c7db8011000a349c015801714722ccc0168c2702da490c3ae87b90f8a0002016cd39002200146938b330056008c2bc8599000230e42928045000e2a540ed8f04805700440514023802200146938b79002e28e43578c53000203040088001000a349c00b8a39016a309a00bcd390022005c28a8c14802f004400b8b79000a349c011802b152a001c14286f70eb61f4c4b78082802f34e42ce804500bd004600880170ce600d478983190059011e2728610802f005c43c4035802e4c32018c2dd09a500b600b8ec68053))) (q (ReplayFast.packedGroup 6 0x2a018c0bd000d00be066834100d20a1414583628053000c03740278006474c0038285006100960028049014610640504023800600840418027021d0076009801d0099007e2bf80138026008c00280031a6e21ec354802903021ec43dd80070d961d7c0128945002e00b4088801f014d009600580070042000c0879285224e076437b80891bee047413e8285022201cc03e81dc8027008c0028003002601840518025019a008408785210cce001c01487b12356178404140298042000c8c4810e804b004c00180170042003c2908069000a028c0118007005a0a1407d8e2500da1502011c003004621ea00cc2dd065d005e000803b038600dc0088017000e102434080290dea0b2405681030bc6455c00580250ff21c8407a8018805300ec0e18007006e00440148033005e02b401080f510f6040c0ac91a5227100ce2048681006500be07d86a9005d00ee00b840908020b241ff833d24ca001c01b80110bc61a040058025015a1c8408b80f5020612fc49c4037802e00a447940338e42002a018c005009100be00f8d82805b015c005402b87ba0222014c0b10015008e01e8006803f01240968e94803b15fc0054015800634da006c57f0099002e69e8003803a000c0028083002a002c0068007001234a409586af050a39c4102401b80aa031400d922c801b005400680030cfa007a00ac00d0006010431b813f002a005c05c800700021a8400885a71ae61b3c0bb4015801a000c31b8041010600740028fb7000e178400a80231ae5005600a80c4804711ec26587e5004a1abc3dc8c2a803b00340018005014600740208637017e004c0118069000e0a14802800080470034001801d0c6e04fc011401d801a000c33e801f0016002406680050146020c0348007003717840f84015a45a02dc443400d802a000c041801d001610ac000801b000a001c00685e114be34a4012802d1de205dc23b80070bc217cc3f287af02ee38c46a8812a801b007400d800520a2003200ac6a30042005401485a700020efc00d8005003a000c0418011000e046c0658a5f1a5200b479691e50fba0cfc3de91b101b100a600188a2802b000c01580290002006c002801d0016000c34f86490ce2101499e8f5101063534174811b005e15d40188425002900c652f8d29005b001c02e8285067e0204465802c805300a4001802b8d3e338442a4029803a002c0eb835b0122000c03d8f511f2e0f2200ec01d003619cc0048003249610a400280110056001a00ec01b1e2619cc00190511f6e1a7413c850b01be00847cb401b803600c478990511de2007400d80311e2600a434e905100063e5c5bb401d8062000c33e801c8063006c01490510006002c0228e5302320162014c6730396002a00dc0030cfa006c33986711256002c00b84091496000c01b401b8036002c011c0170d3d006e01480050006008c00480070022006c13e81728053000c33e812f003b00741f580288037006c5108d288057006c095803b1a5100860128006801b020c008800700c603b40718e5b01d1002e015800d0022002c03a80790c8a184c30880210066412a010c00305ce1d1c7a886a2801700ac00680110016001c00180050cfa451c04a8413004200340088335000601fc09f82ed1ea21a72015c00d002200ac001867d007e019c08286470c8a19c44958613008e292c2cf8301006100fe0018059190a10bc01b403b850a1bdc3aa86cb06820422006c003002a00ec01f800d0106000c095800700a2039400382850002017c0288285059e0d043a2876f0fea1d3485e8eab2156407c14c80e70392107451d405184ea212201fc005000634a201dc0030035003652f800700060084028800d000e020c001867d0076019400d8347007e2bd43a9847902ee167c6b9403f800600fc029406581b20dfc76a88870b3e0212028c00300a6006c00a8005000634a404185e701fe000c01f902d0ede0144064841701760002028c3470bce232c000403f8a4a0002018c5890aa206d40db82c68057001404180030cfa0a7438980070bc20adc52f806500560a7c184868b07d603fc0068d290062143401f851f00a6126430187eb101a0d0419f805080a7003c35780d08063297c3478647125600c424c800f0d5e03c2018c5e10c061fac3ef8719252611bc2a8811d012e07bc00d81c7000100ae032801114be0adc15d82bd0106001c2f080050e260a7401880eb011e028401581130cda0d1c0388671019e07dc24c8603217643cc87b8eb10fd60a1c14080530ef21f7c40686d108e614a409040718cfa143401f851f00ed00c603280310021019638986130c8a17ac2864031800a001c041800302560a146d987e70ebe00c408a82048063001c001808302560a1452f82b70e26006c3578025059e003c0fb8499217500560468014804f126452f40038a2a009c0038003002200c40008005016a031491680650af20304038805501ae021c004810c810f01541a08525050a02d42f188870cde40b48d587590e8a1dbc3aa84c105f61d3485592c90316039c112814680e3000401880650af203042928027245a00140628007000600442f180bf1e0a221c789857f02a20aec0554065806202fc003800500620314013922d050a02d40018011032601c4054805700aa035c043806480e3001406380c5002203dc7444027800e) (q (ReplayFast.packedGroup 4 0xabc00c400785e205fc11981f3213a425416082bb058a420484482371d0d00160068003001e03f40048385004a000401d80050066008c003809b050a00443028083006200dc00d84690fce010c3df875f07b60d8c1db855a8023000c006800f0136000400886a9000600340078025000200cc0038e8b06a2010c1af400f800a000c69b8017002615fc02680010066000c00381030d52010c007802707b5003e00180150066040c0098599013e003a00bc00d0051005600680050006000400a8945000a0004001804b0006000435480db000e00cc08180431bee00840878341002e181404184910bc20f6c94992ef05060a243ee87e70a52149c36587830ebe03740948b6d0e7e0b5422640178066000c081800f815e0042006c005002a001c0068003005a00cc6fb81030086007c01e400d8006005c0884001800a00740068007000600cc05f8001002e010c01a80cd01460d040078089024a0d9401c875a801f000c03080130d4e15fc0644001801a000c01980bf00c2008400780230822004c2d0866700d600044928010801b002c01f802d006602fc0038013001a00140518043005d00fe0028033000e02fc00580690146004c01a80430afe00f6044804d024a3b0201dc02100b6106406940378046000c0038021010602742ff40338a2a) (ReplayFast.packedGroup 2 0xb000200cc011800300260084006800f082a03f41c28009000a004485880a50e42144c22084ad000e00ac88140118026001433f80a50b3201ac006800f002a000c07e8009070a105400080230042144c256800701120f740088174802b000400180e10832013a008c25101be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40502 : (runProg 6 (evenMask 217) (s40502,get4 s40502 0) p40502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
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
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  intro h64 h79 h84 h96 h104 h108 h109 h116 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have good : Claims4 f s40502 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3822,Z7205,(R u1 Z4 1)⟩,⟨Z689,(R Z4977 u124 124),Z689,Z689⟩,⟨Z1497,Z5710,Z1497,Z1497⟩,⟨(R Z2635 u52 52),Z6620,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4247 u124 124),Z7404,(R u84 Z181 84)⟩,⟨Z871,(R Z5288 u109 109),Z871,Z871⟩,⟨Z1756,Z5984,Z1756,Z1756⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6783,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4462 u96 96) u124 124),(R Z7689 u88 88),(R u1 Z398 1)⟩,⟨Z1107,(R Z5433 u96 96),Z1107,Z1107⟩,⟨(R u7 Z1997 7),Z6184,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3427,(R Z6900 u119 119),Z3427,Z3427⟩⟩,⟨⟨Z547,Z4785,Z547,Z547⟩,⟨Z1339,(R (R Z5588 u96 96) u100 100),Z1339,Z1339⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z6390,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨Z3613,Z7059,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3863,(R Z7240 u88 88),(R u65 Z23 65)⟩,⟨(R u7 Z714 7),(R Z5013 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1574,(R Z5772 u124 124),Z1574,Z1574⟩,⟨Z2842,Z6714,Z2842,Z2842⟩⟩,⟨⟨Z271,(R Z4317 u96 96),Z7450,Z271⟩,⟨Z932,Z5318,Z932,Z932⟩,⟨Z1788,Z6030,Z1788,Z1788⟩,⟨(R Z3260 u128 128),Z6810,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z443,(R Z4548 u124 124),Z7751,Z443⟩,⟨(R u7 Z1145 7),(R Z5479 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R Z6232 u119 119),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3469,Z6923,Z3469,Z3469⟩⟩,⟨⟨(R u108 Z576 108),Z4822,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1370,(R (R Z5606 u96 96) u124 124),Z1370,Z1370⟩,⟨(R u126 Z2393 126),Z6438,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3666,(R Z7096 u88 88),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3990,(R Z7271 u119 119),(R u1 Z40 1)⟩,⟨Z778,Z5204,Z778,Z778⟩,⟨(R u64 Z1615 64),(R (R Z5827 u109 109) u114 114),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 Z2953 121),Z6734,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4408,Z7524,(R u7 Z306 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5346 u96 96) u114 114),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1885,Z6074,Z1885,Z1885⟩,⟨Z3325,(R Z6836 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z482,(R (R Z4644 u109 109) u124 124),Z482,Z482⟩,⟨(R u57 Z1242 57),(R (R Z5513 u96 96) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6292 u119 119),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3524,Z6964,Z3524,Z3524⟩⟩,⟨⟨Z593,(R (R Z4841 u100 100) u109 109),Z593,Z593⟩,⟨Z1395,(R Z5624 u96 96),Z1395,Z1395⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z6500 u88 88),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3719,Z7130,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z87,Z4078,Z7325,Z87⟩,⟨(R u1 Z817 1),(R Z5236 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R (R Z5868 u115 115) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z3021 57),(R Z6753 u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,(R (R Z4439 u96 96) u109 109),Z7598,Z334⟩,⟨Z1058,(R (R Z5410 u115 115) u124 124),Z1058,Z1058⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6128 u88 88),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3375,Z6866,Z3375,Z3375⟩⟩,⟨⟨Z503,(R Z4715 u124 124),Z503,Z503⟩,⟨Z1302,Z5558,Z1302,Z1302⟩,⟨(R Z2214 u44 44),(R Z6346 u119 119),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3572,(R Z7015 u119 119),Z3572,Z3572⟩⟩,⟨⟨Z653,(R (R Z4892 u114 114) u124 124),Z653,Z653⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5643 u96 96) u115 115),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u57 Z2509 57),Z6548,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3778,Z7180,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3830,Z7212,(R u1 Z11 1)⟩,⟨Z693,(R Z4981 u96 96),Z693,Z693⟩,⟨(R u126 Z1535 126),(R (R Z5726 u109 109) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6632,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4262 u96 96),Z7416,(R u7 (R u1 Z205 1) 7)⟩,⟨Z884,(R Z5296 u124 124),Z884,Z884⟩,⟨(R (R Z1762 u100 100) u114 114),Z5992,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u126 Z3206 126),Z6787,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4467 u96 96),(R Z7705 u88 88),(R u65 Z415 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5437 u96 96) u114 114),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u71 Z2016 71),Z6194,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3437,Z6904,Z3437,Z3437⟩⟩,⟨⟨Z552,(R Z4791 u109 109),Z552,Z552⟩,⟨Z1344,(R (R (R Z5592 u96 96) u100 100) u114 114),Z1344,Z1344⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u124 124),Z6404,(R (R u108 (R Z2293 u100 100) 108) u124 124),(R (R u108 (R Z2293 u100 100) 108) u124 124)⟩,⟨Z3642,Z7069,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,Z7250,(R u65 Z28 65)⟩,⟨(R u7 Z722 7),(R Z5027 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1592,(R Z5788 u124 124),Z1592,Z1592⟩,⟨Z2851,Z6718,Z2851,Z2851⟩⟩,⟨⟨Z288,Z4344,Z7462,Z288⟩,⟨(R Z942 u20 20),(R Z5322 u115 115),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6044,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6817 u119 119),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z454,(R Z4583 u124 124),(R Z7802 u119 119),Z454⟩,⟨(R u71 Z1167 71),(R Z5492 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2099 57),Z6248,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3488,Z6932,Z3488,Z3488⟩⟩,⟨⟨Z580,(R Z4827 u96 96),Z580,Z580⟩,⟨Z1379,(R Z5610 u96 96),Z1379,Z1379⟩,⟨Z2402,(R Z6450 u88 88),Z2402,Z2402⟩,⟨Z3672,Z7101,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,Z7294,(R u1 Z44 1)⟩,⟨Z783,(R Z5214 u109 109),Z783,Z783⟩,⟨(R u64 Z1625 64),(R (R Z5833 u109 109) u124 124),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u121 Z2957 121),Z6738,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4418,Z7549,(R u7 Z316 7)⟩,⟨Z1023,(R Z5351 u96 96),Z1023,Z1023⟩,⟨Z1895,Z6092,Z1895,Z1895⟩,⟨Z3331,Z6841,Z3331,Z3331⟩⟩,⟨⟨Z486,(R Z4650 u114 114),Z486,Z486⟩,⟨(R u57 Z1254 57),(R Z5517 u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2171,Z6304,Z2171,Z2171⟩,⟨Z3534,Z6976,Z3534,Z3534⟩⟩,⟨⟨Z615,(R Z4848 u100 100),Z615,Z615⟩,⟨Z1401,(R (R Z5628 u96 96) u109 109),Z1401,Z1401⟩,⟨Z2454,(R Z6508 u88 88),Z2454,Z2454⟩,⟨Z3737,Z7145,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4115 u124 124),Z7354,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z840 65),(R Z5240 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z5958,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z3031 57),Z6757,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4444 u96 96),Z7609,(R u7 Z339 7)⟩,⟨Z1072,(R Z5418 u96 96),Z1072,Z1072⟩,⟨(R u104 Z1954 104),Z6138,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3384,Z6885,Z3384,Z3384⟩⟩,⟨⟨Z518,(R Z4730 u124 124),Z518,Z518⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5565 u109 109),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 Z2222 108),Z6354,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3585,Z7041,Z3585,Z3585⟩⟩,⟨⟨(R Z673 u30 30),Z4923,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5649 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2550 121),(R Z6568 u119 119),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3784,Z7188,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,Z7220,(R u1 Z15 1)⟩,⟨Z700,(R (R Z4985 u96 96) u114 114),Z700,Z700⟩,⟨(R u126 Z1546 126),(R (R Z5741 u114 114) u124 124),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2766 u118 118) u119 119),(R Z6652 u119 119),(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4272,(R Z7434 u88 88),(R u71 (R u65 Z231 65) 71)⟩,⟨Z895,(R (R Z5305 u115 115) u124 124),Z895,Z895⟩,⟨Z1767,Z6002,Z1767,Z1767⟩,⟨(R u64 Z3217 64),(R Z6795 u88 88),(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4506 u100 100) u124 124),(R Z7712 u88 88),(R u65 Z424 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5442 u96 96),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6204,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨Z3446,Z6909,Z3446,Z3446⟩⟩,⟨⟨Z560,(R Z4797 u124 124),Z560,Z560⟩,⟨Z1355,(R (R Z5597 u96 96) u100 100),Z1355,Z1355⟩,⟨(R (R Z2316 u46 46) u61 61),Z6412,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3649,Z7073,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3935,Z7257,(R u65 Z32 65)⟩,⟨Z762,Z5041,Z762,Z762⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5800 u124 124),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u57 Z2945 57),Z6723,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z293,(R Z4370 u96 96),Z7471,Z293⟩,⟨(R Z969 u115 115),Z5336,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1822,Z6054,Z1822,Z1822⟩,⟨Z3317,Z6822,Z3317,Z3317⟩⟩,⟨⟨Z462,(R Z4614 u124 124),Z462,Z462⟩,⟨Z1196,(R Z5502 u115 115),Z1196,Z1196⟩,⟨(R u121 Z2123 121),Z6260,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3500,Z6936,Z3500,Z3500⟩⟩,⟨⟨Z584,(R Z4831 u96 96),Z584,Z584⟩,⟨Z1387,(R (R Z5615 u96 96) u124 124),Z1387,Z1387⟩,⟨Z2423,Z6462,Z2423,Z2423⟩,⟨Z3707,Z7111,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4022,Z7298,(R u65 Z64 65)⟩,⟨Z802,(R Z5222 u96 96),Z802,Z802⟩,⟨(R u1 Z1663 1),(R (R Z5845 u115 115) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2962 121),Z6742,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4427 u96 96),(R Z7581 u88 88),(R u71 Z321 71)⟩,⟨Z1041,(R Z5376 u114 114),Z1041,Z1041⟩,⟨Z1909,Z6108,Z1909,Z1909⟩,⟨Z3351,Z6848,Z3351,Z3351⟩⟩,⟨⟨Z490,(R Z4668 u124 124),Z490,Z490⟩,⟨(R u121 Z1271 121),(R (R Z5530 u100 100) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2187,Z6312,Z2187,Z2187⟩,⟨Z3548,(R Z6989 u88 88),Z3548,Z3548⟩⟩,⟨⟨Z623,(R Z4860 u109 109),Z623,Z623⟩,⟨Z1410,(R (R Z5633 u96 96) u115 115),Z1410,Z1410⟩,⟨(R u108 (R u104 Z2485 104) 108),(R Z6524 u88 88),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3754,Z7152,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4204 u96 96),Z7367,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z849 65),(R (R Z5245 u96 96) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1714,Z5966,Z1714,Z1714⟩,⟨(R u121 Z3056 121),Z6764,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4450 u96 96) u115 115),(R Z7622 u119 119),(R u71 Z362 71)⟩,⟨Z1076,(R Z5423 u109 109),Z1076,Z1076⟩,⟨(R u104 Z1965 104),(R Z6166 u119 119),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3390,Z6889,Z3390,Z3390⟩⟩,⟨⟨Z529,(R Z4738 u96 96),Z529,Z529⟩,⟨Z1320,(R Z5576 u114 114),Z1320,Z1320⟩,⟨Z2226,Z6362,Z2226,Z2226⟩,⟨Z3594,Z7046,Z3594,Z3594⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4939 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1475,(R (R Z5678 u100 100) u124 124),Z1475,Z1475⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6576,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3801,Z7193,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,Z7228,(R u65 Z19 65)⟩,⟨Z704,(R Z4990 u96 96),Z704,Z704⟩,⟨Z1557,(R Z5759 u124 124),Z1557,Z1557⟩,⟨Z2836,(R Z6672 u119 119),Z2836,Z2836⟩⟩,⟨⟨Z267,(R Z4305 u124 124),Z7444,Z267⟩,⟨Z907,(R Z5312 u124 124),Z907,Z907⟩,⟨Z1773,Z6018,Z1773,Z1773⟩,⟨Z3231,Z6800,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),(R Z4530 u114 114),Z7741,(R u65 Z431 65)⟩,⟨(R u7 Z1137 7),(R Z5471 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6212,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3452,(R Z6916 u119 119),Z3452,Z3452⟩⟩,⟨⟨(R Z572 u44 44),(R Z4801 u100 100),(R Z572 u44 44),(R Z572 u44 44)⟩,⟨Z1364,(R Z5601 u96 96),Z1364,Z1364⟩,⟨(R u126 Z2386 126),Z6420,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3658,Z7079,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3974,(R Z7264 u119 119),(R u1 Z36 1)⟩,⟨Z773,(R Z5052 u124 124),Z773,Z773⟩,⟨Z1611,(R Z5812 u124 124),Z1611,Z1611⟩,⟨(R u121 Z2949 121),(R Z6730 u119 119),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z297,(R Z4392 u109 109),Z7504,Z297⟩,⟨(R u84 Z1004 84),(R Z5342 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z6062,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨Z3321,(R Z6830 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z476,(R Z4622 u109 109),Z476,Z476⟩,⟨(R Z1206 u56 56),(R (R Z5509 u96 96) u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2145,Z6268,Z2145,Z2145⟩,⟨Z3506,Z6940,Z3506,Z3506⟩⟩,⟨⟨Z589,(R (R Z4836 u96 96) u124 124),Z589,Z589⟩,⟨Z1391,(R (R Z5619 u96 96) u114 114),Z1391,Z1391⟩,⟨Z2433,Z6484,Z2433,Z2433⟩,⟨Z3713,(R Z7122 u88 88),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4044 u124 124),(R Z7306 u119 119),(R u65 Z68 65)⟩,⟨(R (R Z808 u79 79) u96 96),Z5231,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u1 Z1675 1),(R (R Z5858 u114 114) u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6749,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4432 u96 96),Z7591,(R u71 Z328 71)⟩,⟨Z1049,(R (R Z5395 u109 109) u124 124),Z1049,Z1049⟩,⟨(R Z1923 u109 109),Z6116,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z3357,Z6856,Z3357,Z3357⟩⟩,⟨⟨Z496,(R Z4693 u115 115),Z496,Z496⟩,⟨(R u121 Z1279 121),(R Z5540 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z6324,Z2207,Z2207⟩,⟨Z3566,Z7001,Z3566,Z3566⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z4881 u109 109) u124 124),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u84 Z1422 84),(R (R (R Z5638 u96 96) u114 114) u115 115),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2493 108),Z6536,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3762,Z7173,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4230 u114 114),Z7399,(R Z162 u20 20)⟩,⟨(R u65 Z856 65),(R Z5275 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,Z5974,Z1726,Z1726⟩,⟨(R u64 Z3078 64),Z6773,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4454 u96 96),Z7652,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1088,Z5427,Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z6176,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3415,Z6893,Z3415,Z3415⟩⟩,⟨⟨Z543,Z4750,Z543,Z543⟩,⟨Z1331,(R Z5582 u124 124),Z1331,Z1331⟩,⟨(R u108 Z2269 108),Z6372,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3609,Z7055,Z3609,Z3609⟩⟩,⟨⟨Z683,(R Z4953 u96 96),Z683,Z683⟩,⟨Z1484,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1484,Z1484⟩,⟨Z2626,Z6602,Z2626,Z2626⟩,⟨Z3808,(R Z7201 u119 119),Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,Z7206,(R u1 Z5 1)⟩,⟨Z690,Z4978,Z690,Z690⟩,⟨Z1498,(R Z5711 u114 114),Z1498,Z1498⟩,⟨(R Z2637 u52 52),(R Z6626 u119 119),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4248 u124 124),(R Z7412 u88 88),(R u84 Z184 84)⟩,⟨Z873,(R (R Z5290 u109 109) u124 124),Z873,Z873⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5986 u88 88),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u126 Z3198 126),Z6784,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4463 u96 96) u124 124),(R Z7690 u88 88),(R u1 Z401 1)⟩,⟨Z1108,(R Z5434 u96 96),Z1108,Z1108⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6188,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3428,Z6901,Z3428,Z3428⟩⟩,⟨⟨Z548,(R Z4786 u96 96),Z548,Z548⟩,⟨Z1340,(R (R Z5589 u96 96) u100 100),Z1340,Z1340⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6392,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3619,Z7060,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,(R Z7241 u88 88),(R u65 Z25 65)⟩,⟨(R u7 Z716 7),Z5014,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1577,(R (R Z5777 u114 114) u124 124),Z1577,Z1577⟩,⟨(R Z2848 u56 56),Z6715,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z272,(R Z4318 u96 96),Z7453,Z272⟩,⟨Z935,(R Z5319 u109 109),Z935,Z935⟩,⟨Z1790,Z6032,Z1790,Z1790⟩,⟨(R (R Z3261 u119 119) u128 128),Z6811,(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩,⟨⟨Z446,Z4562,(R Z7753 u119 119),Z446⟩,⟨(R u7 Z1146 7),Z5480,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z6236,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3470,Z6924,Z3470,Z3470⟩⟩,⟨⟨Z577,(R Z4824 u124 124),Z577,Z577⟩,⟨Z1372,(R Z5607 u96 96),Z1372,Z1372⟩,⟨(R u126 Z2394 126),Z6440,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3668,Z7097,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3998 u96 96),Z7275,(R u1 Z41 1)⟩,⟨Z779,(R Z5206 u124 124),Z779,Z779⟩,⟨(R u64 Z1616 64),(R (R Z5828 u109 109) u115 115),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2954 121),Z6735,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4414 u124 124),Z7525,(R u7 Z308 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5347 u96 96) u115 115),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1888,Z6076,Z1888,Z1888⟩,⟨Z3326,(R (R Z6838 u88 88) u119 119),Z3326,Z3326⟩⟩,⟨⟨Z483,(R Z4645 u109 109),Z483,Z483⟩,⟨(R u57 Z1244 57),(R Z5514 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6294,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3527,Z6965,Z3527,Z3527⟩⟩,⟨⟨Z599,(R Z4842 u100 100),Z599,Z599⟩,⟨Z1397,(R (R Z5625 u96 96) u109 109),Z1397,Z1397⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z6502 u88 88),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3722,(R Z7136 u119 119),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,Z4082,Z7336,Z88⟩,⟨(R u1 Z823 1),(R Z5237 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R Z5871 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z3022 57),Z6754,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4440 u96 96) u109 109),Z7599,(R u7 Z335 7)⟩,⟨Z1064,(R Z5411 u115 115),Z1064,Z1064⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6130,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z3376,(R Z6868 u119 119),Z3376,Z3376⟩⟩,⟨⟨Z514,(R Z4716 u124 124),Z514,Z514⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5561 u109 109) u115 115),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2216 108),(R Z6348 u119 119),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3574,Z7037,Z3574,Z3574⟩⟩,⟨⟨Z654,(R (R Z4896 u115 115) u124 124),Z654,Z654⟩,⟨Z1447,(R (R (R Z5645 u96 96) u115 115) u124 124),Z1447,Z1447⟩,⟨(R u57 Z2512 57),Z6558,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3780,Z7181,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,Z7217,(R u1 Z12 1)⟩,⟨Z695,(R Z4982 u96 96),Z695,Z695⟩,⟨(R u126 Z1536 126),(R (R Z5730 u109 109) u124 124),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6642,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4263 u96 96),Z7417,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z885 u20 20),(R (R Z5301 u114 114) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1763 u114 114),Z5996,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u126 Z3209 126),Z6790,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4468 u96 96),(R Z7706 u88 88),(R u65 Z418 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5438 u96 96) u115 115),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u71 Z2018 71),Z6198,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3441,Z6905,Z3441,Z3441⟩⟩,⟨⟨Z554,Z4792,Z554,Z554⟩,⟨Z1346,(R (R (R Z5593 u96 96) u100 100) u115 115),Z1346,Z1346⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u124 124),(R Z6406 u88 88),(R (R u108 (R Z2294 u100 100) 108) u124 124),(R (R u108 (R Z2294 u100 100) 108) u124 124)⟩,⟨Z3644,Z7070,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,Z7251,(R u65 Z29 65)⟩,⟨(R u7 Z723 7),(R (R Z5031 u109 109) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1594,(R Z5789 u109 109),Z1594,Z1594⟩,⟨(R u57 Z2939 57),Z6719,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z290,(R Z4362 u124 124),Z7465,Z290⟩,⟨Z943,(R Z5325 u124 124),Z943,Z943⟩,⟨(R (R Z1815 u100 100) u115 115),Z6046,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6818 u88 88),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z456,(R Z4590 u109 109),Z456,Z456⟩,⟨(R u71 Z1169 71),(R (R Z5497 u114 114) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),(R Z6250 u88 88),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3489,Z6933,Z3489,Z3489⟩⟩,⟨⟨(R u108 Z581 108),(R Z4828 u96 96),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1381,(R (R Z5611 u96 96) u114 114),Z1381,Z1381⟩,⟨Z2404,(R Z6452 u88 88),Z2404,Z2404⟩,⟨Z3674,(R Z7106 u119 119),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4010,Z7295,(R u1 Z45 1)⟩,⟨Z795,Z5218,Z795,Z795⟩,⟨(R u64 Z1626 64),(R Z5834 u109 109),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2959 121),Z6739,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4420,Z7568,(R u7 Z317 7)⟩,⟨Z1025,(R (R Z5361 u100 100) u124 124),Z1025,Z1025⟩,⟨Z1897,(R Z6100 u119 119),Z1897,Z1897⟩,⟨Z3333,Z6842,Z3333,Z3333⟩⟩,⟨⟨Z487,(R Z4654 u115 115),Z487,Z487⟩,⟨(R u121 Z1265 121),(R (R Z5519 u96 96) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2173 108),(R Z6306 u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3545,(R Z6982 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z618,Z4849,Z618,Z618⟩,⟨Z1404,(R (R (R Z5630 u96 96) u109 109) u124 124),Z1404,Z1404⟩,⟨(R u64 Z2464 64),(R Z6510 u88 88),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3738,Z7146,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4116 u124 124),Z7355,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z843 65),(R (R Z5241 u96 96) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),Z5960,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z3032 57),Z6758,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4446 u96 96) u114 114),(R Z7611 u119 119),(R u7 Z340 7)⟩,⟨Z1073,Z5420,Z1073,Z1073⟩,⟨Z1957,Z6142,Z1957,Z1957⟩,⟨Z3385,Z6886,Z3385,Z3385⟩⟩,⟨⟨Z519,(R Z4732 u124 124),Z519,Z519⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5570 u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2223 108),Z6356,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3589,Z7043,Z3589,Z3589⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4924 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5652 u96 96) u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2551 121),Z6570,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3786,Z7189,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,Z7221,(R u1 Z16 1)⟩,⟨Z701,(R (R Z4986 u96 96) u115 115),Z701,Z701⟩,⟨(R Z1547 u96 96),(R (R Z5745 u115 115) u124 124),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R Z2767 u118 118) u119 119),Z6662,(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4276,(R Z7436 u88 88),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z901 84),(R Z5306 u115 115),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1768,Z6004,Z1768,Z1768⟩,⟨(R u64 Z3219 64),Z6797,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4507 u100 100) u124 124),Z7733,(R u65 Z427 65)⟩,⟨Z1129,(R (R Z5452 u100 100) u124 124),Z1129,Z1129⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6206,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3447,Z6910,Z3447,Z3447⟩⟩,⟨⟨Z563,Z4798,Z563,Z563⟩,⟨Z1358,(R Z5598 u96 96),Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u61 61),Z6414,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3651,Z7074,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3939,Z7258,(R u65 Z33 65)⟩,⟨Z770,(R (R Z5045 u114 114) u124 124),Z770,Z770⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5805 u114 114) u124 124),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u57 Z2946 57),Z6724,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z294,(R Z4371 u96 96),Z7491,Z294⟩,⟨(R u84 Z998 84),(R Z5338 u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z6056,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨Z3318,Z6823,Z3318,Z3318⟩⟩,⟨⟨Z467,(R Z4615 u124 124),Z467,Z467⟩,⟨(R Z1203 u20 20),(R Z5504 u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2125 121),Z6262,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3501,Z6937,Z3501,Z3501⟩⟩,⟨⟨(R u108 Z585 108),(R (R Z4832 u96 96) u114 114),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1388,(R Z5616 u96 96),Z1388,Z1388⟩,⟨Z2425,Z6464,Z2425,Z2425⟩,⟨Z3708,(R Z7118 u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4030 u115 115),Z7299,(R u65 Z65 65)⟩,⟨(R (R Z805 u79 79) u96 96),Z5226,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u1 Z1666 1),(R Z5848 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2963 121),Z6745,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4428 u96 96),Z7588,(R u71 Z322 71)⟩,⟨Z1044,(R Z5380 u124 124),Z1044,Z1044⟩,⟨(R Z1919 u109 109),Z6110,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z3352,Z6849,Z3352,Z3352⟩⟩,⟨⟨Z491,(R (R Z4686 u114 114) u124 124),Z491,Z491⟩,⟨(R u121 Z1274 121),Z5532,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,Z6316,Z2189,Z2189⟩,⟨Z3550,Z6992,Z3550,Z3550⟩⟩,⟨⟨Z625,(R Z4862 u114 114),Z625,Z625⟩,⟨Z1413,(R Z5634 u96 96),Z1413,Z1413⟩,⟨(R u108 Z2487 108),(R (R Z6530 u88 88) u119 119),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3755,Z7155,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4214,Z7370,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z851 65),(R Z5246 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1715,Z5968,Z1715,Z1715⟩,⟨(R u121 Z3057 121),Z6769,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4451 u96 96) u115 115),(R Z7636 u88 88),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1077,Z5424,Z1077,Z1077⟩,⟨(R Z1975 u118 118),(R Z6168 u119 119),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3403,(R Z6890 u88 88),Z3403,Z3403⟩⟩,⟨⟨Z535,(R Z4743 u109 109),Z535,Z535⟩,⟨Z1322,(R Z5577 u115 115),Z1322,Z1322⟩,⟨Z2233,Z6364,Z2233,Z2233⟩,⟨Z3595,Z7047,Z3595,Z3595⟩⟩,⟨⟨Z679,(R Z4944 u109 109),Z679,Z679⟩,⟨Z1476,(R (R (R Z5685 u100 100) u109 109) u124 124),Z1476,Z1476⟩,⟨(R (R Z2584 u52 52) u58 58),Z6580,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3803,Z7194,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,Z7230,(R u65 Z20 65)⟩,⟨(R u7 Z707 7),(R (R Z5000 u100 100) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1560,(R (R Z5766 u109 109) u124 124),Z1560,Z1560⟩,⟨Z2837,(R Z6706 u119 119),Z2837,Z2837⟩⟩,⟨⟨Z268,(R Z4306 u124 124),Z7445,Z268⟩,⟨(R Z915 u114 114),(R Z5314 u96 96),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1779,Z6020,Z1779,Z1779⟩,⟨Z3256,(R Z6807 u88 88),Z3256,Z3256⟩⟩,⟨⟨Z436,(R Z4545 u124 124),Z7745,Z436⟩,⟨(R u7 Z1139 7),Z5472,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6222,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3454,Z6919,Z3454,Z3454⟩⟩,⟨⟨Z573,(R Z4811 u124 124),Z573,Z573⟩,⟨Z1365,(R (R Z5602 u96 96) u114 114),Z1365,Z1365⟩,⟨(R u126 Z2388 126),Z6422,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3661,(R Z7081 u119 119),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3982,Z7265,(R u1 Z37 1)⟩,⟨Z774,Z5053,Z774,Z774⟩,⟨Z1612,(R Z5816 u124 124),Z1612,Z1612⟩,⟨(R u121 Z2950 121),Z6731,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z298,Z4394,Z7505,Z298⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5343 u96 96),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1871,Z6068,Z1871,Z1871⟩,⟨Z3322,(R Z6831 u88 88),Z3322,Z3322⟩⟩,⟨⟨Z478,(R Z4636 u109 109),Z478,Z478⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5510 u96 96),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6270,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3517,(R Z6960 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u108 Z590 108),(R Z4837 u96 96),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1392,(R (R Z5620 u96 96) u115 115),Z1392,Z1392⟩,⟨Z2435,(R Z6492 u119 119),Z2435,Z2435⟩,⟨Z3715,(R (R Z7127 u88 88) u119 119),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4069 u96 96),Z7313,(R u65 Z69 65)⟩,⟨(R (R Z809 u79 79) u96 96),(R Z5233 u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1689 65),(R (R Z5862 u114 114) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z3018,Z6750,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),(R Z4434 u96 96),Z7594,(R u71 Z329 71)⟩,⟨Z1051,(R Z5401 u124 124),Z1051,Z1051⟩,⟨Z1924,Z6120,Z1924,Z1924⟩,⟨Z3359,Z6857,Z3359,Z3359⟩⟩,⟨⟨Z497,(R (R Z4702 u115 115) u124 124),Z497,Z497⟩,⟨(R u121 Z1280 121),(R Z5549 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2210 u44 44),Z6328,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3568,Z7002,Z3568,Z3568⟩⟩,⟨⟨(R Z650 u109 109),(R Z4882 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1423,(R (R Z5639 u96 96) u114 114),Z1423,Z1423⟩,⟨(R u104 Z2495 104),Z6538,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3763,Z7175,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z163,(R Z4236 u115 115),(R Z7400 u88 88),Z163⟩,⟨Z859,Z5281,Z859,Z859⟩,⟨Z1729,Z5976,Z1729,Z1729⟩,⟨(R (R (R Z3095 u44 44) u52 52) u58 58),Z6779,(R (R (R Z3095 u44 44) u52 52) u58 58),(R (R (R Z3095 u44 44) u52 52) u58 58)⟩⟩,⟨⟨Z387,(R Z4455 u96 96),Z7653,Z387⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5429 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6178,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3422,Z6894,Z3422,Z3422⟩⟩,⟨⟨(R Z544 u79 79),(R Z4771 u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1336,Z5583,Z1336,Z1336⟩,⟨(R u108 Z2272 108),Z6374,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3610,Z7056,Z3610,Z3610⟩⟩,⟨⟨Z684,(R Z4964 u124 124),Z684,Z684⟩,⟨Z1487,(R (R (R Z5700 u100 100) u115 115) u124 124),Z1487,Z1487⟩,⟨Z2629,Z6606,Z2629,Z2629⟩,⟨Z3809,Z7202,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,Z7207,(R u1 Z6 1)⟩,⟨Z691,(R (R Z4979 u96 96) u100 100),Z691,Z691⟩,⟨Z1499,(R Z5715 u124 124),Z1499,Z1499⟩,⟨Z2719,(R Z6628 u119 119),Z2719,Z2719⟩⟩,⟨⟨(R Z189 u100 100),Z4252,Z7413,(R Z189 u100 100)⟩,⟨Z882,(R Z5291 u109 109),Z882,Z882⟩,⟨(R Z1760 u100 100),(R Z5988 u88 88),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z3199 126),Z6785,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4464 u96 96) u124 124),(R Z7697 u88 88),(R u1 Z402 1)⟩,⟨Z1110,(R (R Z5435 u96 96) u109 109),Z1110,Z1110⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6190 u88 88),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3430,Z6902,Z3430,Z3430⟩⟩,⟨⟨Z549,(R Z4787 u100 100),Z549,Z549⟩,⟨Z1341,(R (R (R Z5590 u96 96) u100 100) u109 109),Z1341,Z1341⟩,⟨(R (R u108 Z2291 108) u124 124),(R Z6398 u119 119),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨Z3620,Z7061,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,Z7248,(R u65 Z26 65)⟩,⟨(R u7 Z719 7),(R Z5015 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1578,(R (R Z5781 u115 115) u124 124),Z1578,Z1578⟩,⟨(R Z2849 u56 56),Z6716,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z285,(R Z4319 u96 96),Z7454,Z285⟩,⟨(R Z938 u20 20),Z5320,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1791,Z6036,Z1791,Z1791⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6812,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z452,(R Z4566 u114 114),Z7769,Z452⟩,⟨(R u7 Z1148 7),(R (R Z5486 u109 109) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z6240,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3471,Z6925,Z3471,Z3471⟩⟩,⟨⟨Z578,Z4825,Z578,Z578⟩,⟨Z1373,(R Z5608 u96 96),Z1373,Z1373⟩,⟨(R Z2396 u109 109),(R Z6446 u119 119),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3670,Z7099,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4000 u96 96),(R Z7282 u119 119),(R u1 Z42 1)⟩,⟨Z780,Z5208,Z780,Z780⟩,⟨Z1623,(R (R (R Z5830 u109 109) u115 115) u124 124),Z1623,Z1623⟩,⟨(R u121 Z2955 121),Z6736,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4415 u124 124),(R Z7530 u119 119),(R u7 Z314 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5348 u96 96),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1893,Z6080,Z1893,Z1893⟩,⟨Z3327,Z6839,Z3327,Z3327⟩⟩,⟨⟨Z484,(R Z4646 u109 109),Z484,Z484⟩,⟨(R u57 Z1245 57),(R (R Z5515 u96 96) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2164 108),Z6296,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3530,(R Z6970 u119 119),Z3530,Z3530⟩⟩,⟨⟨Z605,(R (R Z4843 u100 100) u114 114),Z605,Z605⟩,⟨Z1398,(R (R (R Z5626 u96 96) u109 109) u114 114),Z1398,Z1398⟩,⟨(R Z2452 u79 79),(R Z6504 u88 88),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3733,Z7137,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4094,(R Z7345 u88 88),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z825 1),(R Z5238 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),Z5954,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z3029 57),Z6755,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4442 u96 96),Z7605,(R u7 Z336 7)⟩,⟨Z1067,(R Z5413 u124 124),Z1067,Z1067⟩,⟨(R u104 Z1951 104),Z6132,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3378,(R Z6873 u119 119),Z3378,Z3378⟩⟩,⟨⟨Z515,Z4720,Z515,Z515⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5562 u109 109),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2219 108),Z6350,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3575,Z7038,Z3575,Z3575⟩⟩,⟨⟨Z657,(R Z4899 u124 124),Z657,Z657⟩,⟨Z1461,(R (R Z5646 u96 96) u115 115),Z1461,Z1461⟩,⟨(R u57 Z2515 57),Z6560,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3782,Z7185,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,Z7218,(R u1 Z13 1)⟩,⟨Z696,(R (R Z4983 u96 96) u109 109),Z696,Z696⟩,⟨(R u126 Z1544 126),(R Z5732 u114 114),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6644,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4264 u96 96),Z7427,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z891 84),(R Z5302 u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5998,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z6792 u119 119),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4470 u100 100),(R Z7709 u88 88),(R u65 Z421 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5439 u96 96),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u71 Z2021 71),Z6200,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3443,(R Z6906 u88 88),Z3443,Z3443⟩⟩,⟨⟨Z557,(R Z4793 u114 114),Z557,Z557⟩,⟨Z1347,(R (R Z5594 u96 96) u100 100),Z1347,Z1347⟩,⟨Z2308,(R Z6408 u88 88),Z2308,Z2308⟩,⟨Z3645,(R Z7071 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3895,Z7254,(R u65 Z30 65)⟩,⟨(R u7 Z725 7),(R (R Z5034 u109 109) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1597,(R (R Z5794 u109 109) u124 124),Z1597,Z1597⟩,⟨(R u57 Z2940 57),(R Z6720 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z291,(R Z4364 u124 124),(R Z7467 u119 119),Z291⟩,⟨(R u84 Z945 84),Z5326,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1816 u100 100) u115 115),Z6048,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6819,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z459,Z4594,Z459,Z459⟩,⟨(R u71 Z1172 71),(R Z5498 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R Z6252 u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3491,Z6934,Z3491,Z3491⟩⟩,⟨⟨(R u108 Z582 108),(R Z4829 u96 96),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1384,(R (R Z5612 u96 96) u115 115),Z1384,Z1384⟩,⟨Z2412,Z6456,Z2412,Z2412⟩,⟨Z3675,(R Z7107 u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4014,(R Z7296 u88 88),(R u65 Z62 65)⟩,⟨Z797,(R Z5220 u124 124),Z797,Z797⟩,⟨(R Z1627 u30 30),(R (R Z5837 u109 109) u124 124),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u121 Z2960 121),Z6740,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4422 u96 96) u100 100),(R Z7578 u88 88),(R u71 Z318 71)⟩,⟨Z1028,(R Z5371 u124 124),Z1028,Z1028⟩,⟨Z1900,Z6102,Z1900,Z1900⟩,⟨Z3337,Z6845,Z3337,Z3337⟩⟩,⟨⟨Z488,(R Z4666 u124 124),Z488,Z488⟩,⟨(R u121 Z1268 121),(R Z5520 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2175 108),(R Z6308 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3546,(R Z6984 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z620,(R Z4853 u114 114),Z620,Z620⟩,⟨Z1406,(R (R Z5631 u96 96) u109 109),Z1406,Z1406⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z6512 u88 88),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨Z3739,Z7149,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4197,Z7356,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z845 65),(R (R Z5242 u96 96) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z5962,Z1706,Z1706⟩,⟨(R u57 Z3033 57),Z6761,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4447 u96 96) u114 114),Z7612,(R u7 Z342 7)⟩,⟨Z1074,Z5421,Z1074,Z1074⟩,⟨(R u104 Z1961 104),Z6144,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3386,Z6887,Z3386,Z3386⟩⟩,⟨⟨Z522,Z4735,Z522,Z522⟩,⟨Z1315,Z5571,Z1315,Z1315⟩,⟨(R u108 Z2224 108),(R Z6358 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3591,Z7044,Z3591,Z3591⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4932 u115 115),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5661 u100 100) u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6572,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨Z3789,(R Z7191 u88 88),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,Z7224,(R u1 Z17 1)⟩,⟨Z702,(R Z4987 u96 96),Z702,Z702⟩,⟨Z1553,(R Z5748 u124 124),Z1553,Z1553⟩,⟨(R (R Z2769 u118 118) u119 119),Z6664,(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4286,(R Z7437 u88 88),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z902 84),(R Z5308 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1770,Z6006,Z1770,Z1770⟩,⟨(R u64 Z3220 64),Z6798,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4508 u100 100) u124 124),Z7734,(R u65 Z428 65)⟩,⟨(R u7 Z1132 7),Z5454,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6208,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3449,Z6911,Z3449,Z3449⟩⟩,⟨⟨(R Z569 u44 44),Z4799,(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1361,(R Z5599 u96 96),Z1361,Z1361⟩,⟨(R (R Z2319 u46 46) u61 61),Z6416,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3653,Z7075,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3947,Z7259,(R u65 Z34 65)⟩,⟨Z771,(R Z5047 u115 115),Z771,Z771⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5809 u115 115) u124 124),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u57 Z2947 57),Z6725,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z295,(R Z4372 u96 96),Z7492,Z295⟩,⟨(R u84 Z999 84),(R (R Z5340 u96 96) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z6058 u88 88),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z3319,Z6826,Z3319,Z3319⟩⟩,⟨⟨Z469,(R Z4616 u124 124),Z469,Z469⟩,⟨(R (R Z1204 u20 20) u56 56),Z5505,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R Z2131 u109 109),Z6264,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3503,Z6938,Z3503,Z3503⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4833 u96 96) u115 115),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1389,(R (R Z5617 u96 96) u109 109),Z1389,Z1389⟩,⟨Z2426,Z6468,Z2426,Z2426⟩,⟨Z3710,(R Z7120 u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4042 u124 124),Z7300,(R u65 Z66 65)⟩,⟨(R Z806 u79 79),(R Z5227 u109 109),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u1 Z1672 1),(R Z5852 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2964 121),(R Z6747 u119 119),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4430 u96 96),Z7589,(R u71 Z325 71)⟩,⟨Z1046,(R Z5385 u115 115),Z1046,Z1046⟩,⟨(R Z1921 u109 109),Z6112,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z3353,Z6850,Z3353,Z3353⟩⟩,⟨⟨Z492,(R (R Z4687 u114 114) u124 124),Z492,Z492⟩,⟨(R u121 Z1276 121),(R Z5536 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2202,Z6318,Z2202,Z2202⟩,⟨Z3563,Z6993,Z3563,Z3563⟩⟩,⟨⟨Z631,(R Z4866 u124 124),Z631,Z631⟩,⟨(R Z1415 u20 20),(R (R Z5636 u96 96) u124 124),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u104 Z2489 104),(R (R Z6532 u88 88) u119 119),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3756,(R Z7157 u119 119),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,Z4218,Z7377,Z141⟩,⟨(R u65 Z853 65),(R (R Z5256 u100 100) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1723,Z5970,Z1723,Z1723⟩,⟨(R u121 Z3060 121),Z6771,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4452 u96 96) u115 115),Z7644,(R u71 Z365 71)⟩,⟨Z1079,(R Z5425 u114 114),Z1079,Z1079⟩,⟨Z1977,Z6172,Z1977,Z1977⟩,⟨Z3412,Z6891,Z3412,Z3412⟩⟩,⟨⟨(R Z540 u79 79),(R Z4745 u114 114),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1326,(R (R Z5579 u115 115) u124 124),Z1326,Z1326⟩,⟨Z2234,Z6368,Z2234,Z2234⟩,⟨Z3596,Z7050,Z3596,Z3596⟩⟩,⟨⟨Z680,(R Z4946 u114 114),Z680,Z680⟩,⟨Z1479,(R (R Z5686 u100 100) u109 109),Z1479,Z1479⟩,⟨(R (R Z2585 u54 54) u58 58),Z6592,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3805,Z7195,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,Z7231,(R u65 Z21 65)⟩,⟨(R u7 Z710 7),(R Z5006 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1564,(R Z5767 u109 109),Z1564,Z1564⟩,⟨Z2838,(R Z6708 u119 119),Z2838,Z2838⟩⟩,⟨⟨Z269,(R Z4307 u124 124),Z7446,Z269⟩,⟨Z917,Z5316,Z917,Z917⟩,⟨Z1782,(R Z6026 u119 119),Z1782,Z1782⟩,⟨(R (R Z3258 u119 119) u128 128),Z6808,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨Z440,(R Z4546 u124 124),(R Z7747 u119 119),Z440⟩,⟨(R u7 Z1141 7),Z5474,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6224,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3456,Z6920,Z3456,Z3456⟩⟩,⟨⟨Z574,Z4812,Z574,Z574⟩,⟨Z1366,(R (R Z5603 u96 96) u115 115),Z1366,Z1366⟩,⟨(R u126 Z2390 126),Z6424,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3663,Z7087,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3986,Z7266,(R u1 Z38 1)⟩,⟨Z775,(R Z5056 u124 124),Z775,Z775⟩,⟨(R u64 Z1613 64),(R (R Z5821 u109 109) u124 124),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u121 Z2951 121),Z6732,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4396,(R Z7515 u88 88),(R u7 Z302 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5344 u96 96) u109 109),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1876,Z6070,Z1876,Z1876⟩,⟨Z3323,(R Z6832 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z479,(R (R Z4642 u109 109) u124 124),Z479,Z479⟩,⟨Z1235,(R Z5511 u96 96),Z1235,Z1235⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6272,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3519,Z6961,Z3519,Z3519⟩⟩,⟨⟨(R u108 Z591 108),(R Z4838 u100 100),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1393,(R Z5621 u96 96),Z1393,Z1393⟩,⟨Z2444,(R Z6494 u88 88),Z2444,Z2444⟩,⟨Z3716,Z7128,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4071 u96 96),Z7322,(R u65 Z70 65)⟩,⟨Z811,Z5234,Z811,Z811⟩,⟨(R u65 Z1692 65),(R (R Z5864 u115 115) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z3019 57),Z6751,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4437 u96 96) u109 109),(R Z7596 u119 119),(R u71 Z332 71)⟩,⟨Z1053,(R (R Z5406 u114 114) u124 124),Z1053,Z1053⟩,⟨Z1931,Z6124,Z1931,Z1931⟩,⟨Z3372,Z6860,Z3372,Z3372⟩⟩,⟨⟨Z499,(R (R Z4703 u115 115) u124 124),Z499,Z499⟩,⟨Z1288,Z5550,Z1288,Z1288⟩,⟨(R Z2212 u44 44),Z6338,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3569,Z7009,Z3569,Z3569⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4887 u124 124),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u84 Z1428 84),(R (R (R Z5641 u96 96) u114 114) u124 124),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6542,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3775,Z7178,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4238,Z7402,(R Z164 u20 20)⟩,⟨Z864,(R Z5283 u124 124),Z864,Z864⟩,⟨Z1734,Z5978,Z1734,Z1734⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6780,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4456 u96 96),Z7660,(R u1 Z389 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5431 u96 96) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6180,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3424,Z6895,Z3424,Z3424⟩⟩,⟨⟨(R Z545 u79 79),(R Z4782 u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1337,(R Z5586 u124 124),Z1337,Z1337⟩,⟨(R u108 Z2275 108),Z6376,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3611,(R Z7057 u88 88),Z3611,Z3611⟩⟩,⟨⟨Z686,(R Z4966 u96 96),Z686,Z686⟩,⟨Z1495,(R (R Z5703 u100 100) u124 124),Z1495,Z1495⟩,⟨Z2632,Z6608,Z2632,Z2632⟩,⟨Z3818,Z7203,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,Z7208,(R u1 Z7 1)⟩,⟨Z692,(R Z4980 u96 96),Z692,Z692⟩,⟨(R u126 Z1533 126),(R Z5723 u124 124),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2735,Z6630,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4254,Z7415,(R u7 (R u1 Z195 1) 7)⟩,⟨Z883,(R Z5293 u115 115),Z883,Z883⟩,⟨(R (R Z1761 u100 100) u114 114),Z5990,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u126 Z3205 126),Z6786,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z410,(R Z4466 u96 96),(R Z7698 u88 88),Z410⟩,⟨Z1119,(R Z5436 u96 96),Z1119,Z1119⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6192 u88 88),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3433,Z6903,Z3433,Z3433⟩⟩,⟨⟨Z551,Z4788,Z551,Z551⟩,⟨Z1343,(R (R Z5591 u96 96) u100 100),Z1343,Z1343⟩,⟨(R (R u108 (R Z2292 u100 100) 108) u124 124),(R Z6400 u119 119),(R (R u108 (R Z2292 u100 100) 108) u124 124),(R (R u108 (R Z2292 u100 100) 108) u124 124)⟩,⟨Z3633,Z7065,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,Z7249,(R u65 Z27 65)⟩,⟨(R u7 Z720 7),(R Z5019 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1579,(R Z5784 u124 124),Z1579,Z1579⟩,⟨(R Z2850 u56 56),Z6717,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z287,(R Z4320 u96 96),Z7461,Z287⟩,⟨(R Z940 u20 20),(R Z5321 u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1813 u100 100),Z6040,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6815,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z453,(R Z4582 u124 124),Z7800,Z453⟩,⟨(R u7 Z1149 7),(R Z5487 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2097 57),Z6244,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3472,Z6926,Z3472,Z3472⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4826 u96 96) u100 100),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1375,(R (R Z5609 u96 96) u109 109),Z1375,Z1375⟩,⟨Z2401,(R Z6448 u119 119),Z2401,Z2401⟩,⟨Z3671,Z7100,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4002 u100 100),Z7293,(R u1 Z43 1)⟩,⟨Z782,(R Z5209 u96 96),Z782,Z782⟩,⟨(R u64 Z1624 64),(R (R Z5831 u109 109) u115 115),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u121 Z2956 121),(R Z6737 u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4416 u124 124),Z7531,(R u7 Z315 7)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z5350 u96 96) u124 124),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1894,Z6090,Z1894,Z1894⟩,⟨Z3328,Z6840,Z3328,Z3328⟩⟩,⟨⟨Z485,(R Z4648 u109 109),Z485,Z485⟩,⟨(R u57 Z1248 57),(R (R Z5516 u96 96) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2166 108),Z6300,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3531,Z6974,Z3531,Z3531⟩⟩,⟨⟨Z609,(R (R Z4847 u100 100) u124 124),Z609,Z609⟩,⟨Z1400,(R (R (R Z5627 u96 96) u109 109) u115 115),Z1400,Z1400⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z6506 u88 88),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3735,Z7138,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4098 u114 114),(R Z7346 u88 88),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z827 1),(R (R Z5239 u96 96) u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1701 65),Z5956,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z3030 57),Z6756,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4443 u96 96),Z7606,(R u7 Z337 7)⟩,⟨Z1070,(R Z5417 u124 124),Z1070,Z1070⟩,⟨(R u104 Z1952 104),Z6136,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z3382,Z6884,Z3382,Z3382⟩⟩,⟨⟨Z517,(R Z4729 u124 124),Z517,Z517⟩,⟨(R Z1312 u58 58),(R (R Z5564 u109 109) u124 124),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u108 Z2220 108),Z6352,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3581,Z7040,Z3581,Z3581⟩⟩,⟨⟨Z663,(R Z4903 u124 124),Z663,Z663⟩,⟨Z1464,(R (R Z5648 u96 96) u124 124),Z1464,Z1464⟩,⟨(R u57 Z2518 57),(R Z6566 u119 119),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3783,(R Z7187 u119 119),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,Z7219,(R u1 Z14 1)⟩,⟨Z699,(R Z4984 u96 96),Z699,Z699⟩,⟨(R u126 Z1545 126),(R Z5736 u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2764,(R Z6650 u119 119),Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4266 u100 100),Z7428,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z892 84),(R Z5303 u115 115),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1765,Z6000,Z1765,Z1765⟩,⟨Z3211,Z6794,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4490 u100 100) u114 114),(R (R Z7711 u88 88) u119 119),(R u65 Z422 65)⟩,⟨(R Z1127 u118 118),(R (R Z5441 u96 96) u124 124),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u104 Z2058 104),Z6202,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3445,Z6907,Z3445,Z3445⟩⟩,⟨⟨Z558,(R Z4794 u115 115),Z558,Z558⟩,⟨Z1349,(R (R (R Z5596 u96 96) u100 100) u124 124),Z1349,Z1349⟩,⟨Z2310,Z6410,Z2310,Z2310⟩,⟨Z3647,Z7072,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3931,(R Z7256 u119 119),(R u65 Z31 65)⟩,⟨Z758,(R Z5040 u124 124),Z758,Z758⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5795 u109 109),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u57 Z2941 57),Z6721,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z292,Z4368,Z7468,Z292⟩,⟨(R u84 Z948 84),(R Z5327 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1817 u115 115),Z6052,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6821,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z461,(R Z4603 u115 115),Z461,Z461⟩,⟨(R (R Z1177 u88 88) u119 119),(R (R Z5501 u115 115) u124 124),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R u121 Z2119 121),Z6256,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3498,(R Z6935 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z583,(R (R Z4830 u96 96) u109 109),Z583,Z583⟩,⟨Z1385,(R Z5613 u96 96),Z1385,Z1385⟩,⟨Z2413,Z6460,Z2413,Z2413⟩,⟨Z3677,Z7110,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4018 u109 109),Z7297,(R u65 Z63 65)⟩,⟨Z799,Z5221,Z799,Z799⟩,⟨Z1659,(R (R Z5841 u114 114) u124 124),Z1659,Z1659⟩,⟨(R u121 Z2961 121),Z6741,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4426 u96 96),(R Z7580 u88 88),(R u71 Z319 71)⟩,⟨Z1032,(R Z5374 u109 109),Z1032,Z1032⟩,⟨Z1903,Z6104,Z1903,Z1903⟩,⟨Z3341,(R Z6847 u119 119),Z3341,Z3341⟩⟩,⟨⟨Z489,(R Z4667 u124 124),Z489,Z489⟩,⟨(R u121 Z1270 121),(R (R Z5527 u100 100) u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2177 108),Z6310,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3547,(R Z6985 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z621,(R Z4857 u124 124),Z621,Z621⟩,⟨Z1407,(R (R Z5632 u96 96) u114 114),Z1407,Z1407⟩,⟨(R u104 Z2482 104),(R Z6522 u88 88),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3741,(R Z7151 u119 119),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4203 u96 96),Z7362,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z847 65),(R Z5243 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,Z5964,Z1712,Z1712⟩,⟨(R u57 Z3034 57),(R Z6763 u119 119),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4448 u96 96) u114 114),(R Z7617 u119 119),(R u71 Z361 71)⟩,⟨Z1075,Z5422,Z1075,Z1075⟩,⟨(R u104 Z1963 104),Z6148,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3388,Z6888,Z3388,Z3388⟩⟩,⟨⟨Z523,Z4736,Z523,Z523⟩,⟨Z1317,(R (R Z5575 u114 114) u124 124),Z1317,Z1317⟩,⟨(R u108 Z2225 108),(R Z6360 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3593,Z7045,Z3593,Z3593⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4935 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5670 u100 100) u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6574,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3791,Z7192,Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R Z7227 u88 88),(R u1 Z18 1)⟩,⟨Z703,(R (R Z4989 u96 96) u124 124),Z703,Z703⟩,⟨Z1554,(R Z5752 u124 124),Z1554,Z1554⟩,⟨(R Z2770 u118 118),(R Z6670 u119 119),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨Z247,(R Z4292 u114 114),(R (R Z7443 u88 88) u119 119),Z247⟩,⟨(R u84 Z904 84),Z5309,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1771,Z6008,Z1771,Z1771⟩,⟨(R u64 Z3221 64),Z6799,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4514,Z7735,(R u65 Z430 65)⟩,⟨(R u7 Z1135 7),(R Z5462 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2071 104),Z6210,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3451,Z6914,Z3451,Z3451⟩⟩,⟨⟨(R Z571 u44 44),(R Z4800 u96 96),(R Z571 u44 44),(R Z571 u44 44)⟩,⟨Z1362,(R (R Z5600 u96 96) u109 109),Z1362,Z1362⟩,⟨(R (R Z2320 u46 46) u61 61),Z6418,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3656,Z7076,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z35,Z3973,Z7262,Z35⟩,⟨Z772,(R (R Z5049 u115 115) u124 124),Z772,Z772⟩,⟨(R Z1605 u79 79),(R Z5810 u115 115),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6728,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z296,(R Z4390 u109 109),Z7494,Z296⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5341 u96 96),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z6060 u88 88),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨Z3320,(R Z6829 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z472,Z4619,Z472,Z472⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5508 u124 124),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2136,Z6266,Z2136,Z2136⟩,⟨Z3505,Z6939,Z3505,Z3505⟩⟩,⟨⟨(R u108 Z588 108),(R Z4834 u96 96),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1390,(R Z5618 u96 96),Z1390,Z1390⟩,⟨Z2427,Z6472,Z2427,Z2427⟩,⟨Z3712,(R Z7121 u88 88),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4043 u124 124),Z7301,(R u65 Z67 65)⟩,⟨(R (R Z807 u79 79) u96 96),(R Z5230 u115 115),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u1 Z1674 1),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6748,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4431 u96 96),Z7590,(R u71 Z326 71)⟩,⟨Z1047,(R Z5388 u124 124),Z1047,Z1047⟩,⟨(R Z1922 u109 109),Z6114,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z3355,(R Z6855 u119 119),Z3355,Z3355⟩⟩,⟨⟨Z493,(R (R Z4688 u114 114) u124 124),Z493,Z493⟩,⟨(R u121 Z1277 121),Z5538,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,Z6322,Z2204,Z2204⟩,⟨Z3564,Z6994,Z3564,Z3564⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z4874 u124 124),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R Z1420 u20 20),(R Z5637 u96 96),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6534,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3757,(R Z7162 u119 119),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z159,Z4226,Z7398,Z159⟩,⟨(R u65 Z854 65),(R Z5266 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,Z5972,Z1724,Z1724⟩,⟨(R (R Z3069 u115 115) u124 124),Z6772,(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4453 u96 96),Z7645,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1082,(R Z5426 u115 115),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6174,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3413,Z6892,Z3413,Z3413⟩⟩,⟨⟨(R Z541 u79 79),(R Z4749 u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1328,(R Z5580 u115 115),Z1328,Z1328⟩,⟨Z2241,Z6370,Z2241,Z2241⟩,⟨Z3606,(R Z7052 u119 119),Z3606,Z3606⟩⟩,⟨⟨Z681,(R Z4950 u124 124),Z681,Z681⟩,⟨Z1481,(R (R Z5691 u100 100) u124 124),Z1481,Z1481⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6600 u119 119),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3806,Z7199,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R Z7238 u88 88),(R u65 Z22 65)⟩,⟨(R u7 Z713 7),(R Z5010 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1566,(R Z5768 u114 114),Z1566,Z1566⟩,⟨Z2839,Z6713,Z2839,Z2839⟩⟩,⟨⟨Z270,(R Z4308 u124 124),Z7447,Z270⟩,⟨Z928,Z5317,Z928,Z928⟩,⟨Z1787,(R Z6028 u119 119),Z1787,Z1787⟩,⟨(R (R Z3259 u119 119) u128 128),Z6809,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z441,(R Z4547 u124 124),Z7748,Z441⟩,⟨(R u7 Z1143 7),(R Z5476 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R Z6230 u119 119),Z2083,Z2083⟩,⟨Z3458,Z6922,Z3458,Z3458⟩⟩,⟨⟨Z575,(R Z4813 u96 96),Z575,Z575⟩,⟨Z1368,(R Z5604 u96 96),Z1368,Z1368⟩,⟨(R u126 Z2391 126),Z6428,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3665,Z7095,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3988,Z7269,(R u1 Z39 1)⟩,⟨Z777,(R Z5195 u96 96),Z777,Z777⟩,⟨Z1614,(R (R (R Z5826 u109 109) u114 114) u124 124),Z1614,Z1614⟩,⟨(R u121 Z2952 121),Z6733,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4407,Z7522,(R u7 Z304 7)⟩,⟨(R u84 Z1010 84),(R Z5345 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1879,Z6072,Z1879,Z1879⟩,⟨Z3324,(R Z6833 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z480,(R (R Z4643 u109 109) u124 124),Z480,Z480⟩,⟨(R u57 Z1239 57),(R Z5512 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6284,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3521,Z6963,Z3521,Z3521⟩⟩,⟨⟨(R u108 Z592 108),(R Z4839 u100 100),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1394,(R (R Z5623 u96 96) u124 124),Z1394,Z1394⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z6496 u88 88),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3718,Z7129,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4072 u96 96),Z7324,(R u65 Z71 65)⟩,⟨(R u1 Z814 1),(R (R Z5235 u96 96) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5865 u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z3020 57),Z6752,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4438 u96 96) u109 109),Z7597,(R (R u71 Z333 71) u79 79)⟩,⟨Z1054,(R Z5407 u114 114),Z1054,Z1054⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6126 u88 88),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3373,Z6863,Z3373,Z3373⟩⟩,⟨⟨Z500,(R (R Z4704 u115 115) u124 124),Z500,Z500⟩,⟨Z1290,(R Z5557 u124 124),Z1290,Z1290⟩,⟨(R Z2213 u44 44),Z6340,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3570,Z7010,Z3570,Z3570⟩⟩,⟨⟨Z652,Z4888,Z652,Z652⟩,⟨(R u84 Z1434 84),(R (R Z5642 u96 96) u114 114),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2507,Z6546,Z2507,Z2507⟩,⟨Z3776,Z7179,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4240,Z7403,(R Z166 u20 20)⟩,⟨Z869,(R (R Z5287 u109 109) u115 115),Z869,Z869⟩,⟨Z1743,Z5980,Z1743,Z1743⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6782 u88 88),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4461 u96 96) u124 124),Z7661,(R u1 Z392 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5432 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z6182,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3425,Z6898,Z3425,Z3425⟩⟩,⟨⟨Z546,Z4784,Z546,Z546⟩,⟨Z1338,(R (R Z5587 u96 96) u100 100),Z1338,Z1338⟩,⟨(R u108 Z2281 108),Z6380,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3612,Z7058,Z3612,Z3612⟩⟩,⟨⟨Z687,(R Z4971 u109 109),Z687,Z687⟩,⟨Z1496,(R (R Z5707 u100 100) u124 124),Z1496,Z1496⟩,⟨(R Z2634 u52 52),Z6618,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3821,(R Z7204 u88 88),Z3821,Z3821⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40502 ok40502)
