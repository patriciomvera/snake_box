import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s23770 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13422911574) (lf 57349) (lf 57349)) (node (lf 87046200935750735069642768) (lf 109964048416832) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127007486189767) (lf 7674737324360576057356) (lf 127007486189767) (lf 127007486189767)) (node (lf 3318163) (lf 8191291226307494019142) (lf 3318163) (lf 3318163))) (node (node (lf 900803498022609030) (lf 139653412872318) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 90068884478223274941366282) (lf 16643784790) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912791167120) (lf 6272613643467817746454) (lf 114912791167120) (lf 114912791167120)) (lf 3473717)) (node (node (lf 10805715081) (lf 13422510108) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 5682263782215928414216) (lf 1466419) (lf 1466419)) (node (lf 7181459523) (lf 909828290133966874) (lf 7181459523) (lf 7181459523)) (lf 3219847)) (node (node (lf 88520954912905) (lf 128649974693940) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356244535) (lf 999900281473581064) (lf 35738356244535) (lf 35738356244535)) (node (lf 9372022478413690945710) (lf 972878685722574886) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 94567328825388))) (node (node (node (lf 1597573) (lf 16643620875) (lf 1597573) (lf 1597573)) (node (lf 6644097059) (lf 13422559308) (lf 6644097059) (lf 6644097059)) (node (lf 936859236700815496) (lf 8191029990041315360788) (lf 936859236700815496) (lf 936859236700815496)) (lf 3211535)) (node (node (lf 80999653353768227677749252) (lf 1053925882802372632) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964941) (lf 139654620758106) (lf 59926403964941) (lf 59926403964941)) (node (lf 48934106488855) (lf 7453232285785140805654) (lf 48934106488855) (lf 48934106488855)) (lf 3440961)) (node (node (lf 14161207443) (lf 16643735580) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680279) (lf 7010438362724686807048) (lf 34638307680279) (lf 34638307680279)) (node (lf 131407143526599) (lf 8191093047033168429088) (lf 131407143526599) (lf 131407143526599)) (lf 16644136967)) (node (node (lf 50031738724379) (lf 136355146186804) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911309471) (lf 8781650052977196253192) (lf 105015911309471) (lf 105015911309471)) (node (lf 2023651) (lf 999900283755282474) (lf 2023651) (lf 2023651)) (lf 16644104244))) (node (node (node (lf 4630585349) (lf 6443188235) (lf 4630585349) (lf 4630585349)) (node (lf 94569074278532) (lf 128656283091034) (lf 94569074278532) (lf 94569074278532)) (node (lf 12249124497688531386436) (lf 8191075026037589147668) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 3326231)) (node (node (lf 81605370723245044590002182) (lf 1053952274168889368) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 936830094205911060) (lf 4228259887) (lf 4228259887)) (node (lf 12765696389844703002650) (lf 7453340372176197894166) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3457357)) (node (node (lf 47832447000599) (lf 126457260376108) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 7453205256490795139080) (lf 135801968320663) (lf 135801968320663)) (node (lf 109412288176133265261609034) (lf 6272640672762163413028) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 136349643497496)) (node (node (lf 1279039888305586188) (lf 1053942375476985910) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691323553) (lf 8781316788803793485836) (lf 106115691323553) (lf 106115691323553)) (node (lf 17114783927) (lf 8191264192615101841456) (lf 17114783927) (lf 17114783927)) (lf 1053942377691824182))) (node (node (node (lf 73735) (lf 16644104288) (lf 73735) (lf 73735)) (node (lf 319525) (lf 16643702860) (lf 319525) (lf 319525)) (node (lf 14966989007) (lf 7453376399873705295892) (lf 14966989007) (lf 14966989007)) (lf 3277089)) (node (node (lf 1187857) (lf 1143997876692320280) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 999910175803162698) (lf 16040452263) (lf 16040452263)) (node (lf 105785658223678075989245982) (lf 828750302701420570) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3408225)) (node (node (lf 48930482233367) (lf 109964048203828) (lf 48930482233367) (lf 48930482233367)) (node (lf 1531963) (lf 7969741112153366380552) (lf 1531963) (lf 1531963)) (node (lf 1957999) (lf 909828290805055524) (lf 1957999) (lf 1957999)) (lf 6040027147)) (node (node (lf 10671579287) (lf 136352865140794) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 828750301761896460) (lf 15235342531) (lf 15235342531)) (node (lf 14093884496544902398014) (lf 999913478834339920) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 105558217064459)))) (node (node (node (node (lf 548869) (lf 15302459527) (lf 548869) (lf 548869)) (node (lf 106113677861009) (lf 125357211091008) (lf 106113677861009) (lf 106113677861009)) (node (lf 1035941177349128326) (lf 8191291194421656813580) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 3383707) (lf 8781623067663315697738) (lf 3383707) (lf 3383707))) (node (node (lf 352267) (lf 136355146457194) (lf 352267) (lf 352267)) (node (lf 102815948431523) (lf 16644882518) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839151171) (lf 7453205264187376533526) (lf 5839151171) (lf 5839151171)) (lf 3424567)) (node (node (lf 14027071633) (lf 139651399532572) (lf 14027071633) (lf 14027071633)) (node (lf 3959840803) (lf 6493920521460625080328) (lf 3959840803) (lf 3959840803)) (node (lf 15369789635) (lf 7453376403172240179226) (lf 15369789635) (lf 15369789635)) (lf 3441021)) (node (node (lf 101715631349897) (lf 16643735604) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956063) (lf 8191210127429340741640) (lf 69823350956063) (lf 69823350956063)) (node (lf 909361) (lf 8191210143922015158310) (lf 909361) (lf 909361)) (lf 126455381057580))) (node (node (node (lf 1597575) (lf 9328869462) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 16644636748) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 7453178241490100633620) (lf 1663051) (lf 1663051)) (lf 3326223)) (node (node (lf 774698310208405636) (lf 1035927980054331416) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11068532859376786292748) (lf 139653412798560) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 103367511432038939215052822) (lf 828759098526138390) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3547567)) (node (node (lf 1220629) (lf 16644866076) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 8191029983444245594120) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135805726941351) (lf 7453232291282698944544) (lf 135805726941351) (lf 135805726941351)) (lf 83572212269080)) (node (node (lf 85232590957989897410068490) (lf 900825490804703286) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9371810785588751548590) (lf 6051198665889813790732) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1859763) (lf 7674755355251759988778) (lf 1859763) (lf 1859763)) (lf 864791188308672523))) (node (node (node (lf 2483200005) (lf 128649974726667) (lf 2483200005) (lf 2483200005)) (node (lf 125355869642884) (lf 15436677216) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465227) (lf 6272640663966070390804) (lf 5436465227) (lf 5436465227)) (lf 3244315)) (node (node (lf 1433745) (lf 136349643014168) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 936833392740794394) (lf 7449468971) (lf 7449468971)) (node (lf 1826911) (lf 7674737329858134196246) (lf 1826911) (lf 1826911)) (lf 3424599)) (node (node (lf 84023517546408279848181766) (lf 94564443177004) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076626847213796245654) (lf 6272631650169745866760) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 129207851638955) (lf 7453232293481722200100) (lf 129207851638955) (lf 129207851638955)) (lf 3489890315)) (node (node (lf 4228128799) (lf 136351656394806) (lf 4228128799) (lf 4228128799)) (node (lf 106115624206496) (lf 7674521151578461880332) (lf 106115624206496) (lf 106115624206496)) (node (lf 16712122552) (lf 909831590682116158) (lf 16712122552) (lf 16712122552)) (lf 864793392365174842))) (node (node (node (lf 1122439) (lf 139646433230859) (lf 1122439) (lf 1122439)) (node (lf 3288637449) (lf 16643735628) (lf 3288637449) (lf 3288637449)) (node (lf 16040714443) (lf 8191264177221939052564) (lf 16040714443) (lf 16040714443)) (lf 3457321)) (node (node (lf 5435957261) (lf 136354878128152) (lf 5435957261) (lf 5435957261)) (node (lf 401453) (lf 1071978764957499486) (lf 401453) (lf 401453)) (node (lf 139652943691934) (lf 6125057707475405668378) (lf 139652943691934) (lf 139652943691934)) (lf 3391851)) (node (node (lf 48929945329673) (lf 13422477364) (lf 48929945329673) (lf 48929945329673)) (node (lf 11585104751532957909034) (lf 7305676339897124077576) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 13503584176538449985582) (lf 8191291207615796346916) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 15435268107)) (node (node (lf 14966579351) (lf 136351924830266) (lf 14966579351) (lf 14966579351)) (node (lf 15369543875) (lf 7453223273088327909388) (lf 15369543875) (lf 15369543875)) (node (lf 140204243271870) (lf 7453376422963449479230) (lf 140204243271870) (lf 140204243271870)) (lf 105559156588555)))) (node (node (node (node (lf 286739) (lf 16644636811) (lf 286739) (lf 286739)) (node (lf 105563922088080) (lf 126456722833472) (lf 105563922088080) (lf 105563922088080)) (node (lf 119311039013063) (lf 6124994653782087483412) (lf 119311039013063) (lf 119311039013063)) (lf 3260681)) (node (node (lf 1400971) (lf 837753097467166744) (lf 1400971) (lf 1400971)) (node (lf 6862972516324592599178) (lf 16643784794) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564352197) (lf 6493992586751244533782) (lf 14564352197) (lf 14564352197)) (lf 3522875)) (node (node (lf 1812111379) (lf 16643620892) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 8191020976244990836744) (lf 12282388627) (lf 12282388627)) (node (lf 15504007331) (lf 7969903251635556663322) (lf 15504007331) (lf 15504007331)) (lf 3359103)) (node (node (lf 7969714099905612644488) (lf 128649974775860) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 96114251527134608856825886) (lf 8191246156226359771144) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 958547) (lf 7969903258232626429990) (lf 958547) (lf 958547)) (lf 13422198795))) (node (node (node (lf 1335443) (lf 15436144726) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 15302459478) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 6272613642368306118676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3195157)) (node (node (lf 139275) (lf 1116994972370288664) (lf 139275) (lf 139275)) (node (lf 96768634470564) (lf 139654621593726) (lf 96768634470564) (lf 96768634470564)) (node (lf 1549291054346977304) (lf 855785094336987158) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3227975)) (node (node (lf 83417800140907063963435012) (lf 1026920782141767724) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015777091751) (lf 828747002958528520) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108016365720846502) (lf 909828290536620064) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 109961364463640)) (node (node (lf 837756402512576650) (lf 109963377295414) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9371806279240076607646) (lf 828743704692031500) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2023543) (lf 909828291610361904) (lf 2023543) (lf 2023543)) (lf 100061598367751))) (node (node (node (lf 11074084997) (lf 16644137050) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298467) (lf 16644866248) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 7969741118750436147220) (lf 5302214727) (lf 5302214727)) (lf 3375389)) (node (node (lf 1695883) (lf 1143997876692238360) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 999889285082234916) (lf 11879702699) (lf 11879702699)) (node (lf 53332690001999) (lf 8191264178321450680342) (lf 53332690001999) (lf 53332690001999)) (lf 3440987)) (node (node (lf 819738705199775878) (lf 125355869077548) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 136902151184567) (lf 7453223270889304653832) (lf 136902151184567) (lf 136902151184567)) (node (lf 129207784521898) (lf 7453250307880231714852) (lf 129207784521898) (lf 129207784521898)) (lf 102258473926667)) (node (node (lf 6375596059) (lf 136354878373942) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 828747003226963980) (lf 5033746499) (lf 5033746499)) (node (lf 1007723) (lf 999906881764573252) (lf 1007723) (lf 1007723)) (lf 125356808953914))) (node (node (node (lf 1122313) (lf 128658162409578) (lf 1122313) (lf 1122313)) (node (lf 1333091880531165192) (lf 16644866124) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 1712209) (lf 6051225692985136201750) (lf 1712209) (lf 1712209)) (lf 3260715)) (node (node (lf 3288604689) (lf 6040223772) (lf 3288604689) (lf 3288604689)) (node (lf 4362477585) (lf 5903588682303826657288) (lf 4362477585) (lf 4362477585)) (node (lf 53332690018337) (lf 828753601236353050) (lf 53332690018337) (lf 53332690018337)) (lf 3309935)) (node (node (lf 84122774184073) (lf 15436677172) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911211163) (lf 7010555456314998652936) (lf 105015911211163) (lf 105015911211163)) (node (lf 140203773485231) (lf 7453250308979743342630) (lf 140203773485231) (lf 140203773485231)) (lf 16644104220)) (node (node (lf 53328528793629) (lf 136351924879418) (lf 53328528793629) (lf 53328528793629)) (node (lf 1026930679425286276) (lf 7453232280287582666764) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 3162371) (lf 7969903271426765963326) (lf 3162371) (lf 3162371)) (lf 126456722620427)))) (node (node (node (node (lf 1106053) (lf 15435661323) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 136354878455872) (lf 2617548835) (lf 2617548835)) (node (lf 119310502109321) (lf 7010438369321756573716) (lf 119310502109321) (lf 119310502109321)) (lf 3244301)) (node (node (lf 42333143965709) (lf 900814493674995736) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131685) (lf 16644866138) (lf 26941055131685) (lf 26941055131685)) (node (lf 118761350267028) (lf 8191093041535610290198) (lf 118761350267028) (lf 118761350267028)) (lf 3309887)) (node (node (lf 82814444134824463330082835) (lf 6443188252) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1387172460461703204) (lf 6124994647185017716744) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15369781412) (lf 6125057710773940551712) (lf 15369781412) (lf 15369781412)) (lf 3473791)) (node (node (lf 7969822190145161560200) (lf 16644866100) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 140200686117051) (lf 8191264170624869285896) (lf 140200686117051) (lf 140200686117051)) (node (lf 1007667) (lf 7231916403891613597738) (lf 1007667) (lf 1007667)) (lf 9060433972))) (node (node (node (lf 1089541) (lf 16644137046) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 139651399532630) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 7305631310497920057364) (lf 44535388921925) (lf 44535388921925)) (lf 3211543)) (node (node (lf 385035) (lf 109961364062232) (lf 385035) (lf 385035)) (node (lf 96768634421388) (lf 909801899774525448) (lf 96768634421388) (lf 96768634421388)) (node (lf 136903761928345) (lf 972878684648833046) (lf 136903761928345) (lf 136903761928345)) (lf 3195211)) (node (node (lf 17044108140563) (lf 9371810775139363586092) (lf 17044108140563) (lf 17044108140563)) (node (lf 135802102669463) (lf 8191047997842755108872) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076870067985174806694) (lf 7674755349754201849888) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 83568923705355)) (node (node (lf 18143888187405) (lf 126457260458038) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028256) (lf 7453151215494289850380) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114800375) (lf 7453367408067613327408) (lf 17114800375) (lf 17114800375)) (lf 100062001020939))) (node (node (node (lf 13221601413) (lf 15301927008) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652230) (lf 139653413404798) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 8781442893991406600212) (lf 7449731143) (lf 7449731143)) (lf 3522845)) (node (node (lf 1433759) (lf 1143997876692271128) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 1071953476592713776) (lf 11745452199) (lf 11745452199)) (node (lf 69825364451415) (lf 8781650060673777647638) (lf 69825364451415) (lf 69825364451415)) (lf 3277151)) (node (node (lf 18143619768341) (lf 125356539822132) (lf 18143619768341) (lf 18143619768341)) (node (lf 136352328261814) (lf 828753600028393480) (lf 136352328261814) (lf 136352328261814)) (node (lf 7315742765) (lf 7453277329477995986980) (lf 7315742765) (lf 7315742765)) (lf 13422911516)) (node (node (lf 10805829787) (lf 109963645730874) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 8191048000041778364428) (lf 14161584323) (lf 14161584323)) (node (lf 2089087) (lf 936859785516154954) (lf 2089087) (lf 2089087)) (lf 136351925231674))) (node (node (node (lf 684626317392527492) (lf 128658296627306) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 58827831877675) (lf 15301558358) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510223437) (lf 7453178242589612261398) (lf 6510223437) (lf 6510223437)) (lf 3506477)) (node (node (lf 9731940489) (lf 100061598367772) (lf 9731940489) (lf 9731940489)) (node (lf 105564995961004) (lf 7010393326728413020168) (lf 105564995961004) (lf 105564995961004)) (node (lf 1585320401457315872) (lf 8191102050933888303130) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424627)) (node (node (lf 119307817394327) (lf 128649974612020) (lf 119307817394327) (lf 119307817394327)) (node (lf 104466155389082) (lf 7969786148149640167432) (lf 104466155389082) (lf 104466155389082)) (node (lf 1144045712696983726) (lf 7453277330577507614758) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 139646432673803)) (node (node (lf 53330676293661) (lf 136354878406714) (lf 53330676293661) (lf 53330676293661)) (node (lf 1468216364241534982) (lf 909828289194442764) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 3227907) (lf 7674737355146901635140) (lf 3227907) (lf 3227907)) (lf 136352327884864))))) (node (node (node (node (node (lf 90117) (lf 13422878810) (lf 90117) (lf 90117)) (node (lf 87046201075363972919820312) (lf 125357748912192) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 927851487757353094) (lf 7674755338759085572108) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 3350935) (lf 8191327255104513048646) (lf 3350935) (lf 3350935))) (node (node (lf 1138699) (lf 139653412798475) (lf 1138699) (lf 1138699)) (node (lf 90068884532267570048622602) (lf 15436906582) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027391120) (lf 828750302432985110) (lf 14027391120) (lf 14027391120)) (lf 3506485)) (node (node (lf 11879456905) (lf 15302459420) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 5903624711100845686792) (lf 3691421747) (lf 3691421747)) (node (lf 7181459491) (lf 999900282681540634) (lf 7181459491) (lf 7181459491)) (lf 3375485)) (node (node (lf 101715631349909) (lf 139646433148980) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823350956091) (lf 1071957875511640072) (lf 69823350956091) (lf 69823350956091)) (node (lf 7449976913) (lf 999900283486847014) (lf 7449976913) (lf 7449976913)) (lf 94567328858156))) (node (node (node (lf 1138823) (lf 16644137036) (lf 1138823) (lf 1138823)) (node (lf 6644129827) (lf 15302459468) (lf 6644129827) (lf 6644129827)) (node (lf 972888033719779464) (lf 6051225691885624573972) (lf 972888033719779464) (lf 972888033719779464)) (lf 3244303)) (node (node (lf 81000833945388945089052676) (lf 136349642817560) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 16644866144) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834326425623) (lf 7969741119849947774998) (lf 47834326425623) (lf 47834326425623)) (lf 3473729)) (node (node (lf 12013756563) (lf 139646433181724) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 7453160220494521352200) (lf 34638307581975) (lf 34638307581975)) (node (lf 131407143526567) (lf 6272640670563140157472) (lf 131407143526567) (lf 131407143526567)) (lf 16644104203)) (node (node (lf 85231410240267290920763402) (lf 1144042956669141044) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551866551) (lf 5534689831825006821388) (lf 140200551866551) (lf 140200551866551)) (node (lf 2023635) (lf 7453340383171314171946) (lf 2023635) (lf 2023635)) (lf 16644137012))) (node (node (node (lf 1409392645) (lf 9328918618) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642914) (lf 16644636762) (lf 125355869642914) (lf 125355869642914)) (node (lf 12249124497688531386380) (lf 6125057704176870785044) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3408153)) (node (node (lf 1187979) (lf 136352864862232) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 909809595953266710) (lf 7449485359) (lf 7449485359)) (node (lf 12765696389844702937114) (lf 7969849206241004863510) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3490125)) (node (node (lf 47832447049751) (lf 136352865026092) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 7969714090555602108424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 109412288176133265261609002) (lf 6494001601647080685604) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 1143997877296545816)) (node (node (lf 1302559) (lf 136351656280118) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 5682272791614206427148) (lf 106115288670369) (lf 106115288670369)) (node (lf 16577781943) (lf 8781560002974881234992) (lf 16577781943) (lf 16577781943)) (lf 136351656763446))) (node (node (node (lf 188423) (lf 16643784715) (lf 188423) (lf 188423)) (node (lf 3288653833) (lf 6443188300) (lf 3288653833) (lf 3288653833)) (node (lf 16040730831) (lf 8191246162823429537812) (lf 16040730831) (lf 16040730831)) (lf 3227943)) (node (node (lf 1140957193) (lf 1053967667331678232) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 999913474338046032) (lf 16040583343) (lf 16040583343)) (node (lf 17047478478) (lf 7010483408616565243930) (lf 17047478478) (lf 17047478478)) (lf 3440993)) (node (node (lf 48929945346057) (lf 105559156588596) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576115739) (lf 6494019600652427411464) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523735147) (lf 7453340379872779288612) (lf 8523735147) (lf 8523735147)) (lf 9328869404)) (node (node (lf 12819095707) (lf 102260621803578) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 7453205258689818394636) (lf 14161633475) (lf 14161633475)) (node (lf 140204310388927) (lf 999917876880851032) (lf 140204310388927) (lf 140204310388927)) (lf 105562176667712)))) (node (node (node (node (lf 155659) (lf 15436677255) (lf 155659) (lf 155659)) (node (lf 864779649745617040) (lf 105559156768832) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 114912455614661) (lf 8191327223218675843084) (lf 114912455614661) (lf 114912455614661)) (node (lf 3178761) (lf 8191327260602071187536) (lf 3178761) (lf 3178761))) (node (node (lf 614411) (lf 139654620831870) (lf 614411) (lf 614411)) (node (lf 129204227498147) (lf 139654620758102) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839151123) (lf 7969714098252183502870) (lf 5839151123) (lf 5839151123)) (lf 3359035)) (node (node (lf 14027202705) (lf 6040420380) (lf 14027202705) (lf 14027202705)) (node (lf 3959840787) (lf 828743704423596040) (lf 3959840787) (lf 3959840787)) (node (lf 15369789603) (lf 7674737332057157451802) (lf 15369789603) (lf 15369789603)) (lf 3473789)) (node (node (lf 119309428072601) (lf 139646433181748) (lf 119309428072601) (lf 119309428072601)) (node (lf 69823216705591) (lf 8781505937789120135176) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449747505) (lf 7453367402570055188518) (lf 7449747505) (lf 7449747505)) (lf 136350985707564))) (node (node (node (lf 1204363) (lf 6443155467) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 139651399532620) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 7674539170375017906196) (lf 58829979623499) (lf 58829979623499)) (lf 3457297)) (node (node (lf 79174300680324) (lf 900822190256504856) (lf 79174300680324) (lf 79174300680324)) (node (lf 11068532859376786243596) (lf 139654620758112) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 103367511432038389123694614) (lf 7453277321781414592534) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3195205)) (node (node (lf 29139004465171) (lf 16644882460) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091763) (lf 5903651732698609958920) (lf 105015777091763) (lf 105015777091763)) (node (lf 131407143297191) (lf 8191102054232423186464) (lf 131407143297191) (lf 131407143297191)) (lf 819738704393715736)) (node (node (lf 86871821664394) (lf 864791190053584950) (lf 86871821664394) (lf 86871821664394)) (node (lf 9371810785588751548574) (lf 6124985642184786214924) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1728691) (lf 7969903260431649685546) (lf 1728691) (lf 1728691)) (lf 100064618528822))) (node (node (node (lf 4630683653) (lf 16643735559) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 16644636768) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 6494001592850987663380) (lf 5436465223) (lf 5436465223)) (lf 3277083)) (node (node (lf 1695889) (lf 83568924213272) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 999883787524096026) (lf 4228243495) (lf 4228243495)) (node (lf 53332690034775) (lf 8191246163922941165590) (lf 53332690034775) (lf 53332690034775)) (lf 3342681)) (node (node (lf 84023517546408279781031942) (lf 125355869028396) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 6493992579054663139336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 130857656139978) (lf 7674593222366639472676) (lf 130857656139978) (lf 130857656139978)) (lf 9328558108)) (node (node (lf 6375612447) (lf 125356540166198) (lf 6375612447) (lf 6375612447)) (node (lf 869299194036617376) (lf 6051225687487578062860) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 136905708208312) (lf 972881985465417790) (lf 136905708208312) (lf 136905708208312)) (lf 102263910219834))) (node (node (node (lf 1237127) (lf 139647305891936) (lf 1237127) (lf 1237127)) (node (lf 401445) (lf 15301607500) (lf 401445) (lf 401445)) (node (lf 14966972615) (lf 8781559987581718446100) (lf 14966972615) (lf 14966972615)) (lf 3162411)) (node (node (lf 2214731785) (lf 94564040146972) (lf 2214731785) (lf 2214731785)) (node (lf 4362477613) (lf 5460866824533992112136) (lf 4362477613) (lf 4362477613)) (node (lf 139652943691934) (lf 6493992588950267789338) (lf 139652943691934) (lf 139652943691934)) (lf 3457387)) (node (node (lf 48930482233353) (lf 13422510132) (lf 48930482233353) (lf 48930482233353)) (node (lf 11585104751532957909018) (lf 7453250292487068925960) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140203773485287) (lf 8191327236412815376420) (lf 140203773485287) (lf 140203773485287)) (lf 15436177436)) (node (node (lf 14966841503) (lf 1144016568389943354) (lf 14966841503) (lf 14966841503)) (node (lf 15369576645) (lf 6272640659568023879692) (lf 15369576645) (lf 15369576645)) (node (lf 140204243140798) (lf 7969885257028256448574) (lf 140204243140798) (lf 140204243140798)) (lf 105562445135936)))) (node (node (node (node (lf 548883) (lf 139651399606398) (lf 548883) (lf 548883)) (node (lf 864779649745617040) (lf 1053947873035239488) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 114912455614601) (lf 6272568606372032331796) (lf 114912455614601) (lf 114912455614601)) (lf 3326217)) (node (node (lf 1663115) (lf 109961363554328) (lf 1663115) (lf 1663115)) (node (lf 8633859947400709554314) (lf 139646433230938) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1777861) (lf 7305649325995941199894) (lf 1777861) (lf 1777861)) (lf 3211583)) (node (node (lf 1812127763) (lf 6040502300) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 5682272789415183171592) (lf 12550824099) (lf 12550824099)) (node (lf 15772442787) (lf 8191264180520473935898) (lf 15772442787) (lf 15772442787)) (lf 3383707)) (node (node (lf 7969822190145161576596) (lf 16643784756) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 96114251522628260181950494) (lf 8781541966586139164680) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 958515) (lf 8191264187117543702566) (lf 958515) (lf 958515)) (lf 13422911540))) (node (node (node (lf 1597587) (lf 15436177494) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 15436677206) (lf 12013887651) (lf 12013887651)) (node (lf 113263322349706) (lf 6493974571253223391252) (lf 113263322349706) (lf 113263322349706)) (lf 3227925)) (node (node (lf 253969) (lf 900825488791437336) (lf 253969) (lf 253969)) (node (lf 792728653582860428) (lf 136355147202666) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16711885001) (lf 891813891356016662) (lf 16711885001) (lf 16711885001)) (lf 3260743)) (node (node (lf 10182728842672787832836) (lf 864785692495446060) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015777091735) (lf 7010456377123196321800) (lf 105015777091735) (lf 105015777091735)) (node (lf 1071983720075411622) (lf 999900283084193824) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 83571944112152)) (node (node (lf 18143888236565) (lf 109963377328182) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 7010429357724455305228) (lf 1581121) (lf 1581121)) (node (lf 8523800663) (lf 972878686393663536) (lf 8523800663) (lf 8523800663)) (lf 100064618561590))) (node (node (node (lf 13221568645) (lf 139647037456474) (lf 13221568645) (lf 13221568645)) (node (lf 819750800901554310) (lf 139653279187070) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 7453250299084138692628) (lf 6375989323) (lf 6375989323)) (lf 3440925)) (node (node (lf 1302663) (lf 83569326899224) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 909818392046288934) (lf 11879702695) (lf 11879702695)) (node (lf 69825498701911) (lf 8781559988681230073878) (lf 69825498701911) (lf 69825498701911)) (lf 3473755)) (node (node (lf 819742003801809030) (lf 136354744074284) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 136901614297241) (lf 7674584199774221926408) (lf 136901614297241) (lf 136901614297241)) (node (lf 1071985919098699946) (lf 828759099465662500) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 102263909990428)) (node (node (lf 4228112407) (lf 1144040761404145718) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 7010456379322219577356) (lf 6644359235) (lf 6644359235)) (node (lf 1007707) (lf 909835988728627270) (lf 1007707) (lf 1007707)) (lf 126456319918091))) (node (node (node (lf 1677860873) (lf 16644866183) (lf 1677860873) (lf 1677860873)) (node (lf 1400875) (lf 139653278580812) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 6125012669280108625942) (lf 53331750412365) (lf 53331750412365)) (lf 3309867)) (node (node (lf 5436088337) (lf 15301247004) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 6051162634893771505672) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332689952801) (lf 7010510430214329516058) (lf 53332689952801) (lf 53332689952801)) (lf 3457393)) (node (node (lf 101715094462613) (lf 128656283090996) (lf 101715094462613) (lf 101715094462613)) (node (lf 102816351084699) (lf 7305703361494888349704) (lf 102816351084699) (lf 102816351084699)) (node (lf 140203773452495) (lf 8191120071929467584550) (lf 140203773452495) (lf 140203773452495)) (lf 16643227659)) (node (node (lf 35736342732825) (lf 1053967669613379642) (lf 35736342732825) (lf 35736342732825)) (node (lf 1630279) (lf 6494019602851450667020) (lf 1630279) (lf 1630279)) (node (lf 3187075) (lf 8191264200311683235902) (lf 3187075) (lf 3187075)) (lf 126456723234880)))) (node (node (node (node (lf 1138821) (lf 15436177484) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 1144040762075234368) (lf 2885984291) (lf 2885984291)) (node (lf 119311039013001) (lf 7453160227091591118868) (lf 119311039013001) (lf 119311039013001)) (lf 3260685)) (node (node (lf 24740957888517) (lf 1026915283241369624) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941055131661) (lf 139653278580826) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106587207) (lf 6494001593950499291158) (lf 48934106587207) (lf 48934106587207)) (lf 3350935)) (node (node (lf 10134659219) (lf 15301558300) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703188) (lf 6272568599774962565128) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 125909249589412) (lf 6493992592248802672672) (lf 125909249589412) (lf 125909249589412)) (lf 3506559)) (node (node (lf 1269787) (lf 139653278580788) (lf 1269787) (lf 1269787)) (node (lf 140200686117047) (lf 8781559980984648679432) (lf 140200686117047) (lf 140200686117047)) (node (lf 811091) (lf 7453277332776530870314) (lf 811091) (lf 811091)) (lf 6040223755))) (node (node (node (lf 872488965) (lf 139647037456470) (lf 872488965) (lf 872488965)) (node (lf 3557138469) (lf 13422559322) (lf 3557138469) (lf 3557138469)) (node (lf 44535388921869) (lf 7453205263087864905748) (lf 44535388921869) (lf 44535388921869)) (lf 3227927)) (node (node (lf 385031) (lf 109961364111384) (lf 385031) (lf 385031)) (node (lf 1433647) (lf 999873891919446024) (lf 1433647) (lf 1433647)) (node (lf 52232909905947) (lf 999900282413105174) (lf 52232909905947) (lf 52232909905947)) (lf 3244363)) (node (node (lf 30238247673875) (lf 109962706124844) (lf 30238247673875) (lf 30238247673875)) (node (lf 100617327796375) (lf 8781343808202534502408) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925227) (lf 8191264183819008819232) (lf 1925227) (lf 1925227)) (lf 83572212580376)) (node (node (lf 1279039888305635348) (lf 136352865108022) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926222913568) (lf 7674512144379207122956) (lf 175926222913568) (lf 175926222913568)) (node (lf 16712130791) (lf 7453376415266868084784) (lf 16712130791) (lf 16712130791)) (lf 100064887046198))) (node (node (node (lf 11074183301) (lf 15436144736) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 136355146956906) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 909828289731313684) (lf 7449862223) (lf 7449862223)) (lf 3178785)) (node (node (lf 1695903) (lf 125354526900248) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 114361558278224) (lf 12819226795) (lf 12819226795)) (node (lf 69825364451407) (lf 6051252716781923729434) (lf 69825364451407) (lf 69825364451407)) (lf 3318163)) (node (node (lf 13745439023113) (lf 1053942375476805684) (lf 13745439023113) (lf 13745439023113)) (node (lf 136351858475160) (lf 7305658325498614562824) (lf 136351858475160) (lf 136351858475160)) (node (lf 893005) (lf 7969786163542802956324) (lf 893005) (lf 893005)) (lf 5100503051)) (node (node (lf 10805829783) (lf 109963645763642) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 6051252709085342334988) (lf 15235326147) (lf 15235326147)) (node (lf 69826438225983) (lf 972888582535184458) (lf 69826438225983) (lf 69826438225983)) (lf 1144016568389681163))) (node (node (node (lf 7379382255801213173892) (lf 16644882567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831894059) (lf 128649974726742) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396644407632502292496) (lf 7674539171474529533974) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3375413)) (node (node (lf 10805715085) (lf 102260621656092) (lf 10805715085) (lf 10805715085)) (node (lf 97318457409680) (lf 7453115184498247565320) (lf 97318457409680) (lf 97318457409680)) (node (lf 1585320401457250336) (lf 828755800259641370) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3252619)) (node (node (lf 101715094462601) (lf 16643620916) (lf 101715094462601) (lf 101715094462601)) (node (lf 102816283967642) (lf 8781442887394336833544) (lf 102816283967642) (lf 102816283967642)) (node (lf 1076488969238724782) (lf 7969786164642314584102) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 139647305891868)) (node (node (lf 35736342700049) (lf 1144040761672581178) (lf 35736342700049) (lf 35736342700049)) (node (lf 1468220762288046086) (lf 999900281742016524) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 3252619) (lf 7674755370644922777670) (lf 3252619) (lf 3252619)) (lf 1144019867529101376))))) (node (node (node (node (node (lf 155653) (lf 13422911578) (lf 155653) (lf 155653)) (node (lf 87046201075363972919787536) (lf 126457260539968) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1035937878814244998) (lf 8191264172823892541452) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 3449251) (lf 8191291228506517274698) (lf 3449251) (lf 3449251))) (node (node (lf 106507) (lf 139653412905086) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 16644866134) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 7010483406417541988374) (lf 1728595) (lf 1728595)) (lf 3522869)) (node (node (lf 14026940553) (lf 15436677148) (lf 14026940553) (lf 14026940553)) (node (lf 3959857203) (lf 6051198663690790535176) (lf 3959857203) (lf 3959857203)) (node (lf 15504023779) (lf 7453340374375221149722) (lf 15504023779) (lf 15504023779)) (lf 3391869)) (node (node (lf 101715094446217) (lf 6443188276) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956087) (lf 7305766411889671651336) (lf 69823350956087) (lf 69823350956087)) (node (lf 7449976881) (lf 7305766428382346068006) (lf 7449976881) (lf 7449976881)) (lf 94564442800139))) (node (node (node (lf 1204359) (lf 9060434006) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 15436677196) (lf 11208532131) (lf 11208532131)) (node (lf 972891882211819656) (lf 6125012668180596998164) (lf 972891882211819656) (lf 972891882211819656)) (lf 3260687)) (node (node (lf 81000834017446539126980612) (lf 900819991233216536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068262641749675245580) (lf 139653278580832) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232641372183) (lf 7453250300183650320406) (lf 52232641372183) (lf 52232641372183)) (lf 3506497)) (node (node (lf 14161240211) (lf 15435825180) (lf 14161240211) (lf 14161240211)) (node (lf 65425170161687) (lf 7674521149379438624776) (lf 65425170161687) (lf 65425170161687)) (node (lf 127008828350631) (lf 6494001599448057430048) (lf 127008828350631) (lf 127008828350631)) (lf 83564762955787)) (node (node (lf 85232590831888008332066826) (lf 1035930181090885686) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551866543) (lf 5682263784414951669772) (lf 140200551866543) (lf 140200551866543)) (node (lf 2023603) (lf 7453367404769078444074) (lf 2023603) (lf 2023603)) (lf 139647037456436))) (node (node (node (lf 2483134469) (lf 15301558283) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284114751620) (lf 139651399532634) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124497688531337228) (lf 6493992585651732906004) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3162395)) (node (node (lf 1187975) (lf 1144024266716463128) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 909809596355919894) (lf 3154468903) (lf 3154468903)) (node (lf 12765696388194831515674) (lf 8191210135125922136086) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244369)) (node (node (lf 84022336846697872777953286) (lf 94564040409132) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 8191075019440519381000) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 131407411962027) (lf 828753601907441700) (lf 131407411962027) (lf 131407411962027)) (lf 1143997877564981272)) (node (node (lf 2214846491) (lf 100062001315894) (lf 2214846491) (lf 2214846491)) (node (lf 106115624272048) (lf 5903633720499123699724) (lf 106115624272048) (lf 106115624272048)) (node (lf 136905775325369) (lf 8191327243009885143088) (lf 136905775325369) (lf 136905775325369)) (lf 136351656796214))) (node (node (node (lf 319495) (lf 16644137056) (lf 319495) (lf 319495)) (node (lf 401447) (lf 15301558348) (lf 401447) (lf 401447)) (node (lf 13893198023) (lf 7674755343157132083220) (lf 13893198023) (lf 13893198023)) (lf 3260711)) (node (node (lf 2214731789) (lf 136354743910424) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 1071971068376105040) (lf 1450033) (lf 1450033)) (node (lf 14966964382) (lf 7453205266386399789082) (lf 14966964382) (lf 14966964382)) (lf 3490145)) (node (node (lf 18143619751945) (lf 125357210992692) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 828755799051681800) (lf 34638576050203) (lf 34638576050203)) (node (lf 8523735119) (lf 8191210142822503530532) (lf 8523735119) (lf 8523735119)) (lf 6442680331)) (node (node (lf 14966579355) (lf 125356808437818) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 7674566187574735667212) (lf 1613893) (lf 1613893)) (node (lf 140203773386943) (lf 1071978769453793374) (lf 140203773386943) (lf 140203773386943)) (lf 105558888153099)))) (node (node (node (node (lf 286731) (lf 15436677259) (lf 286731) (lf 286731)) (node (lf 88521290481808) (lf 105559559454784) (lf 88521290481808) (lf 88521290481808)) (node (lf 119310502125765) (lf 5682272796012252938260) (lf 119310502125765) (lf 119310502125765)) (node (lf 3211529) (lf 8781650096957661364312) (lf 3211529) (lf 3211529))) (node (node (lf 1155211) (lf 139654620864638) (lf 1155211) (lf 1155211)) (node (lf 129205167038635) (lf 15301607514) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728707) (lf 8191075027137100775446) (lf 1728707) (lf 1728707)) (lf 3391803)) (node (node (lf 1204243) (lf 15301443612) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 7453151213295266594824) (lf 12550856883) (lf 12550856883)) (node (lf 15772475619) (lf 8191246166121964421146) (lf 15772475619) (lf 15772475619)) (lf 3506557)) (node (node (lf 119309428007049) (lf 15301607476) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823216705567) (lf 7453376393276635529224) (lf 69823216705567) (lf 69823216705567)) (node (lf 663601) (lf 7453376409769309945894) (lf 663601) (lf 663601)) (lf 100064886702132))) (node (node (node (lf 1335435) (lf 9328918614) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 13422510166) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 6051252713483388846100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3424531)) (node (node (lf 94567664820362) (lf 1026922979822878744) (lf 94567664820362) (lf 94567664820362)) (node (lf 97318390292645) (lf 16644882660) (lf 97318390292645) (lf 97318390292645)) (node (lf 1777753) (lf 7969786155846221561878) (lf 1777753) (lf 1777753)) (lf 3162439)) (node (node (lf 29139004497941) (lf 94564040212524) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 6125012661583527231496) (lf 101717107957927) (lf 101717107957927)) (node (lf 135805189808295) (lf 7453250305681208459296) (lf 135805189808295) (lf 135805189808295)) (lf 837753102903230488)) (node (node (lf 102265185853578) (lf 1035933479625818166) (lf 102265185853578) (lf 102265185853578)) (node (lf 9371810785588751483038) (lf 6272559594774731063308) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 135255098540210) (lf 8191264189316566958122) (lf 135255098540210) (lf 135255098540210)) (lf 100061329932299))) (node (node (node (lf 9463472261) (lf 16644104282) (lf 9463472261) (lf 9463472261)) (node (lf 3691307043) (lf 139651399532640) (lf 3691307043) (lf 3691307043)) (node (lf 6376005711) (lf 7305658332095684329492) (lf 6376005711) (lf 6376005711)) (lf 3293467)) (node (node (lf 1302667) (lf 83569326866456) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 999887086058979360) (lf 7449468967) (lf 7449468967)) (node (lf 53332690034767) (lf 7674755344256643710998) (lf 53332690034767) (lf 53332690034767)) (lf 3359067)) (node (node (lf 6715326495144419672198) (lf 126455380656172) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 7010501413119470108680) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 130857656139946) (lf 7969741127546529169444) (lf 130857656139946) (lf 130857656139946)) (lf 100059182235659)) (node (node (lf 2080595991) (lf 136351656443958) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 6125012663782550487052) (lf 1597507) (lf 1597507)) (node (lf 16711876792) (lf 999903583229689918) (lf 16711876792) (lf 16711876792)) (lf 102260621656075))) (node (node (node (lf 1368199) (lf 15436906631) (lf 1368199) (lf 1368199)) (node (lf 303113) (lf 16643784780) (lf 303113) (lf 303113)) (node (lf 16040714439) (lf 8191327227616722354196) (lf 16040714439) (lf 16040714439)) (lf 3195179)) (node (node (lf 3288473609) (lf 125355868651548) (lf 3288473609) (lf 3288473609)) (node (lf 4362477585) (lf 5534653800828964536328) (lf 4362477585) (lf 4362477585)) (node (lf 139652943691934) (lf 7453223280784909303834) (lf 139652943691934) (lf 139652943691934)) (lf 3260783)) (node (node (lf 10330573015638421454868) (lf 13422559284) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11585104751532957843482) (lf 8191120055436793167880) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 131407411994831) (lf 828755801064947750) (lf 131407411994831) (lf 131407411994831)) (lf 128649974218763)) (node (node (lf 8191210140627843104918) (lf 125356808601658) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490495621) (lf 828753600296828940) (lf 13490495621) (lf 13490495621)) (node (lf 140203706269886) (lf 8191246185913173721150) (lf 140203706269886) (lf 140203706269886)) (lf 105559559241739)))) (node (node (node (node (lf 548899) (lf 6443073547) (lf 548899) (lf 548899)) (node (lf 105563922038928) (lf 136352327483456) (lf 105563922038928) (lf 105563922038928)) (node (lf 119310502125705) (lf 6493929535256949604372) (lf 119310502125705) (lf 119310502125705)) (lf 3178765)) (node (node (lf 1155085) (lf 125354526343192) (lf 1155085) (lf 1155085)) (node (lf 8633913991695749628042) (lf 15436906586) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1777813) (lf 7453223278585886048278) (lf 1777813) (lf 1777813)) (lf 3244351)) (node (node (lf 3422740499) (lf 6443155484) (lf 3422740499) (lf 3422740499)) (node (lf 12550824083) (lf 5903633718300100444168) (lf 12550824083) (lf 12550824083)) (node (lf 125909316706469) (lf 8781559990880253329434) (lf 125909316706469) (lf 125909316706469)) (lf 3408255)) (node (node (lf 7969822186296669536392) (lf 139646433230900) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115691405495) (lf 7674755336560062316552) (lf 106115691405495) (lf 106115691405495)) (node (lf 974947) (lf 8781559997477323096102) (lf 974947) (lf 974947)) (lf 9060401204))) (node (node (node (lf 1597603) (lf 16644104278) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 128656283091030) (lf 15235113123) (lf 15235113123)) (node (lf 128656485138570) (lf 828750302298767380) (lf 128656485138570) (lf 128656485138570)) (lf 3277077)) (node (node (lf 385041) (lf 864774697379168280) (lf 385041) (lf 385041)) (node (lf 96768634470540) (lf 139654621610110) (lf 96768634470540) (lf 96768634470540)) (node (lf 14564270233) (lf 909828289865531414) (lf 14564270233) (lf 14564270233)) (lf 3293511)) (node (node (lf 83572884127876) (lf 1026926279699988524) (lf 83572884127876) (lf 83572884127876)) (node (lf 101717107859607) (lf 7305604282303086018568) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108012517094375590) (lf 7453340377673756033056) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 83572212547608)) (node (node (lf 18143888236557) (lf 109963377377334) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 7231790286609372577804) (lf 35738356162593) (lf 35738356162593)) (node (lf 8523800631) (lf 1071957878195994672) (lf 8523800631) (lf 8523800631)) (lf 100061598367755))) (node (node (node (lf 10000375941) (lf 139646433181707) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 128658297127018) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 7453277320681902964756) (lf 7449731147) (lf 7449731147)) (lf 3473693)) (node (node (lf 1433735) (lf 125354526851096) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 909818392448942118) (lf 12819243183) (lf 12819243183)) (node (lf 69825498701903) (lf 8191291199919214952470) (lf 69825498701903) (lf 69825498701903)) (lf 3490139)) (node (node (lf 819742003734659206) (lf 1144039661221429292) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184537) (lf 7969732104954111623176) (lf 136902151184537) (lf 136902151184537)) (node (lf 893035) (lf 7010555471708161441828) (lf 893035) (lf 893035)) (lf 105562176487452)) (node (node (lf 6375596055) (lf 864793389076840506) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 7453178237092054122508) (lf 13356277955) (lf 13356277955)) (node (lf 1007675) (lf 972886383511928902) (lf 1007675) (lf 1007675)) (lf 126456320581690))) (node (node (node (lf 9739988966106397196292) (lf 16644866187) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438747504683) (lf 16644882508) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465229) (lf 828747003898052630) (lf 5436465229) (lf 5436465229)) (lf 3375405)) (node (node (lf 5436219409) (lf 109963377033244) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 6272523563778688778248) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287299617) (lf 7305658335394219212826) (lf 53332287299617) (lf 53332287299617)) (lf 3482023)) (node (node (lf 88520954929289) (lf 16644636724) (lf 88520954929289) (lf 88520954929289)) (node (lf 104466155454634) (lf 7453277314084833198088) (lf 104466155454634) (lf 104466155454634)) (node (lf 140203773452463) (lf 828759099599880230) (lf 140203773452463) (lf 140203773452463)) (lf 16644136988)) (node (node (lf 53328528777241) (lf 136354744188986) (lf 53328528777241) (lf 53328528777241)) (node (lf 47834057990211) (lf 7453250294686092181516) (lf 47834057990211) (lf 47834057990211)) (node (lf 3195139) (lf 8781560010671462629438) (lf 3195139) (lf 3195139)) (lf 136352327852096)))) (node (node (node (node (lf 1204357) (lf 128652189450316) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 13422477388) (lf 2886000675) (lf 2886000675)) (node (lf 972891882211819716) (lf 7674521155976508391444) (lf 972891882211819716) (lf 972891882211819716)) (lf 3293453)) (node (node (lf 42333143932933) (lf 109961363750936) (lf 42333143932933) (lf 42333143932933)) (node (lf 59926672416811) (lf 16644882522) (lf 59926672416811) (lf 59926672416811)) (node (lf 52232775721031) (lf 828753600967917590) (lf 52232775721031) (lf 52232775721031)) (lf 3375425)) (node (node (lf 10403111059) (lf 15435776028) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461588500) (lf 6493929528659879837704) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 125909249589412) (lf 7305649331493499338784) (lf 125909249589412) (lf 125909249589412)) (lf 3539327)) (node (node (lf 32437673631771) (lf 128658296356916) (lf 32437673631771) (lf 32437673631771)) (node (lf 140200686117039) (lf 8191291192222633558024) (lf 140200686117039) (lf 140200686117039)) (node (lf 679987) (lf 7674638261661448142890) (lf 679987) (lf 679987)) (lf 15435464715))) (node (node (node (lf 1409359877) (lf 139646433148939) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 15302459482) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 7674566191972782178324) (lf 42336231399437) (lf 42336231399437)) (lf 3277079)) (node (node (lf 385055) (lf 125357748584472) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 936825696159399948) (lf 3288719403) (lf 3288719403)) (node (lf 52232909840411) (lf 1071957876451164182) (lf 52232909840411) (lf 52232909840411)) (lf 3260747)) (node (node (lf 30238650343447) (lf 109962706206764) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642742935) (lf 828750301493461000) (lf 105015642742935) (lf 105015642742935)) (node (lf 61030076801099) (lf 8781559994178788212768) (lf 61030076801099) (lf 61030076801099)) (lf 83569326358539)) (node (node (lf 1279039888305635340) (lf 125356540002358) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691389105) (lf 7969660049559096819724) (lf 106115691389105) (lf 106115691389105)) (node (lf 16712130743) (lf 7674755358550294872112) (lf 16712130743) (lf 16712130743)) (lf 125356540518454))) (node (node (node (lf 13221798021) (lf 15435825163) (lf 13221798021) (lf 13221798021)) (node (lf 3288653861) (lf 139654621364350) (lf 3288653861) (lf 3288653861)) (node (lf 14027448523) (lf 7453340371076686266388) (lf 14027448523) (lf 14027448523)) (lf 3211553)) (node (node (lf 1695919) (lf 126454038528024) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 999903578733396030) (lf 16040452267) (lf 16040452267)) (node (lf 105785658228184424664121374) (lf 6125039693076896153626) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3342687)) (node (node (lf 48929945346069) (lf 102260621656116) (lf 48929945346069) (lf 48929945346069)) (node (lf 1116998273120780440) (lf 7453232278088559411208) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 892973) (lf 8191147092427720228900) (lf 892973) (lf 892973)) (lf 5771591691)) (node (node (lf 12819112095) (lf 109963645812794) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 6125039685380314759180) (lf 13624729795) (lf 13624729795)) (node (lf 14093884496544902529118) (lf 999910180299456586) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1144016569262653498))) (node (node (node (lf 900799099506311300) (lf 16644882443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58827831861283) (lf 16643735638) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027440328) (lf 8191048005539336503318) (lf 14027440328) (lf 14027440328)) (lf 3391797)) (node (node (lf 11879456909) (lf 105559156588572) (lf 11879456909) (lf 11879456909)) (node (lf 105564995960976) (lf 8781280757807751200776) (lf 105564995960976) (lf 105564995960976)) (node (lf 1585320401054597152) (lf 7453250302382673575962) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3449251)) (node (node (lf 119307280507017) (lf 6040502324) (lf 119307280507017) (lf 119307280507017)) (node (lf 855786745484361882) (lf 909828288926007304) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1144045712696787118) (lf 891813892429758502) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 819749699509993516)) (node (node (lf 53330676293657) (lf 109964048302144) (lf 53330676293657) (lf 53330676293657)) (node (lf 1468220762757849094) (lf 7453340366678639755276) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 3260675) (lf 7969903275824812474438) (lf 3260675) (lf 3260675)) (lf 1144019866924613643))))) (node (node (node (node (node (lf 286725) (lf 13422911584) (lf 286725) (lf 286725)) (node (lf 106113677910169) (lf 136352865189952) (lf 106113677910169) (lf 106113677910169)) (node (lf 1035941177416278150) (lf 8781559983183671934988) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 3482023) (lf 8191327257303536304202) (lf 3482023) (lf 3482023))) (node (node (lf 221195) (lf 136355146424426) (lf 221195) (lf 221195)) (node (lf 102816082665643) (lf 139653278580822) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107619411) (lf 7305631311597431685142) (lf 6107619411) (lf 6107619411)) (lf 3359031)) (node (node (lf 11879587985) (lf 16644636700) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 6124985639985762959368) (lf 3959873587) (lf 3959873587)) (node (lf 15772459235) (lf 8191210137324945391642) (lf 15772459235) (lf 15772459235)) (lf 3416479)) (node (node (lf 119307280490633) (lf 15301558324) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823350956079) (lf 7453340364479616499720) (lf 69823350956079) (lf 69823350956079)) (node (lf 909393) (lf 7453340380972290916390) (lf 909393) (lf 909393)) (lf 125355869429804))) (node (node (node (lf 1335431) (lf 6040502283) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 128656283091020) (lf 11476967587) (lf 11476967587)) (node (lf 972891882211803272) (lf 6272586620770541846548) (lf 972891882211803272) (lf 972891882211803272)) (lf 3293455)) (node (node (lf 81000834017453136398098442) (lf 1026920780799590424) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11068532859376786292772) (lf 16644882528) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 103367511432038939215151126) (lf 8191120063133374562326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522881)) (node (node (lf 7748434236364146507923) (lf 139646433230876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 7969669054559328321544) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135805726941383) (lf 7305658338692754096160) (lf 135805726941383) (lf 135805726941383)) (lf 83572212072472)) (node (node (lf 85232590957989897477251082) (lf 1116994974383554614) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 7084410014100092207262) (lf 5903624713299868942348) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1859795) (lf 7453376411968333201450) (lf 1859795) (lf 1859795)) (lf 837769595577647158))) (node (node (node (lf 4630618117) (lf 15435776011) (lf 4630618117) (lf 4630618117)) (node (lf 125355399856260) (lf 15302459488) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695823) (lf 7453223277486374420500) (lf 1695823) (lf 1695823)) (lf 3195163)) (node (node (lf 1302673) (lf 125354526736408) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 936831194120192022) (lf 4228243499) (lf 4228243499)) (node (lf 104576584825607806998102042) (lf 7453376400973216923670) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3408215)) (node (node (lf 84023517438318590189256710) (lf 125355868913708) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925142) (lf 6125057697579801018376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 131407411765419) (lf 7305658340891777351716) (lf 131407411765419) (lf 131407411765419)) (lf 94560953008139)) (node (node (lf 2214846487) (lf 125356540117046) (lf 2214846487) (lf 2214846487)) (node (lf 106115624272032) (lf 7453160222693544607756) (lf 106115624272032) (lf 106115624272032)) (node (lf 16712122584) (lf 891817192172601406) (lf 16712122584) (lf 16712122584)) (lf 1144014369970962486))) (node (node (node (lf 581639) (lf 139647037456480) (lf 581639) (lf 581639)) (node (lf 319497) (lf 15435776076) (lf 319497) (lf 319497)) (node (lf 14966972619) (lf 7969903248337021779988) (lf 14966972619) (lf 14966972619)) (lf 3309863)) (node (node (lf 3288473613) (lf 1144039659879251992) (lf 3288473613) (lf 3288473613)) (node (lf 4362477613) (lf 999917872384557144) (lf 4362477613) (lf 4362477613)) (node (lf 17047478430) (lf 7674566195271317061658) (lf 17047478430) (lf 17047478430)) (lf 3514795)) (node (node (lf 48930482233365) (lf 1053947873035026484) (lf 48930482233365) (lf 48930482233365)) (node (lf 32439015923739) (lf 7010528434717234380808) (lf 32439015923739) (lf 32439015923739)) (node (lf 8523735087) (lf 7969885242734605287460) (lf 8523735087) (lf 8523735087)) (lf 9328918556)) (node (node (lf 12819095703) (lf 136351924797498) (lf 12819095703) (lf 12819095703)) (node (lf 1459208065340948484) (lf 6493992581253686394892) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 140204243271902) (lf 7453367415764194721854) (lf 140204243271902) (lf 140204243271902)) (lf 105559156588551)))) (node (node (node (node (lf 548875) (lf 16644636807) (lf 548875) (lf 548875)) (node (lf 105563922088088) (lf 125357211205696) (lf 105563922088088) (lf 105563922088088)) (node (lf 110514274869385) (lf 5903633724897170210836) (lf 110514274869385) (lf 110514274869385)) (lf 3227913)) (node (node (lf 1269899) (lf 819738698689249304) (lf 1269899) (lf 1269899)) (node (lf 129205167022243) (lf 15435825242) (lf 129205167022243) (lf 129205167022243)) (node (lf 1728659) (lf 6125057705276382412822) (lf 1728659) (lf 1728659)) (lf 3506491)) (node (node (lf 1543675923) (lf 128649974611996) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 7969660047360073564168) (lf 12282388643) (lf 12282388643)) (node (lf 15504007363) (lf 7674755346455666966554) (lf 15504007363) (lf 15504007363)) (lf 3539325)) (node (node (lf 6789122479188201341064) (lf 15435825204) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 96111964126363120197550110) (lf 7674737322161552801800) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1657385143260282928) (lf 7674755353052736733222) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 105557411659787))) (node (node (node (lf 1597579) (lf 15301959766) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 13422559318) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 6125039689778361270292) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3178773)) (node (node (lf 94567463469188) (lf 8633913979596758794264) (lf 94567463469188) (lf 94567463469188)) (node (lf 97318390243469) (lf 136355147186282) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348761) (lf 8781442895090918227990) (lf 53332287348761) (lf 53332287348761)) (lf 3211591)) (node (node (lf 29139004465157) (lf 819749696221659180) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957911) (lf 6272586614173472079880) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108016365720846534) (lf 7453277327278972731424) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 864774695634010123)) (node (node (lf 102264984453258) (lf 109963377213494) (lf 102264984453258) (lf 102264984453258)) (node (lf 9371810785588483047582) (lf 6493920523659648335884) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 958517) (lf 8781559999676346351658) (lf 958517) (lf 958517)) (lf 100064886964278))) (node (node (node (lf 10000343173) (lf 16643735563) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 15436906696) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449747535) (lf 7453232284685629177876) (lf 7449747535) (lf 7449747535)) (lf 3326235)) (node (node (lf 1433739) (lf 136349643096088) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 792723702625468452) (lf 7449600047) (lf 7449600047)) (node (lf 69825498701915) (lf 7969903249436533407766) (lf 69825498701915) (lf 69825498701915)) (lf 3391835)) (node (node (lf 711652314142883974) (lf 136350985306156) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115288719513) (lf 7305649318299359805448) (lf 106115288719513) (lf 106115288719513)) (node (lf 130857655943338) (lf 6494019616045590200356) (lf 130857655943338) (lf 130857655943338)) (lf 100064886702108)) (node (node (lf 4228112411) (lf 136354744156214) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 6272586616372495335436) (lf 4765294659) (lf 4765294659)) (node (lf 1040507) (lf 1071961177267748926) (lf 1040507) (lf 1040507)) (lf 102263910252602))) (node (node (node (lf 1630343) (lf 15436906635) (lf 1630343) (lf 1630343)) (node (lf 401417) (lf 15436906572) (lf 401417) (lf 401417)) (node (lf 16040845519) (lf 5903651740395191353366) (lf 16040845519) (lf 16040845519)) (lf 3244331)) (node (node (lf 5435957257) (lf 100059182432284) (lf 5435957257) (lf 5435957257)) (node (lf 532529) (lf 5682227753418909384712) (lf 532529) (lf 532529)) (node (lf 53332690018385) (lf 6272640667264605274138) (lf 53332690018385) (lf 53332690018385)) (lf 3285391)) (node (node (lf 88520954929301) (lf 15302459444) (lf 88520954929301) (lf 88520954929301)) (node (lf 11585104749883086422042) (lf 828759097586614280) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140203773485263) (lf 7010528451209908797478) (lf 140203773485263) (lf 140203773485263)) (lf 128652189450268)) (node (node (lf 1318945) (lf 1053944574500405306) (lf 1318945) (lf 1318945)) (node (lf 15369543813) (lf 7305658327697637818380) (lf 15369543813) (lf 15369543813)) (node (lf 1148553160883421374) (lf 7674755366246876266558) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 125357211607104)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301959756) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 136354744238144) (lf 1335331) (lf 1335331)) (node (lf 114912455598217) (lf 828744804740546580) (lf 114912455598217) (lf 114912455598217)) (lf 3195149)) (node (node (lf 24740957921293) (lf 1143997876691763224) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 128658162139226) (lf 1417261) (lf 1417261)) (node (lf 1613973) (lf 7969732112650693017622) (lf 1613973) (lf 1613973)) (lf 3277119)) (node (node (lf 5570256915) (lf 16643702812) (lf 5570256915) (lf 5570256915)) (node (lf 837769598262853778) (lf 6051207670890045292552) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15369781444) (lf 8191291202118238208026) (lf 15369781444) (lf 15369781444)) (lf 3441023)) (node (node (lf 7969822190145161576584) (lf 128658162139188) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115691405487) (lf 7969903241739952013320) (lf 106115691405487) (lf 106115691405487)) (node (lf 974931) (lf 8191327237512327004198) (lf 974931) (lf 974931)) (lf 5771788299))) (node (node (node (lf 7158066364012550996100) (lf 16643702795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 16644636758) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1053955576127045770) (lf 7010483405318030360596) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3162391)) (node (node (lf 647185) (lf 109961364029464) (lf 647185) (lf 647185)) (node (lf 95119165653132) (lf 909801899371872264) (lf 95119165653132) (lf 95119165653132)) (node (lf 16711884953) (lf 936849887629803542) (lf 16711884953) (lf 16711884953)) (lf 3342663)) (node (node (lf 1237015) (lf 1116998272247398444) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 7453178234893030866952) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108016365720617126) (lf 8191246169420499304480) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 83571944144920)) (node (node (lf 15944730714125) (lf 125357748830262) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 7305577262904345001996) (lf 175926223028272) (lf 175926223028272)) (node (lf 7986667575) (lf 7453340386469849055280) (lf 7986667575) (lf 7986667575)) (lf 100064886997046))) (node (node (node (lf 11074117765) (lf 139647305891930) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 16644882632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 7969786154746709934100) (lf 6375989319) (lf 6375989319)) (lf 3490077)) (node (node (lf 1695879) (lf 136349643128856) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 999895882152001584) (lf 16040468655) (lf 16040468655)) (node (lf 52232909938767) (lf 8191327228716233981974) (lf 52232909938767) (lf 52232909938767)) (lf 3539291)) (node (node (lf 1253401) (lf 136354878292012) (lf 1253401) (lf 1253401)) (node (lf 105565532897432) (lf 6494001586253917896712) (lf 105565532897432) (lf 105565532897432)) (node (lf 7315742797) (lf 7305703376888051138596) (lf 7315742797) (lf 7315742797)) (lf 105557411463179)) (node (node (lf 6375858207) (lf 1035933479894253626) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 7674539165976971395084) (lf 13624713411) (lf 13624713411)) (node (lf 208915397509228) (lf 999907981276201030) (lf 208915397509228) (lf 208915397509228)) (lf 136351925198906))) (node (node (node (lf 110511187435657) (lf 139653278687358) (lf 110511187435657) (lf 110511187435657)) (node (lf 32438613270563) (lf 136355146186828) (lf 32438613270563) (lf 32438613270563)) (node (lf 6510223439) (lf 7010456384819777716246) (lf 6510223439) (lf 6510223439)) (lf 3457325)) (node (node (lf 82209907429036952849055752) (lf 100060658843676) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 864788446912544912) (lf 6493884492663606050824) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1585320401457315920) (lf 7453232287984164061210) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359091)) (node (node (lf 101715631349911) (lf 139651399532596) (lf 101715631349911) (lf 101715631349911)) (node (lf 104466155454618) (lf 7674638242969750470664) (lf 104466155454618) (lf 104466155454618)) (node (lf 1144045712696983758) (lf 7305703377987562766374) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 139647037456412)) (node (node (lf 53328528777233) (lf 1144039662160953402) (lf 53328528777233) (lf 53328528777233)) (node (lf 12027664488512300269574) (lf 7453277316283856453644) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 3219847) (lf 8191327250706466537534) (lf 3219847) (lf 3219847)) (lf 136352327270411)))) (node (node (node (node (lf 1335429) (lf 16644104268) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 13422510156) (lf 3422871587) (lf 3422871587)) (node (lf 7969930299079227113608) (lf 7969669061156398088212) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3162383)) (node (node (lf 42334217805837) (lf 125354526539800) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 136355146186842) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775720983) (lf 7010510428015306260502) (lf 52232775720983) (lf 52232775720983)) (lf 3408193)) (node (node (lf 12013723795) (lf 128649974726684) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 828744803935240200) (lf 1499191) (lf 1499191)) (node (lf 15369535652) (lf 7453223284083444187168) (lf 15369535652) (lf 15369535652)) (lf 9328869383)) (node (node (lf 32437539397651) (lf 16644882484) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911309487) (lf 8191327221019652587528) (lf 105015911309487) (lf 105015911309487)) (node (lf 111830139851395718072385586) (lf 909828291207708714) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 15436177460))) (node (node (node (lf 2483101701) (lf 139647305891926) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 15436677210) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 7969714097152671875092) (lf 44535388872717) (lf 44535388872717)) (lf 3293463)) (node (node (lf 647215) (lf 126457260212248) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 999876090942701580) (lf 3288719399) (lf 3288719399)) (node (lf 12765696389844703002698) (lf 7305766419586253045782) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3342667)) (node (node (lf 47830836387863) (lf 109962706239532) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322647) (lf 7305631303900850290696) (lf 135802505322647) (lf 135802505322647)) (node (lf 61030076604459) (lf 8191327234213792120864) (lf 61030076604459) (lf 61030076604459)) (lf 83572212629528)) (node (node (lf 1279038238836817932) (lf 126456051630134) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389089) (lf 8191020978444014092300) (lf 106115691389089) (lf 106115691389089)) (node (lf 17114783975) (lf 7969903263730184568880) (lf 17114783975) (lf 17114783975)) (lf 126456052146230))) (node (node (node (lf 1105927) (lf 15436177504) (lf 1105927) (lf 1105927)) (node (lf 2617548809) (lf 15301525580) (lf 2617548809) (lf 2617548809)) (node (lf 14027448519) (lf 7453367392674450538516) (lf 14027448519) (lf 14027448519)) (lf 3244321)) (node (node (lf 7600842271574581133446) (lf 136349643178008) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 999907976779907142) (lf 12819226791) (lf 12819226791)) (node (lf 105785658228184424395685918) (lf 6272613645666841002010) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3375457)) (node (node (lf 18143619768329) (lf 136351924568116) (lf 18143619768329) (lf 18143619768329)) (node (lf 136352328261784) (lf 7674593206973476683784) (lf 136352328261784) (lf 136352328261784)) (node (lf 7315497005) (lf 8781442902787499622436) (lf 7315497005) (lf 7315497005)) (lf 9328836636)) (node (node (lf 14966595743) (lf 126457260490810) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 6272613637970259607564) (lf 14161600707) (lf 14161600707)) (node (lf 14093884496544902529086) (lf 1071967774337515594) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 109964048818240))) (node (node (node (lf 900803497552822404) (lf 16644882571) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 90067113590792198824411146) (lf 15301607510) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027440272) (lf 6125039690877872898070) (lf 14027440272) (lf 14027440272)) (lf 3424565)) (node (node (lf 14026940557) (lf 13422477340) (lf 14026940557) (lf 14026940557)) (node (lf 105564995944592) (lf 5534689829625983565832) (lf 105564995944592) (lf 105564995944592)) (node (lf 1859683) (lf 7453277323980437848090) (lf 1859683) (lf 1859683)) (lf 3187075)) (node (node (lf 119309428007063) (lf 6443155508) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564735) (lf 972878683709308936) (lf 1564735) (lf 1564735)) (node (lf 1144045712428351662) (lf 909828290939273254) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 864785690750451723)) (node (node (lf 87045020344130017658339344) (lf 109964048384064) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027664488512300269574) (lf 7453376395475658784780) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 3293443) (lf 8191264204709729747014) (lf 3293443) (lf 3293443)) (lf 13422878806))))))
set_option maxRecDepth 524288 in
private def p23770 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42c7c1c46101bd3b3e76780a49f03053400e8ef29eff05c403c4e1b85ae0bf231ac6ef0c69188e03080c100c2188c37d863b1c3605127bec6ad0c153dee030808b0c063d7a7bccea70d5d3dde32f82049ea70f447a94f7582163dc27b9c6af0d731c0435c4f7181220b4406f4ebd81fa037a270c5db09c11ac60d087268c3f030475e814687ef030430f86230dfe1bec30586b100ea00241fb4f6f867a0ec221bc093086d3db603682d301bd3b7676e82049ed3073c0438f689ed7032c06e82fa9ed3044c1918eda9ecf0a1400881a29ecb3d1c1c84f63807602927b0c0cb05f93d7e224806107a20fe27aec06107f13d6e16e857c8c5318a40604f59852e0bea7abc06102be051a7aac0c701b20bea7a9c53f0861386e18f8252853b0a7470d4f518c3e03027a2cf4501813d3e06c857c9e9b10442404f4b86ca0e3a7a4c061008201d27a3c3b305f93d1631286978dde1a5a7a1c0d905f93d0614b82f69d43044c0e6808906ca0c8c0d18f251d7e19222fac01701823a842fa4f3f8db619ca79ec11b1e713cee03581509e7301ac0f4814e9e6701ac08d8f329e6f089c15a4f3582363ba2799c1db029d1ade34d86b69e630ef417e4f2f8d321b6c3264ecf9d9e0302796c22704813cae31080c09d470d940608ea303453ace1128eb29e53018407180a100ea3c9e30786189e4b044c0a2427f86ca09fa791c48709961302790c4cb15493a4e0368e929e2b036478a4f1f811209fa78ec2e707753c6e1c183b69e330fac28b468d8e0e1a3231bc6370dfe18bc099465f9d7e197a78bc6ef0ce13c5606382fc9e27041c17e440380de117c1ea84029e230284787c6730db61872786c0fd055e0bda785c2d305f93c2604680fd055e3b52783c2af05f53c1616982528cd31a0437a86689d83031c0698ec09e0701ac780c11b02a13a4e1698e929dff1c54367c7070d9d3bf675f866e9df70bbc1db46278c4e030277cc5af060a0c6a2f0c5b309a6178277bc30506313a5e07d8e969deb118c2be4ef3820205d403c4ef188c6037a775ceeb07613bbe07c8ecc9cff16bc73f4eed819615f2774c06b03ce3ba2775c0db0af93ba6199814c9dcf06241df810104153a460c48e909cff0c1473f4ee585023b8e0608ea10cd919ae37f866a9dc303e403c4edf8df6198a76ec65f0c1f1bec3074edb80c6030475e814a9cff0c6473f836a8d171c4c3454ed98212084a30bc7010c2d386e2cf85d71c361bda76bc6090bc13b5602b80a89da71c043364ed1838a06d406080a31d9f187c37f86149d9b023402680a88c071adc06086030c513b2e31180c09d9303041fc86231d8f1bec3584ec587a212941ff4ec382263aea760c04f00f13aee75d80c09d7f1bec31d4ebd8c761bec3114ebb8c4a395c0a24eb980ae090274bc08d1d2d3ade37f86368be7018c2f94eb582ae01e274cc0c11d32182a759c2df1d6301b419882529d5f1bbc3254ead876607fa755c1cd02893aa603480789d4f1c043234ea588ce13b2356c6ff0d593a8e3238ea18e02188274fc3c1075917ee32d82008bef0ecc22381ff01823a6432d41ad811e06b22f9c1130182187c31086230be617dc2fd865b0c8e18ec10081a50996051a74ec11b0299199631e86ef0cc9393631b86ff0c1518c638086308ccf024c72646018c02199a74dc04d00f11ba638a87070dd1092633380c10c02189a121c243003e09220d8c08f023a06c274cc6ff0c3d3a5e02a80a89d2b01b416f8e93844a094a379c06900fd181e30386f29c5b014c71647118bbe182638886090e071c0c2eb4e91820201e21d5c08f03610ea61d580d9075139fe73f868a846308bc11885ac9d1f12cc2e34e8d83ea13e233ec7070cf93a0e2eb84fb1d061c12745c5bd06a2172a744c5b50bc13a1e0fe83b89d0b1a74343c7130d0d3a0e38386e08cff173c2f046058cfe0ee430286a09d031c4473fc7130cf539f618d8e538bae394c33f46f98df2167a366c6cd0e26194273dc5b90bd139e638986cc9cef194c73ac6fd0cfd39ce11a82dd052539c62db84af0282129a737c2db0521120e16c829288fb11f406584829cdb16d41c28326845308a4113837a9cd70ddc1bd8091044e0b6c1494e6987320dda733c069020601e2717c3dd1c5d3996049846507ba10da731c1350062091a730c0c70196139272fc46b03d2139272ec0cb01b6083272dc06f0805000600480050002112c25083f7028e39663598e578dde18f272ac0d101ae00da729c6fd0e113946114822b0b59393e03784650805393623384369c9716e42714e49830604d2723c10103b605d41054c6d88de037a631cc6d184212846314e4583be1392721c4cf09f5390608081db02ea083271fc10100d2062403c4215818a034c108420f842a031c1074e3d8b72172a71dc2fd01b2084271cc5bb0b9538de034810300f938d60838e3387860bf2718c2d70afd38be04984650865389e0ef820c89cf024c1eb8e2689c7139c06d84e29c47117c7114e2d80d2041420b807c9c57077c23084e89c5301a4082841700f5389e22e84329c4b117c20984029c47104c2404e218bae0edc38287070d3d387e2e9842b0aae387625f85d70d9a386e38987029c330a9c70bc5d70cee1bd43854e158e261c42247c12503551236246848f006d384e2e984cb090e12fa708c55b0881383e175855d054d) (q (ReplayFast.packedGroup 6 0x3ebc0b98fa49f5b0b045ae8cf71a5203b40e78365076a3eac62781731afd3c067d68f011f6b098c59b4f0180d63ec47808fae9f630b0410e81111d6a06cc1318b409f5f098c5864fad858201ac5ae8cf71a5203b40e78365076a3eac7808c4e9f5705940d9864703fd3e9e71480791f4e39047d1c1771f453e9e03c8e411f0305dc6bf4e4183b6054e03581529c5301e40358e4119fe35e46cd8087039e0d94165821d050a19cc36d864d1c522fdc7c58fa71a5e06d475a811118aa05c47c04fa780d6076c0ba814c9f17021c086811b034606dc62a4e299c5236c2720c07904ca39027c0cec102993d9e22684571b52104c6d34f4b821a046c75a8f2f9e5e06d40d98bb89e5f2f8c0db8c3a9e4b02241b282850ce61b6c30e8eb5000a0282788cd310366316a76ac06b03b605d47c04eb58112073c1b28f2f034539061608d7119ee02240e783651c8234a40788eb517e20a6c0da82830ce61b6c30e864d1f4d3ad67148d7e8c8f0224330865d0dde1c0433886471ecd38a6026806b1f15088e788828280f3088c03c8d8704ca36da03fcde718ba3724034818500fe38a42078def089637a2748c0f91d21198e6b180510c7738fc6e4407980f233fc6bc8d9b1956021c0e7836502260194165821d06460a1414e866f0cda19cc37d87010db618ec349864d064a052c7a583930346055c1d981f309b234bc6e0810103be082a03cc2c106423b54032866319fa32945fa80e704ba35440288eb51a5a0ed40da8f2502ae05846d5808700d201e403f8105083210546d48da51b4e10fc023844b1da13c960e783250cbe07fa75ac0511d69198e1608089043a198c63c8bc7039e0d94073829b050a19cc36d861d0c9a32d47928c89036a3e9e050800503453c967c4825d1929198e10e808900ca0b041918f251f4e2f5414d866305013e9e19181d3043a02241608365050a19bc33686fb0e0218ec34983251e96055c1d983b506ae34c2792cf2504ba11d623a805119d93c96191821d0112019416083651f793b5616080691ae233dc6508bf10112073c1b2811305360a0c33986db0c9a068c0da81b71a52313c080804f030201e2766c4571d73363c2098d8c9d6b38fc6cf4e97809a03e40348eb49d230a5c766464b809a11d60348e911a010c960e7806506463c92190c04d01f202ae04680aa8447088c7da42ed811a03ec055429d810e3ec2111c47505da35e46b88b5d19ee3284160808906ca018407681cf022618f419283210c9606a40d18e971a52057c1da81b3189e088c6c9829d0cda1c0434984bb87221764271429d80aa022416082850506085c10d829704823522111c11301122b4c56a84bb0d2a0a14141822305393a5e076806101120b0407d8e270cda1c043108e970182364c2238e449d2f19b438086930c4203b403082c10d2a055c7df4e2781120234142828304360a5c76a8d488d2b19bc33686fb0e0218ec3108fb9028d192e1b280890582192c3778671050a0a0c10b821b052e3ae46a4463d8226073c076806106ca02241608e9703523d146c9863d02be34a407d8e268c7b073c030836501120b04792863d0c761bbc37d86710d2a0a0c1738f4a9c4f055c7134f459e8a3b6c0a584db0c7e1a641c94f4589b2135c7a283929d2f018404486490c961bec377863b0ce23c94141815f02b60a5c6948e97189d0bb67d382ec9c57044460d49ab872224be2ec84e885db3eac1658065010e073c4978365043a0a14337866d0ce61bec38086db0c761884349864d1e960e4c7d283b313560bb46558f2502ae0d5a176c5d9039e021c165806504c60bb41da8fae9357073c04381a91356044c655492f9f76366a23acfb5125e3eb47d08fa71af235c45ae8cf717e20b04044836500c203b40e7803b05360a0c33686730e021b6c31086930c3a03047b180a1036a06dc6948c4f03063efc6c98fb705820e442ec84751c56363a7dfc0ed00c20b0406084db07223ede1d9820e9f5b3eb47da892f010e073c7db8d791ae22d746508bf105820d94030829b050619bc33686fb0e0218ec3498f251e96055c0af83b3041e34a27dbc08700ca0b2c7db8d9b06ca08747dec2850cc719bc37d8663049d102603784089f6f0b2c03281cf010e3eec1b2821d050a19b438086210d263d2c1c9826305da0ed42ec8faf964603045a08fb7088e3ebc5cc4fbb84c62daa7dcc4d701813ede16584db09b23da27dacd871b6e3ece1318b86925f24bc7d6ccf71f572cdc1318cfe925f3eb404381cf1f56073c04382cb125e366c6558365043a044c7d8c1a91e5f3c5c142492f859624bc1d982631e5d3ebe0ef84ea9e5f073c0438b6b16460d947a581131e5e06a27d4c157041d26ae16581cf010e098c1738b6b16460d940898fa8925f26ac17582b5125d3eb67d68cf7064631e27d6c087039e3e9c7d5cd791ae232845f882c106ca044c14d8fa983520a0c78bcf170c953e9e1918cab04c62c8a34cc6db0d313e966d88fa384c62df27d0cd7f1f3f0c8c65a46bf8d361afa733c0511ccd3dfe0278f7e8c8b1bfc3224f9d821e05640a24f9b869e0bf27ccc08f03ca3e127cbc2d305f53e560ed80de9f27031c06584ec9dc73b8c1424f9180a638a27c7c06900a201f27a7c0db1e9d3e360268e3e8c4b18940604f8b82f63b827c4c0511c7d3a860328ea09f0f042c22f80de9f0b) (ReplayFast.packedGroup 6 0x313c3108ca100c605846c88419082a362c6c68047087e112c7444f5782ae05647ab4ecd857a03c403f8bf1053606d40228d4900a207140448ecd030a18843798ec11d523284064810500c6363c7a880a1000e011c1408d8b1da6103c795844b1b193d4608981c50c32185430d8ebf0c8a19840a281a303fe0c7c1b08f0f87660e9a766c0f117e20a6c0da8c4f0222010c7ae4eb99cf2133425f407f811a03e403f8ee6808b011410d80a11e1e0a02319c33306ad01fe0ab80f1038a0af4044817b030a06346508c4f1b22018c08981b30c6635247c7807f0d523b2c32d8ebf0402051c27a84a11d7118ce15e82990436012414086330cdd01fe03f81eb1b26113476642ed857a0bb45f8829b01ce3d447b1c26f16b93d7605086190c6718cc0994f519e6a313c0db804301421854335828104363d446a44f5799423d4e19981529ea33e246bf43db8bae1a9c1dc42ed85da09a46bf8f8d16b90f661ed83d90b590bb61768d489e4707741054db786320c9c343867a815f3e346bf407980f20c7c0578f231b6e33fc6cd8f45858e0d9410e8ed10509182630485dc9e6b04040c08f29809e3aa2792c1b706953c8e13280ae9e0b1bdc76bc6e509ed3b463378edf049d3b3e36186f69d6b046c0a74e27823605cc09a469382be3aaa31ec2851da61a4a176c05705d90d2e0888e1086870d0c2d2834a815f01e418f8cf71b0e35c46bc8365058e073c0578bf11f6e0a6c14186710d2e3bdc1d983b51a5235fc0c1820e815f33dc6c381cf1ae20b1c1b28d7900f20c7c1908b5d01da18f469483b5071e3ad43498c4f1da601541418297015d18f667b863d19423e0467b863d1942076c0e7836501f60b1c1058e27076619c434b838e8c4701b43114ec583ae3d1275ac1c51f551a560ea86948be707442f94e9b858e3c92744c0851d9d39fe2e78ed69cc703947684e3b88a23dea708c2c71d6909fe044827e8e27022c7a944e188b61382387c2cb1ed11c362298ec48e170214794470980b6398a383c1071c751c160e38f9c8e03040c74d46ff80de3e1a37ec1c71ead1bee2258f5c8df302147b146f58baa39fa378c5cf1d1101d603080748a8717442a145418ba21502263c5d3098d130e2e984c2897f174c25f41a3810e068a052c08501490a060448280834b021c0d241a9810e06a21fdc06707f50fe603383f88143021405043ff80ce0ffa1fec06707f9069e04381a6849f0194127414b80c6052a0a3c063028d05260318148828b018c0a2442d811610b2217c08b085d028e04280a2814f021405346ef88f2384218dc5af06350c762d7831c863316bc18c428581120a12218c08b086117762e785dc86d317541b444c58ba61312260c5d309810dbe2ea836e86db17541b6436b8baa0daa2efc5cf0bbd0a0e04482828dd701ac7bf46e78dfa1be208cc6fd02311b2637e86c88d131bf4344462d8e0e18b22fcc6fb0bf118ce37d86328d531bfc7a845f18dfe17c2353c6a90d4d1a4635486908d0b1aa434246598d521962372c6e70dc91b5637386d48d871b9c36146578dce195a07bc6f501ed1b7637a86ea8d831bd4360459f8e26167a34dc69b0db91b2e34d86ca8db71b6c37846d98dde1b62330c6ef0cc11aae38086aa8baf1c3c2eb46f78e1a175a316c7050bad18ae38585d68bff1c242eb459f8dee167a08cc62d023103de31580f6802f17fc00b45fd8bfa005a2fcc5f9002d17c62f880169def0d940e782c7071d3aae08980631d55392602d8e489de707147dc4ee781f201347544ee180da3c12739c5af1ded39be2e98f228bc3173c2f04e4f80d23bca71bc1dd1dcd38a62dd8e8e9c4b024473944838122120a711c0911cdd19ce0378e248cdb04147114433812610ca057c08d015d094e0368252886b024c21a425b80da096a12bc06d04ad0956036825484b301b412c429581220a52148c09105210a4e0488292829b01ac0a6415580d6055203dc06900f5020603480808153023405440ad811a02b20a7c06b029d01f6034807c891f023c24741ab811e06aa0d7c08f035d10160378404880f01bc203462182e63cd20a8c3dd1c9d03060288e3680ff01a422380df05c6365422784591d7101e603c81511b0e36dc6828da300ca0afc043821d1c5234d40e280f11dc22ff414d81b5050219b433987010db6188430e80c1014200e401d8047008601fc5c34ee19b6e3ecc7708f8b82f63722770c04d00d63b82780cdef082637a2714ce4102ee3722111c06b009a3bca0a8c0791c523c040a88cff1af2366c5fb8087039e0b2c1b2821d050a19cc36d864d1f1636c41118fbc9e0705cc781422380d6076c0bb814c82a33e8c7da82231f760b04035821d1f4a3d2c0a84223810e0b046b88b5d1a522fc41b280ed036a00ec14d82229f473e8c7d64fc1852e09027d1cfa31f6b3ed467b4fa39d3a076c160806b039e0d947db8fc11f4605327e0c2c1043a043475a82631f7f2c340db8afa9f6f02245f88c4f053604440db82831e2e068a74ec1db00d605bc74e4f0180f23c0467f8d791b36021c0e783650596087414286730db619346d88fb71f7b34bc7dc8c5502e63ee47818c549f73021c08881b303453ede03581db02ee05347d8c01d05d93c067148f011f5f3eec6b84fad9c8205dc6cf4fa78d0219de37a86769e0338a403c8fa71e023eb47da8fa59f62))) (q (ReplayFast.packedGroup 6 0xb5c162821d00ca11dc0258c0288ef27bc16b82c5043a02240328eef052e0a041bc854f0cde3b4c75f8f2b08ee35e24f7c1cf038a34d223bc44f1bea0d9423b89ee9af337bc69c8325036633343758c6495ab3cbc1b286eb050a2f1c3378ad39d7e0c92385ceef01522d0402a81b31619183600080d904220bcc1e18bf91dde2df2025c08917fa301c1b281cf089e3b8a003c00115a633dc56a8d7100962d740038bf10076038c6d882d51b7636f469481c51b7e183417e810b1b1e01d4385860b0c220a8413a86450cc2068c0d38201022e13cc70e460d800233dc0258b5d000e2fc46d88dbd1a5207146dd80e3007601840438d790216363c03a860b0c1a184435486170cc2028c23982009af300046bc8db09b7f0ef46bf4dbd800236c41e082d51e2536ee0da81b71a52313c08383c103ba082c0c18d7e9b63012c5ae800717e2038c01d8d7119ee361c6d88cf7000e2fc400081b5036e34a462781071afe0f0c0c1820b01b238d26dcc3b307863bdc18f8e9d1f41001e00080fd000e35e616a8f311afd001e6bc8d7119ee361c0038cf71ae233fc6948d871af2012c5ae80eb1b63085c30580749b2b361c6c5c2d507820bf26bcc00101fa33dc67f8d290366313c697c055015533fe0008d7f07861c1a141c1eb074d001e00280071c21085e1b282c70c8a19ac10b80110509085e1b281cf0345012e67b800100960a0c69482171afd32ae1d7864d861a0dea10bcbf101ca06d40818d71042e361c157c3bd055d085e1638217008a313c6a481851ccd0a0e6558d7e842f06dc08882c706ca073c79281a3042e086c3268d491e7e01447e0828299573cd46278bf1020635c41e18f891a92086c7928d87055f0b5417e404b800233dc6b880af1a5235fc02582af1b0d08ae2a8822b0a0e091a636c2d503d63e1262ac2d502063c1a1fac1eb07e92fde2bf857d0ce714342a842ed83fe3c3c75542af877a040c16a82f7052e01a4043808d0e0201347868185031a05ec03e8d49189e328410d80490222018c15780b501e60a046c7866f0826105c2fc8d8d079e362a157cca100c6313c0d981111b220b540e2810300d2021c15e8d9303d63e141fa8d9505920bb4140404b86ca0b1c0e280690e0201340c28c4f022206cc78b8217043635241578240800300040258db08cbb046c0aa4635829e00cc72d45fb8402028c2f8c6170cb9135e235840887eb0b8c636407f8a0e154203cc1e71d69005e3758cb4800301e400b804b1af2366c03f8fbb17ee35e41628cff1a5e06d407280451ab2021c032805107ea18840c28cab1d521bcc0828dbd000205846df8419082a36e46dd804709ad00060288ea9020a36f406486f31d8203940da81c51ea217c40238db90832103c6df80011b7517c605080a3052e10fc12183eb1b710fd65fb8d79058a33fc69781b501ca01146ac8051010e019462a804307ea055c0b38ea90de636fc0828419082a36f46dc8dbb09af10fc2258e6287eb35e416281c5043a044478b8367010e01941bf862f1d6e19142f886a9034a17ec1fa81471956079c0bd815287eb111c1e683f509ae36ec6e0867303d613b46de85e5089e370a2fdc31f066605146554045853e011203fce371f75012e132804a80ef044c0e2808700ee04cc6d484f50c6a17ea025ccf700fe35c200bc017009635e47ddc26716e93ed622f8e5a8c5f18bc32d813103fe3ebe18c867d0d3e0eda7a9c4f5040117f672b85fc8097005c0258fae8cbf05dc7a946359f7a112c0378da681eb00d41f8404b9f76005c1318fb5166d005e07c804d01ea005c6bc8cff1b36019410e80871f1a34bc7738157030a31540d981111c5a01f46dc8413009618d46dd401781ea013407c8079002e33f471b8d2d038a3aa40ab8185031a05ec6298dab194a06cc088813300f90af6278849f0402197c0a34133882e104c6d28da70096128409981471d6e18ba00bc0f5009a03e404482bd1f76019410e8fb51f1a33947548157030a06340bd8c291d22344463c810f0502071c3378f3f1d7e051c2508d09082619cc7c783cd19da012400b4fc3809618d27ddc07f19ed03d607c8069011a01e407a8d7919fe366c6de8065058a021c7dd8ee702ae06240c2818d1a5e31546df81c501e63f0a7ddc44d1f7607ac6e04fc5894a052a7ddc447089e037c1718dc281eb03e4034808d00f23eec6b88cfd1b52019415f808701ea3ef47738157031206140c68d2d18a636ac0e28fc3836613d42fdc6a90bf53ef62268fbd03d636b27dec447089e037c1718dae9f773ed42c68d0e85db07143388ed31d5e19841768f2a9c13061475442ed838a0bb40d98111040206942668e0903d6381427a8e069c13111c06f82e31f72113c27a8e089f73139470242ed888e3194226844f18d231ac0f582ec9f6f11345cd85e517313c3e18f8f0e8c6b0f3c09986350bf93ed6132807e9f670f542044fad82ae082a7d5c18304153e961b083a69e2f068c78b828480af015c0554fa39a72113c2268d3d0bca34ea7cec3cf07f13e1e22f84089eff2f8c7978f7f18753e0635385d69eff010c0504f7b8bca13aa7b1c5e505c60eba176c2e301bd01fe03c82ed1a5201fc7b14f6986663d760f381529eaf015c766c0ff015501fe6bf80f1038a0af403f8bf1053606d40228d4900a23b340ab86f31d52031c0828d8f1eae) (q (ReplayFast.packedGroup 6 0x8ae1de81dd0c5e3eac7df42178bf63caa0b8c21705ed011e16a81711b16011c0f385f30bee08ac0e28d3084570b140228069043a02240328d6100a234c430e865b03fe0ecc17b829704560a043b78ed301be111c795461d8cd61a522fbc1870be705ec77482ed803a3aa2023cd8b058a0874032863b008e061c02282ed03d632d40898d61018234c42f98ddb057a37722f9c2c5011210546ee8dd308ae17ca176cd8b00ca0874162863b008e061c02280690bee32d400d802d05aa0b1410e81131e2e0d846b08d3104820a5c140866f0ce23afc33082ec8bef18ec16a82c5043a022403280df088e1aa4795865b1da60a141408361052e17dc17b8ead191111ce2838516830f06d46984047812a0b5404483bd0e0a0bdc7978297050219c47698f3f0cc23cac30e8f7f0142029c1008043008e11cc62f8e2d18c906060db820b0302316a0b8c2c5043a18dc0c3817117c607143758f2f1772044478b836117f20a0e0f382d5077a0ccc1d3417183ce0b54162821d00ca2b5469881c502e1061e162821d00ca18ec0c38bc717f2044c16a8089077a0bdc14b82810cde3afc755831f0e0a3cbc78b864706c20a0c6024705809e38220c3c63b055e061c65a808d00d20b54162821d011201940898f1706c217dc0f58ddd0c8e1a567ac82808bef0b14044806501be111c7658ebf1d560c7c2fb8d30830f3b9c157863b05aa0b1410e80650e1605c414b81eb050219bc75f8187196917de06f85f7074d061e08981471a62377424f81b31bb6061c62d46478ce23abc0898695034918ee0e281cd191118de31b822317f205d471f801d1dd118be0ee83c105aa0b1410e81cd02263c5c1b083a7063e18bc755463783ba0b5471b8cb5058a087403281cd02e22fe2317c6390bf70bdc7698217852e0a020b8c0690112023477780df052e111c772404b800e0b1410e808900ca0004025810301fa041c0858b37170e2d0457d89ef172a0d940da86471e2e0a1410b8201000a3b4c30a8f2b08e6028a025c007058a00040258d05166e05c467285fb17aa18bc63c8637008a33b4733817b1a0118de0dc86eb185118be2fd8bd502e2339403283230c5e30a402181b90e0a043c31b462f864617ec5ea862f19da399c0c28d008c5f0b1410e829f1da20a022fdc17108eb11d4672451f858a087403287050092043c31c86311da604c411d828088eb0b1410e8eef052e0a043378ebf08ea31e456a8d0088eb01941918705185227cc68041718c962f540b88c791c8e0d9e1e18d0082e30c8c0e981711e6a30a20b8c2c5043a043c0a286391da60a0414f84748097001c162821d01120194000804b02e227bc3068367156e2ae45c38b4106ca384474d8647050a045c15082010ce23b4c7578f2b0e063ae40d34367858a0114172863b1ac603047338f8b058a01144f7821d1982044c78b83670a3e33040898d3513de31746e48043031a18bc6f88eb7028e12846f48413081e37bc6f384f5087e17ea31dc2c5008a08747928ea10c761bac62d8c470cc705ec733463b9836325473381851969183604a82c5043a06d47978b411a6a0d94142866f1d7e0c943758c8882e30b1410e816f02e22e1c1b28f251d420a145868b230cde3a7476f84cd863e093a0b8c2c5008a198c10e8f251d4205c40ba8e671e6a311a0b7c095058a08740db8477170e3efc1b282850cde19c475f8697064a36e459181db02de082a23bc47718ba013c31d4477858a08741b282850cde19c475f8697064a05c472383c31b72316a0b8cf351835012e00382c5043a02240328001009605c44f78477170e2bec5a083651d4202343238285164608043388ed300d63abc79581a7088e13345cc81e91cbe037c5c682d708b22e6a23bc007043a11dc00380010c1a2ffc56a8dc897ff183466082c5043a37240898d35009a01a44f7870100fa06346f88bff0cde19c475f8661028e080425084f51e012ffe74882808c1b08747088ea10222183456a86eb18b52b56034817b0e01183660d89f3196905c60258007058a08740008171170e0d947088ea1050a04445918671161a076c0b786971b72082a23bcbfd1c223a840888bc70dd62ee20b8c60d02e1081e6e4821d1c22044462d404b8002001c025820708ee2bec5a081b31a5e2c3223bc2c5043a11dc56a8bfc88ef27bc162821d01120194777829705023b4c795847705f927ce03481850e0111de10e82c51dde0a5c14086710d2e19bc75f89ef07663b9c23b8d350366317428fc1851b9111de22382c506ca0c941c885d917ee1594669817b1bbd081e0258007058a0874044806502e22e1c57d8365039e0234142866f1da63afc7958325088e2c8c0358f9482e3001c162821d01120194034817117fa0d940e782850cde3b4c75f8f2b064a111c5e381db02ea037c1bc872c82e30b1410e808900ca3bbc0268297050219bc7698ebf02e2391c71f8dc9064a32d20b8c04d011a01a47738e4f040e037c2238f2b039e0734660404b800e0b1410e800105ae18340258b8716820d940d98285161a19bc1bc854f1d7e22bc1928b2302e62df2025c9ef05ae0b1410e808900ca012c23b8bfd180e3cbc1b2804f050a19bc7698ebf1e560c9422c8bc717fe05c4209807a88ef27bc16b80891e123bbc14b866d05020de42a78e2d1da6147c79589f306ca37d422c8de88097) (ReplayFast.packedGroup 6 0x44400b8d2902b206cc6bf8ca11c2217cc6c340178002001c0ab8e671a92313c67b821b020602bc5f88f251b29001e00080070086005c0518b6b01c62fd412f8f091aa1028e00b80430166038400080a31a5a03940798bf51b5202c43238d9e816334b467e8c53022206cc6cf804d00d22b54380807d194a06340998daa8147005c00380779b3e3e241308d50802f010c0038001002e038c03b8be917a901de021801701c603bc07580b501c2001c00080a317c6300c058807717fa2fe40ee83c11f5501de10e8365050a19bc75f8325178e01dc5fc40b181622ff41e082d518bd02c610e8365050a19bc75f832517fd028e02180170002028c07780eb016234e4115cd3104070b540b7c3bd18bd02c60708d8a8147010c00b80eb000e00040518f0904be347a051c017000e010c05a80e10002097c603876f043a0d94142866f1d7e0c9478485f71929005e02180e1000e000400b8b37014634140588bd501ca19aa058c0a31a0a315405840a381462f540728ce51a023e24058c26119d9028e3258474802f010c07080070002005c05880a302de2bec0728b4116fa18841158b2282df191c79a8180814702c40b78b7d05aa03841de80a3168203cc62f8b9482df03846c589f31a6203cc6ec813180aa3b32058c21d016a038405881311f7e2bec0728b410c5e1872098c13102de06020d1c1a301ca03cc60141a397c603a469c418197f20394698416f82620f0472381dd078203845fc81810c5e32d2058c0e102de2c346c5820116fa038405a80b30162362c5a080f3172a044410e8f1706c20b5403283bd0bf63c345918b510a3e012418f83a701b607ac5cc81a31d7e17e40a383cd093e12945cb8b8d0822396a0d1c0b501c219bc0b841738dce1b4425f416f811a0b5410e80b7016602d40708069009a362c0988d311dce01f4079816f0326079c0b98c6d0dfe3bbc6ee8c5b052e0bf408881b305020ecc33786711d8e3abc33081a50406132c27883fd1bf905ce69880f31bb105be20d8dd882630b540708f30802f010c0038001026205bc0d181730c72005c57d80e51681005e323801682e7068c0b78131000e010c05a8001057a2d040798b9516fa08745c38365050a19c434b8615023605cc1fa8ef70766317c16b854f06f222ba1fac31f1e750af64f98dc9002f03847508016834704c400080070086068c103cf3516f9068e05a80e10c8e17dc30a416f826204a40038043016a0384000816f0c1a068c57d864717f1068e00080070086038405a8131025205bc0d18b7d016a0384094816f0c1a1bac15e41a380aa191c5a080f31d9a2e520b7c16f08ee0fd45be4131800e087402180b501c200040988223034618c430d82068c6318c40888e110c732ff40728d348c6330ec0728bb88c37087405880e100ca2b54026807d0c36317469a811101e637bc71684131bce3f0c6f4461b843a3a847158e108347001c000804301c202d409881a3040d0d2e6e4821d0095068e003821d0002010c07080b50262088c0d18e3f0312076c00e814e84472e1c1a58b0c834702d430a8f8d1f12068c1308d62834708747508ab6826308741118f2f02620d94142866f1d7e0c940d1820115aa3c42111c16f07ea0af45fc822316f90af610e82bd0c290fd610e85f70c2a3e345fe83f5178d185610e8b8716460fd61b283251dfa0a1215ecbf91dde0a5c140866f1b922b4c65a4201961a06cc5a041a3991206cc60d413198ba06cc69a40a383ba3eaa021c00704ce010a03bc1731e65011e08383c303b6082a021c04719fa001c0008b6b0146367c16a8103077a17cc323807705ee32946298bf51b160a5c0e68113008606dc69680a10c32185430d8f511d7e191433081eb028e069410084cb1b5901de3238c5302061c2c69681b30be6329408981cd00d20194046804d0e0201f40c68dab00ee0af41668dad07ea36ba051c001008e2dac0038da31b3e33f40e7810305ca191c32d8c5317ea044402181b71b4e18e430b86311d4e35e405080a30262068c2af8e731f4e0a9a31cc1cf059601a404380650c723cac1928447194a05ec754808100363d9c06f81e91b59369e67e865b17ea191c62981b70222073c165808700ca0b5c6d78da71aa20304733817b031a32946d583250266395c6d4844f0c49369e5fa864718a601946bc8f2b089e11646d4866d1b4d35e602186170c62028411d81308cb7191c6298111039e040c034804d15aa1c0471f807d194a063469683251b5606cc75b81330cb63d4c6d44c5f82160bf2623cf3f05020a5c17c4c079e1235825f4c25f1e1233b20c3cf2f030e2f1c0da8c88808f011c1338006830f2fa4602818717f1301602d8e2697d32fa40da8d1e97ff2adc2fb804b80962fe22fbc1db0bed2ae65f48f25188d2ade5e38f2518351dbe7848d628bef0f0c0bb820a80973c9462d4047800e000402580470bee2cda385c1031b1517de08182d50bee0bf2335cd8b19c9197e680864782061c122fbc3bd1a01011e162821d008e031c08180fd020e042c57d8b41172a06d40e285f705072c8c5be862105062c341b081111e2d17de0e282d5058a0874044806502263c5c1b085f7074e0eb418f8eab1cae189431bc44f1f6d17de1de8b7c808f011c2fb461d96462df42fdc1e70c420a0c5868361050a19c47578ef30cbe2d022fbc2af16f9)))) (q (q (ReplayFast.packedGroup 6 0x10c03c82d50456057c0b78cb4808700040038017008a012c05780a9058a0874032808902ae27bc08b804301b2036c0f6811b02e205ac0d38df11b9237cc0c382178c4e3cfc140829702160bea0c3c45b08ae37d46f484111e76101c7da8339065e14840c341a782ae02bc054804303da046c14e417182160b1410e8d3506ca0a14338869707ea3d1c77b404382ae3ad44f7810b043a019410b8043088e05c40b5815f199e334422b8f4d198d05c61b282c5043a01940448c89069634ea08bc04b13de00040038017008a02bc05881e9042e087416280d918be0d9414286710d2e045a058c46109c902be162821d00ca022405882d5034e031c0e181e703d60a0c0af8cb5015e05c2141c2d50112136c69881718c4e0ef40b841a7816202a40ab81a71d6a0b54162821d00ca022431d82a102be32d4057828285430b54162821d00ca022426d8d310507189c1de8c46834f02a40ab8f3d01620b54162821d00ca022431d81a70c4e3cfc14082970542057c1418cb485430874162808900ca189c79f8281052e0b546988283877a0be20d3c2d5034e057c65a8283077a17941d783ad06560dea0d3c4471f4613b2058c0a9058a0874032808913de02c406c80c7034e046c0f482a11bde37cc22686271e7e1a52150c157053b0fd47a242238446113422b8dfa844738142258dfe834f02a405889ef058a087410b81ed06ca0a1433886971e2a045e1d984ba8223148429385ac8163055c75a89ef058a08740328089042e0d9402180b1015e044c0af8323053a3b1469d40b1843a0b1410b8365050a19c475789ef00ca010c22384c902220ecc111815f03e633345628ac3050638440d3844b05ae045c66380b101fa2f1c74d82a11c3902c603780df011a02c45e34223843a0b141b282850ce21a5c2238c89064624bc1c942179a6a057c6604111858a0874032836500860a1422386710d2e26aa054c2c5043a01940ab8217099a02a40888f69043a019411180d918bd088e4f783670086111c085821700d6088c0b28f2517c613940468d3b01be116c16b8d3c844727bc1b38043088e085c0ab8c3b02d6319c2728615082218d2088c065043a0b1405484cd042e055c319821713de0d9c021811103d2088c0b284db9a72113469d4111888e085c035811102ca3c9469c8be3089e023407e8d3d05ae037a088c447042e01ac0ab8c650446113c6358f3905ae00ac75e8f4a8153133410b815707660ef44f7836706ca010c054828501b207a43388697072204442ec844717ee1832266cc5b02ca34c2088c11102ca0a7426d8d3a8447088c632436798ba059469a40a9876601ac1b28043050a111c33886971dee0c7c0a6802b003a3d2c07e80df05e602a210bc2171912059460d421782b6057c61d404b808a005c00381570002012c2668d0f06ce147c08380d901b607740ed81df1a0a31e46898163042e344422b848108223422266c15706ce133468281dd0a3d13361b381570a3e041c06c81df1a26113410b81db18f1085e162821d00ca02240e9821688eb176c2b440b19e823a6a025c001000e005c022804b020e055c23a810701623d0c7d641719e7e05c2141cccd089e334a058c2c5043a0f0c2f98dc88097041c0ab80b10506076c02583c10415012e058828303b6041c0ab8dc904160874266804a8c2b31746348c61039e115c021460d98ba31ac63481cf08b6010a141c2831969147e083820a899b08741628365050a19c434b81cf07660e3c18f8f9f03b63ec40a6428382b6316a111c44d18d102be666844d19a1011600b82c5043a001c00080af008a2cdc5a080a316fa2cdc111810b05060abc5c342838446042c16281c5043a01940ab8365008608041428b230cde19c408d8edf0d2e0a0c2668afb036a3d6474d44cd843a0b1408d828300d6111c085808d01be07a45cc845b17362fdc2ec8f6485070364266814c84472df45ca8223170e0b5416281c5043a019404483bd0c422c8c08982af018e03f457d81b51e2e0d841d383ad063e18dc3138601049d088e0e2821d00ca055c021844d1732080479e8b22840308741628365050a19c434b8113064638440f98ef681472d040e28b0d040205641418222808b005c16280070002028c32f80448147055c0818f2902ae399c162821d0146147a1efcc5b1a62059c6ed40a382ae399c08180690e023cbc05182af07bd17ee0ab8f28808b055c7338ce5185233b40ac8c791a022b545ea81b90089147e74b8f2f0a3d02be00b82c5043a001c0ab8001020e02bc79a8b370bf6082c162821d00ca02240e181dd03b6077c5c38b2317320d941a5c11306463b1414e40af815e02c45be40af8696055c0578d008bf70f045c385f386ca18f46dc451f97f201146b044778002001c0588b7d0002001c0588d010002001c00b834b8162055c0838e97069611d61e08f2287bf2ff40228d628147384455c8111008a2ee200bc00702ae000467b801716ba018467f8d2901d605940b5815f1afe313c6c88ca10236188479c8d871b26028c223844d08ae363c6c684111e76396c1e6c32f06720af61f0818787be16b2051cd29038a010c008821b0146352478481868267000400380b187863ea2057c3c3041d028e04482c71d45005e00080170c8e35fa021c089058e0d9477140178002001c0ab8e671a92086c0818cf7189e) (q (ReplayFast.packedGroup 6 0x1a1e5e18bcd06462f4a32dce531ce5192e048864b0cb606d40db8c308cb7192c0468091175a06cc5ef4329819e00b412983550cde0ca4343865b0e5604b43c6465b80560d5400d813501863aa406686950e521cb439d81a10dce1a5c36e820d0cb51b9e061801b1d52023c639826716251b76191825f0de91a5e046808f165a2bbc19181b916660efc5954695825a1e7c71487928d0f1d3c39386970ebe05043af876301a203343b384e5095e132c66b432980560d5400d81350cde024404786950e9e1d4c393874b060e0c6c33d86870ebe0c1c194469789661d6234ac02b06aa006c09a80cf005a094c33786eb0d2e1a5439646978dd600ac1aa801b026a033c016825301863aa4337808d011e1a5c3e5814118222bfc36e82630786305234bc6eb00560d5400d8135019e00b412980c31d5219bc066808d0122023c34b8141041a1b9c0fa882c8dd70d543d3872b0f1a0c1418d86830cae1bac0fa87ba8dd706ec0d087b68d2f1a5c36e83bf18310ca62db81410d2e0ca2373cc2f1606303c1918263186e0ef461946dd981a2e8c0da8c0e8d2f304c1b28c0c8d2b0c1c04787290e760c6c0d0867b181a3094345832306d519ae33787d90cd61dd4338c1a110a119ae338866b0f4608ec37a46718cd61f14067802d011e1a54129867104761e8a34ac297003600b4120466b8f8a0c1c2ea809300360244016878b0f4616bc34a8239048e0c6403f86850cd6222234ac08d01220ada338cce9064631c2337c0cd00560552335c5550bad197e2d787a28cb702340478cdd184a06e45e6464b811a02440478bcf19be06e4613464590ae0e2c3db4543819e030c17e41a7834e150a31ec62b0c0e163a31dc093012215542ad881d00fe205a31cc5d50c5918de2ad86f68c63024c04885590c621f0231ac3051cf918ce01d80751e4e1be2318c07f0f7918be0dc81b317ad188616c822d04a9187e7a4861d9c9a051211ac2d30c3508ce11982350b59186e11282548c2b13ac063847e8c1b11441e883ff0bf73dcc21845f7821611fa2f9c4550be30f441ff459382260e42293c10703ba037a290c10709cf077c06f44db85a20ab4148c22705211336028807a898f10ec21c8bb489770bac7104045808a0ffa23bcbbd02c62e8a23aceff0981110e08480fb1775101e37286f687eb139c5dc43df85be094a1e6c10f02262e921c8c0630c3d0e3e02e803686db170c2d6436788b20fe21a5c1e1023a055216dc1e306e20b6c1d342ff8daa1c6c36986dd0ac615042ca85dc85f30bfc06482f8844739d435041a3872a0c341ba41818ac6177a08dc18110ba021c36a811b0446220a0c0c1a30236220c2e7818086570d542e542af8b5e18aa150c5c70b42146214ec3030d0a0c62141c4d9098d08ae1c1836c8447022c1008846842f0c0c1c2832884170a341bd42078a0e152a100c4cf098507fe2ce836e83f70b6c1d641ed88f2156c221411b823621720d8c2eb0551069e36e862a8237046c0d1c55b1031061e146854c83031bdc2d7879c82e30a341ba411b8ed2046c3f88087011604cc32886591cf2211c2e984c50b22175a08dc11b02e21f4c1cc85eb0992211c043808b09861b4c360814d103105c62ea811b010e022c044817106da0dbc1bf85930bd61c0c2648e790986211a0b8c08701161a3c34886d50bae1644262884682df0c141b7414d8116021423c84428267021c04281f90379046e2dc887c822f023407d80de81d3007412040af87aa103472d40a183fe17c4050405980b202aa054c3650725028e02d824680f3028c0e680788147028c63b81d51a0d028e0e981cf03ae31f203cc1d1039e331203bc1df02123e0a039c063094a1c3472c814a809b14342a5404985820ed43138699071d011e02083f9008b3df403a404383c206c200bc50d0af9001e0e98323028900060008007002e35c40218b6b008a34b40b2815f1b3e314c652825f180a3542022cd9f020e01142fb8ca4808b010c5b5804502c612546d5404580862dac0ab8c5302b6011c652404399fa01dc6968d9f02ae399c6a8810300d2021c03286470e02314c754808117ea059c0ac8049003a014c6d58ca51dd23ce46d2841b082a368c1118da9059610fc7314017800e010c0398043000e055c0008079002e2cdc672806901ca1c045ea401780f2010c00b80070002011402680a316fa010c07085fb000d028e05982c5043a055c3238b4103f6028c591862102362e1c1b282850ce21a5c77b8391063e17640a680d901b607a45cc85db17ee2e6a051c6470402080c5c3404d858a087405180a9009a106c1ef404d81c2055c03d804d030102a60ab806901c21c0479782af0c6101e623b8133040d012e20d8080808b010c0038157000201140f780f30346012c5ca40458086001c0ab800100f2010c0038001008a2df474b80a8808b03841e18f43008902a66ec80e917f101e65a081a3009701a4380404581c2055c1e1820a8087005c162821d00ca0224003815700020114025804319ca05940b5815f1a0230a46888c790236188479c8d051a26072403c8d0f1d6a03640548d0908ae085a054c4111e760f347da40799a020594614815f18f2188468281c902ae046c79c8d13058a08740328089089a189c79f86db05020a5c23a8d1505ae3ad406382fa8087012c0228017000e055c00080a9015e) (ReplayFast.packedGroup 6 0x39fa5ffc4d314f12ff62d787a0908f211c1dd4bf98b6a0e142ef46358baa16bc31a4bf58b7e14e25f4c34717c7078408e81aa97bf181434b4bd385de2f4a4f9c39913e52f5e2828bd58b7614ba5e9c697179f088c1dd4bc78042091a5e2c1d90791197632e819697870e0c4fa423f847e14725cdc4d31301063e0c98419031d2e5e11682d9052927ce2f685eb0b7e27ca5cac5b90bd51d7e077875e8e6b021439a461588c21852039c1d500e502a616380a88ecf03bc71d471383b206aa17fc2d30ecd07462b182fe835307440d4452785aa149a141c487050505362ad814c84ff0b1c13f44e188a21c4a0ebc1d709c11c36033870c96d707947524b5f83ca06aa5a9c2d71c6913461aa84d08e8b079c3a24b5182063e5a5a0c3850de12cf60f58f62966f07942474b2d8a8a3892595c1791cb905be043808902dd2c4623782dd01bd2c3623c84f69617173c2e98854960316941ba4afb8b92171c298852f05be0cc423580af0a362bc6112825295df385c1544ad5861a0d12569c3990bd11cee1cd873a95970b4c12c4ac58062007412343f787ee000c00780449587089412b4ab98b5214d255bc5070a310fee1e783fa8cbb054c32e819893e711a416e85470af527be23789ab83d63dea394c21d0e5123ce52c856314a923b62e185050a5d22be08182fc91070dec1568e6a90670dec1d84483845a120a406c80d04c620ca43ec8ed047623ca2bcc5330a5e0d040aa45778aee03742bc486b851a0ac242ec2d304a9215e04086f3019613f60108e5a880f11fc20f40e5880e13f2050c1b901ca0282423c6e50d4920fe25281469067097c6ab478d8b72171a110c5c10f19087e110821f0b3d202628285188a6f1dc40fc87f48a6714dc2d085328b2707342c945c58b8a2c0c57581b5160117162e28af1036e2caa2e2c1b903662bba09ec06b00d2171209dc13d027617d2240c48109662022418c5bd06a21722416c5bd0b8d172e1a985ca89031204238806f00d21094404481d86063eba404c80b1011206634f881785de0eea405c80b0efb16ec3be48118942323a023c3cf008d20366a382691aed1fc612e825f16f11f56131816918891e0e58e815d1611120624080d701a61392240c48100da1e0c3e087d504ce365a3eac06b0fe21f5466a47f180de1e0c2508e010fab035c062847e8f8301bc0358069173e2ca42508b908f071e0c03780d701aa01b43e088308f0716e424085c68edf16ec418448181ae034c3c184eb090117162e2876f161601ac0348159163d1dbe03585c500d22cf22e2c5c502be059460b45c5986a056c641414b849e19940a5448189661dbc2e284808edf12cc3b747d380d601a45948b4502b22c423e5c0d701aa01bc03687c18b76005e29a80170a6d1ef61c286f10f770edc3d7c6a70e391e0e25985b90903035c06284810032009c3c182470efa202a3cfcd2b04ce2d123cec4e50bd51e4e584826718951e36036806b07460c341a6478380da01a43c18d4b04ce2d4a3c1c06d00d209841368b5e8f0316e42e4477d80de01b43bdc5050a691dbe6f080d7018a12023b4c06d00d60e6c1a147679d521d8e00f82528ebf184435983ff001201d23acc5470a9214ba3a9c2950e9f0c341bb45538a1a154a3a5c56d0a1a14ba3a2c2df1edd1cfe1eb84328e7717042f447358586039c76541a9897a06a2395c1cd0226052a394c2c5049d1c7e0e9814a8df301b412a802d01bd1b3636681bc8dd316fc2f3459b88463e1c2134597809e1bca2a0c5c1073617aa17fc555099e0bfc2cd85970a821ba42ee42ff899e155417f84be8deb141428b44bf899e12fa377cecf0ddd1ac61c283b88ce7024c04886728cb716bc32d409b86521ac404d82778b9221fa04dc6b104ee0ca433780d1019e033443f87bf101a17342dc84b910660ec444284eb10be134c04d46b184ee0ca406880cf019a024c04886b10b7616fc1d887c5111a0e2c43a807f111215f42b18dce8d630ca42e48875102219ae2828f188c8b16ec2e4427784ee1f62268c4b70b95000600084d10fb118c61f5842289a3000413bc3290b9216ec3ea427581a2033c04980910b4216ec2dc86f480030ca4049809100021e2c428882304ea1be444442758002025e049809100fe21d2000c001012e0ca43af80d1019a023c41484e50e51000604b832904ea09dc41487270b96024c0478091000212f406680c3011e12dc416875f0cd61cd213bc8290f02024404782790ebe068467d42758b7220a441684cf107d026e048808f1a0637341c583650e8a050465340978c620ca406880cf019a023c27280970b720ec404d8d031b9a0e2c32281a10ef5026e04d884309a6215a04dc4cb09b221aa04bc0d1019a139431883290cde030c017808f0b9612cc25b8e5b041a1ac4395814118ea025c3b384cb0ec5025e0e88093011a020c04881a1033e1e0c38f884309a207d46408bc51912321c13a8277012e026c396c3d10be91cae39d84cb0e7d1ac60478d030e561ac439d472b828232ea394c1a11a051c9e067870b805a094a318c7b70c621d3a380c40709f118c60d087bb0efa18c42ea80d1019a023c27287af1cde132c36a8acb0ded1be613c842b1b3d1bd62bf85528dd713942f6466b841a07d46704329865219aa373c08d01220ad236ec303025a0c6a34bc30306351a5661681b51751))) (q (ReplayFast.packedGroup 6 0x35c06984eb0a6e121c3be85b30902173c09481830f860c0c34b867b1c2a39e42cf85dd1c2613fc29e85610852152c443453780de01ac3d08cba8307120406b80d309d61df40c1834f0a6e218469f47a19bc612846eb479589021e823b7c76f090216e4412476f8f2a1df429b87950efa1dbc256806b00d2085441a84af0e82065c6768861906a1df406b80d300de01ac3e384eb191a128469b47e38f5e364a3b7c76f090235e43f14853896a203a3f1c7950ede12044078853096a1e543b780d701a613ac24087e30efa03143a0821303fa0d7c699485381ae034c275848111161df43f1806d00d6365c66b88530e361b946de87708edf21843b7883490c321843be84cb109932ce037806b1baa129465c48618efa16e42dd88608fc71df43fa84810b721fec26987e2963f151c21b485b834239ba3cac77d10b61e843ca84810b72134c3d248538b6219fc1918dd2904b1df442984d3104922063a184d30e65216e3be885b090216e42dd886110762096267882490c3134c44048138ffe134c409485b81ae034c037806d00d620d44078dd910c232746be885b094213ac6c085c1096a1f0c43dc1410e8121866ec880f0b5e1df4036806b00d22c7c3a084b5032a04a440f8cb310f61f0c3b4834311161f1c1bf886090f70c8c34b887b0cf616fc70a888b0f8e1bc2659cdd9106a035c069806f00d632cc65c849d197635e42754b1f80d601a46ed8267163d376e41a81411ba7374c3e14dd9901e376425a8dd306b5376606b80c500de01a423f84249ba7170c43d4dd18e821df406980c500d6009400c8771026a08340fa812d181d35e62df887a90c316c46bc47c79116134c41a47ab8f56134c3e3485b80de01b46be84a51b05216625280448efb218442d877d10b1373e0c3828d18b508ce16e82330ea5373629588668153073c05449eb8b9e27aa57dc5af133104ee031813a8fab018c75d4049839201223afc25f0fa91bf62dd8afa808b057c3af8e570dfa004c0028044979f2f3c77c45758b7e15d42f44dc982123bc26e1c5e905ba32d41bc8123035537061e28dbf85ae14826dec1f909f136ee26786f09b73014c3794db381923bb26d8c5a30b4a049a284c50907d2145a6d7c5290b5936b62e185348a17142c11e8518854f09e41534da9860a36a24f5c5d30baa27aa6c8c08f01220dea5b5c3831b210f5e04983d689d313a45b58dab83d60dda6d4c38306d5369e06180cf05ed369616882d70a9930fe0f0814e91b3141c28c88d9183f017428b40e9806203a2593c2631b890f5e1eb8036961f2c9c61f8b0f02be307a645c00b0d512c9e5a18b2702ca322a5a1c15902b62d0a6d1c53f05010f8e1f184329b3f169c28e4a81950229f42698a908c0b181418c4b7f96fe36cc1318d809b2b0b7c12a42178b6a085a2c9c4a50b25364e1c183b89b2333041118e729b1f170c46685ac9b1b157c1554d8b847639ca1a4c349024216b246cc5070aa23cb428c48cd861e0c4401b486785c20952429c86710a6132c41d48cb9196234c26c88cc91a3236426588d087ef019c1fb47178d121c5a5b7c0cb01b6084a1a2c31106892d665ac8d7504ce2dba5fdc4cb17f534f669e8bf89af3156c73f4d7785de1ef25acc26504de2d62689cd130e05129e24384a688eb16cc26c848708ea177265ac3a5196a0dd22dbc59d09810d760ab835c894f16dc0a084a6985312dc1ab44a7894e1302549c3850ac630a24e2c9c5070a2a4a6b1c3570f0135861a985c881cb11e40724d518c5a347a656c15b1959352e5a08d3d9d02306a465c4cf09a6232a641c4cf19052bbe1758aee9a77174c2e88a968c8719f43214c339cf611bc5ca44a79866129a220c42b088134e625c878c95f7141457d4d3581ba0b743754d3188de1392696c1211e75347e34f8f1c9a2b30cc709463d85d618f2689ce790981323e25c8c8e9a230dfc5ca4d09890e132c7384d0788f2163a682c33106e9340e17082529a030c0c668451b8a0a146a67fc4c90bd533f60fe83ba86db14141b64cfb85d20a9a676c5c106b1262e44e84af12d1260e676898b0996260a676c4d3099e25f2674c37706f202446694ce5811e02441bc4cdf88de3912669c313062a00da668c5af1cf9305660a8ca6999f0e641e34cc78ba6174454f4cc185d60eda65ac2dd0bd132ae06e84e4965b0dd459685ac994f0e642f54ca588f23c12650c42b03a1325625b8c8f86aa1732644c0631d85321e26985b30ac617725fdcddd1ba210f45fd4c8389a6282a180c30106311eee2d184910b8d177e3dd85de990308ec18c4c7d8a6a14c42368e5a98f30c341d1837698eb0c341d1837498e312e471c4c6d8476306a635c62d0d3e0eea634c4d31d19319e0fa870098671b2436849f393e630ca53dc5e114f531860fa81ba97ff133c5ff4bdf825a07cc5ef4a8189b2133c5404c5d9c262a1262dc5a906e931560fc86b0853b16bc14e4c53870a3882623c30d0b7a16b261dc30d06f920761c2881c986f094c29a4a7f89b229fa61ac1f917bd30360d58c0d06f10bfe08182fe98670e645804c3189a61772614c7bb17f1309e2dc85e698370c0c18c429d853a175a60cc30d072a0dda1edc1f907b5305e1c283da97bf0e145ef4c158b4a39a2609c3a30b8217aa606c1ab19552c0658085ea980f0dec602c37503c606aa601c5b309b2) (q (ReplayFast.packedGroup 6 0x5c216c329164d005e216813b0652034406780cd005605542e1833d002d10b63398093011e2c4c5948b23097a115c1e8860d085a1aec386cec707f118360498b23011a2bb421d8b2506670344061847e82770ca443a83330b7603440678727002d02660e6811307a2114425284bd00e61c3430686af0d663a9c35c8e5703520694216814704f609f404c809d02750cce0478091187620c419988770fa20e0c3f74333803600b41238b4d019e030c13582fd16e10ca619988750122023c3c087a506a20de419447a58f021e343d280cf0186006c048802d011e091c17e8c2918760acc5a4826b16c50cce3d283330f022224049809116ca2df43d5853f17051eae199809316fa023c59887810bca1eac42843338ce621d4199835107320ca23c3c70d1ef206a2199c09110e61e1c0478b2f066616fc067802d04a614d42d4895886670c7c19883330a662c6c2f28951822601cc5b647878f4a16fc06780c3003600b44a885330a6a17942d482fd12b2304c12382b3811a024415988710f0e09e43e84959819e03346c883a692a3033c0168eb090e7033c0168eb10126033c0618b5d04ca3cc45ba42a395ea2d241518b628f4b16fc28688728ce7024c048808f171a2da459a895912a219cc50d88890a7e275c5c985e50f4a2142593c0d1019a13b2573c3651709286e0478b3501222da4011802f00362e1467483650fb1275e0488b6901262e3429f8b9301a2033c5fb4951811a033c061801b012200b44a88831048e2d3c4eb82fd0565275e6d3826b16e52546067802d04a62d6c00d8950935b10ac4284959819e006c016825516b625461308247169d24c606880cf0f1a15f229cc5050a7123862838033051a061c03f846908652346048809300fd08fe1f7823e90d70a3443582b7119703f4055417982f20d1a445c23b12a1108e14681a281f3108c07c8058910f11bc29740f981fe03e4212488191962344470428f8b860d32122c28d051e091243dc39918662e5443d8e7a86e70dcc59b8b2c90f7370466745398e6614e2439c56b0a5d03d600f80f490c315ac39d46fd9cf61bf4613485388de36fa41dc46f08ce01321b4c1e51b550c1e1c5830706d11f5e146837906ea048c5af47d390761f4c3eb483b83721f5a412c1b903662f32409ca1b13ae0e2c4d648038786386a3ffc5770af611bc2f547fb8ff609ac1308d748ff7354c1328d448d631ebc35847f5975630940da8c2e8faf2f840d98bd08fa706dc67047c7847626623e0c959047624c2385c70b01bd08c612c8255066e08c23d9c03102691eae25e8b808f4b2e4425e8b8c8f43072463b44038816100a3ccc3d108a20fe23cac03b00e91dc600e87708eef07a40a9477180660fc23a1c1c70e851d560e381590e873ddc0a2415982b22ec23a0cd7d0646371a025c10500951cde0288517048d1cce11682d904a51c8e0818f0a8ddf047461f461788ca0f7420445fd88b615a22eec56509aa17722f8c2e104b116ae233843287af01741eb4537899234441dc44a380e22d62053c3d108a2019c04581cd0c523cac35f8ed30c2e10b478f81a1014d12560ee8e9e890311442f8447183aa3f12192c5471eb5087e283854c842b11e47414165896e38f209ec21502ca1ccc06980c5064a083409e4215842a017c3b780d701a6087c3ce839b06b50c9601280190269087e1af821582ca1ffc259878d00bd059602f81650f1a1df410a832510f6087a192c4af0e81087e0b28215063e01ac1ad8cb882cb0594240877d099612cc40141658e82087c3be80d701a6031424a84e50f320834265816484430dfc67f421f842a05046e8421581ae034c272805f0efa0854265821f0a821eca10fc21f0efa08840fa81fd0ea9088610a80c501a6084c10f806f00d2009400c8221094a2cfc0ad81351871088610a80c501a6084c110806b00d2099c58a422180de01b40358c7f094a349a10fc77d042a132c39b421589021d04240805f0efa034c062806d00d21e543e1854104421fd410983250fae07f40948bcf168a098c69541838a1a061a02fc2150306055c02f80d701a613ac3be80c5043e1f1c106816580d61f4c0b28c4102be30820b2c15b02ca3232192c1570efa034c062806b04261fd43e981fd1882056c646421f8efa12042598812842b009400c818302ae04d20c1c18300be214c02f877d090212e440941838efa1d04440848080bf1df410a818300d601a402f821f09a612bc2408741101e06440f7884d064a0dfc23884fb0dc21b3c737819b094612643b885ab03420ddc3eb447180de01a4238841f09470fac439432580de01a42f0871b0dca390c238842480bf08540c180d701a613ac02f821f8a6e20d202fc77d0b9e01bc036806b00d2017c26985b309021f047018d9719ae318c5738723007a128c0ad810f0e8206440f7884d09f21b8436f86cf1c2a087c7098e6f0bc20f442fe8324842b1dbc10a4537904a120210ac5c71115060e3b780250032060c3d282150a6e04d229ec55b0ddd14de094877711161df424084d106a61fec3d581f917a508560c1883b0ede1df403580690a6e12bc445874309a208540cb4537830620ec06b80d309d632cc29b4183904a120441a882509022ff43ca884d01ae034c27587c109021df4062806d00d614dc0c18741095e365c66b815f1a7e084c1e18b268307) (ReplayFast.packedGroup 6 0xcc45d8418d831a2ec2199c26517550bde2c68bba85cb09845d4866317610ace0bd8bb0854733041118c80853f13d42778d2085372f0c50b4299902627ec1c089d284fb204c1c28383134909ee0b1816902d6303a13cc5d519a109de13b8c65087a2eea13bc43f08722ee213ac3cf06cd09c62368dcd0a5600d42044241838e12840a4410f821e1f5210ac0e30c65067e2ed8a2a833b11b4204404b831a012a047c793011e099458340a7833e029c0ce819f014e2d2a0cfc26b04da09845ab419d84ca2d1a068c5bd1ac1033e0fe884709f10236081818d010100be37b86570375006e3588b40800300044288865005e0004199882310a22194046842b0035023606880cd012611e47dc402f899620e2000c00101a200bc0468408811f099c1378c4a811b034401780011c52396a03cc5bb0b8d00b604980910aa5008e2d285a90a5d006e43a88d11111005e2ae84ba8003000406780c3002e067c00d82fd0dcd006e011819f0186033c17b826d04de0184049808d0106006c048802d011e090403c8d531ab233ac6ab8be71a9e0cd4198845107a2038c6488d5507f20734163860282771a54611409997b6336c0db8c2c804702640cf802318521e3203cc0cf0186006c016807880470334067819f075e3394011407985ee0672011cb27033e008c06680d10186033c3858267042a0ebc0498091011e01e46778d711ade12f43e787eb07021eda03cc19f0046033406880c3019e1c2c13382150cde023c1d7807900c2024c0468083027633dc67a8bcd18e633cc22980e3094a0b1c3018480827719bc0cf80cf019a0ebc133802301a2030c38580930276361c64f8d85097a12944144215819e03341d78091011e35cc6c4813b19f1026601180cd01a2030c067870b01260234041802b0122023c3c0815509da099c6b68d83193a35fc5f68cf1013235f20cfc8310136008c06680d10186033c418870b00360244016808f19ca0e6441985a50b920ef4373819d8482029e133826f04da350a04bc4510e59005e00b87d9085a0004133826d002e1f6404b80d1019e033401180c30e160d6417e84a2812f1e8c0478c1919ca0e643e2837f111a0c0c2da8db6802f025c444800104da09bc13380cf005a005c12a825310ea029c4764139890e1302053c865012e222432f85550ac2175431586071a0e208a052c1f918d5005e3ba8001002e029c09c80a5011a00ac048808f19de2fac6a081b5036e348c7248c488273024c046802b011e35245f88cf7036a06dc6948e49189d029e046802b011e2fbc67a8d47036a06dc6938e4918990296000808d011e02943388bcc814b0f44228827d04f209ec03080cd010600ac04780e30076029c4d68e89014a186430785f90f2a04e40ab814f18e5029e0ce819f0be9005e0308093011a020c048808f1afe2fb46788d7d1ada038c01d819d033e11441e8827b04fa17d2000c017014e000443f85cb10620344061847f0fe6217c40d82ef08f22dda053c017014e0002073c1b717b9029e06780c305fa20c443f40178002005c06780c3011e14144768dad0496029c17282fd1062306440487a30fb208e413886691ce5029e05388d101a2033c048857d0c1a1b9c07388890fb21e2c174827916c5039e46880d1019e15f400d802d0f0224c4196824106da124428d40a791a20344067808d0122172c4448823014e15f430687d901ce0ad43c540e78126023404882e904f22fcc6cd843d087636647168d9c814f172c061801b10463aa446888890aae174406880cf01860bf42be8541069e0e6c3d184c9078e16bc0f7821510c9000600b82750002024404780a7013633941bd83bd0b4a09da053c5430003000407380a70dce033c016825b019a030c00d807d1d52090414c83af1a720d643fd4299991e21fa053c0e70dce006c0168241014e1e22073c001002e033c0168253019e0334048808f0ef60acc2df8832814f023404882a3014e2bcc14c8af6814f0a6c14f8b4a8003005c4688093011a020c048808f000214d432687210f8a22243fc8ce50cde1f64325838116662d9c57c8b8716e22c8413d827904fa039c22883d1039a044c05386250bea10ac757809d0349193600b80010c9a1fcc067802d0a0a16ec61b464d802e033c016864d0b7219cc2828c368ce739ec46880d1019e15ea326c0170a6a234432680cf01a2160444287bf10f2158c1c28b8a8c9b234406880cf0afa2f5a325c091011e2da45738b348a6b14d437380c3003600b403e8ea9097209041504001811a024467282b5000114d643f82758186008c06680d1019e1c2c46885050a6614d42df857c802f005c339827510e90ace2d28ab884eb030c00d864d019e0334061801b012200b4047807d1d5212e464783af05fa1aec2d285bb04ea17341be8e3f0e0a091c159864b0ed51aee061801b00fa3aa425c85c68ce7005c43a85cb8b7a030c00d807d1d5212e42e5464d8f1a1e040c68ea88c1b024404783a3187510b6048808f0c99005e00b886e86530e2c73f413b86ca1f243d383850fb9005e06780cd0122023c194813b002e16942e18832802f10b400b813b065219cc06780cd01260244047860d0a5e16a42868833063e21c435d8b99094a20ba35dc08d0106023c35d853f15fa2e8404c8b3a8d7702440478951165d183619480d1019e024c0488bf6802f))))) (q (q (q (ReplayFast.packedGroup 6 0x70c0788bbd07f62e9c0798325094a2efc0f581e517662e941e682cb0646021c76587d51d8e055c0af8aeb0102105e20c8f9d176902060638080864b012c5dd83fb174e03cc22580cd175601940e1841b1766078c5d28087064a3b2c76383fc864b012c5dd83fb174e106c5d981eb177e13cc22580f3008a2bac0788bbd019a2eac0e180db059a0b1415f8bc1175a2ebc20b841907fa2ed43598ec70db21b1426f847b0bb20c9413b441780962eec1fd8ba7089603cc0228aeb01e2105a20dc04b17760fec5d3844b01e603345d582cb02950fee0258bbb089603345d5843903b2077c0ee8aeb174a2efc5d980ef094a1c3a078c04b1776112c0668bab094203c45d3843903b207745758ba5176603bc38740f18942012c5dd84f502c203c4120c6410d9612c2025c0cd1756031c3918aeb03122e9c3b58baf04c22ec45d4804b1f1e198c5de841307f62e8c5db86b31cae03c60b080cd1756090427e80f0882f17245de43fb8e462bac20d8413082e2ef45db8bb507f61274250872b177d1dae06683328e5707a45d14723819a0f62078c323176503b607880ed0c372e9c0c48aea89fb070c0f381e303d62e8c1e6883f177d04de1b38bb280fb036c063841509fa01f2066c0c701b204dc5d1861b019a1c8c129801f05670acc7544723826e172a30dc1371746031c06c81570c362bac754801f0702094a30dc137174603645d8841d066a2bc209bc61b063e04dc57580cd07ea057c5e08ba7083a07640ef8225079a2efc6e68bb708e2129422b86410d6e0ff230dc0c701b2094c00f82250c36055c754841d15d5186e06c8253019a08945d4826b175e03641298733044a0adc5a841378c36094409b8039175e09ac5d48051048e141439b8e2d05ed186e06380d90c36095412c8ba9003e3aa41358bb1175e0d3c39140cd95d6031c06c826d04de2ea45d88baf15e20cd41988ba3019a38cc5d3461f977a031c06c81570c3e2bac0c48ba71d52058400f8ba317621cac5d5833504a51cae30f8aeb02ae031c75480510e551c9e36c86b28c3f2ef423b816b03b62e9a1facbb102ae03641338bab07ea2e8c19a872687eb057c5d383f517610fde25283fc87eb031c06c85891c662eba007c00f07fd033657580eb1766070c06c80cd178209b45d48af10ed60c7c5db83f7177e07945d283cd0d26187c3208e57176a1adc308807500121bec1fc8bbb08a20fd2355caeb022709bc5d740cd89822bac0758113174a07945df845b0d562ecc0e180d901a60334030826d17522ec41128af107ee08d418f8337065a2edc29285ad024a0e3c5da8f490c3e322c305476b81b214ac30d43f781d6070c06380d9094a115c1fb82c1058e2ebc5d6840b855a0bea089c6ab15d6044c5db845908161daa089caeb0226102e112841c8227044c3558aeb0ed6113c22a8bbb177210741ee81c301b603645758af1063e187c5da840b1cb51dae08980870386036431146ab95d60b2416782c3175a2ecc5d786ab08391d6618f82528d573a4c1d084da8afb2eec085857c886b14ac0ce441d84da2ea2116c22d0e660e0401c43e785820b3c5d78bc10216118c7b6418f82ae12840a28bbd038e062c5d34039974606245d3869502060b4c000831f00da09542e180391d5201f40ab83e70326063c20d8415176a2eec5db83cf08960fe43598e571d5605240a28ba5094a04345df803703ca143c443863287cf040c75482d31f3500e62e18ba303122e9c34a810305a6008401c805317620cc45d9876b1f362ed45dd8189174e03cc03181030102107420a8bb708960f3c1fc86af1d8e1aac0bb83e7175a09dc3ac8434883b2eec20e852b087d1dae0298bb503122e9c081831f00962ef40b0876b0102104c5db84a1048239641fd476b82063e6a393c25300623cea229c26d17522ec419a8e9286bf0b84236857a85ff13045e0418997621dac5d1835f176e10e43938bb30002040403481891f1238fc5d4801f04d6114c5d78bbb05a60bfc401804b00ee095419b8bc1177a2efc2f788ed0942176c543435f887204045d881891f1202045d4841504d62ebc17f83c3066e171c1af476b88720e0476a472d8b0e2eea260c589175d10e65d584c1178216245d784391cce1cae1308ba889832eac39584c1175d1cae16b810109760bf2393cbb105be0cc43b18e3e8e430b4c5d782e10b122f02385c4eb177d1b9e1698baf05c2128a0a5c1d300c60c8c0068ecb1db63b7c008824e801b002c006814a8d77093c332872a8d6304341d54695838e07245d1833d1765120606580c70192030c1368aeb020a18cc2408bba8ce73dec5df46719772185c5db466f877a2cf2334c26f15d5197e5d88eb3175119360828bbb02061202325c53b052918ce034810301bd183615682f882ff13945df417781120b1c765417582ea05fc3068177176105fe0bf8bb082eb05f40ba4619857e0b145d78f75175905d60ba82b30c1b2bac0cc833507b3099c5d5438f87b20e3a2e5cbb1066a2e8a2e4c08d176115f61348bae8aaf162c5d74553820209a45754543877a2ec229ac44f1781146e5d4826b175d13be72d80cb00f913065d88f8904ba2ea225dc3c31761128e2c58bc0890316345d7445384da09ac5758baf176210fc16b81011c6510fe2c38bc0887306245d84381866a2ec21bdc26704da2eac5788ba886cf) (q (ReplayFast.packedGroup 6 0x2e940438009039e02f45d58065050a189c36d860102f62efc2ed837f017a2eac08f811d001200c402585fd0a7609045d68729063e03a40a9417b850a00cc26b8bb7176202f45d58065023a2e940438009039e3b2c3078ec704321ddc0ab817b064a2baa10cc0bd1756019408e8ba5010e00240e786270c020dfc090811f003a00c418f83390e52093c2d68bad043209943a98ba9175e141c12284da850b116422a867084ff2f0405e8bab00ca047402582850b7e170c0a980e904fe111c22d870a84ff14ec5e08ba5039e021c00486270db615a42ed8bbf1076012c27640e9823a2e940e7837f017a2eac032811f006209045d6821d052609fc5d8829702f62bac12f80e917510a165e0811d174a073c1bf80bd17560194090811f001200cc01885ad0a1a14141208bad06fa08741b28293050a14fc5dc8667177e17bc2ed89f68527021c0048ed31e56116422a8bb71cca2ee2120c377052902f61c080bc83f7149429685ac815f10c41b0864a80130aec0188009015e094a0f0cbbb021602fe08286aa815f07ec5e081e1176e02bc00480bf021a012c18f8311048215ac2b680b502422e8c2768bbf08e21904138c6b707ed090600482bb046700c412a41fb80120aec0188253059e07ec5d941e18012078409b800900660b3c21a8bc083f70d9c00441e180120aec05ec03104a502be00482bb0062094c00480af17820b3c09b40af80120aec0868031015e11b42378469176e2efc5dc80bd04b60c7c05d803100120aec05e825b023a04841a0833d176608cc0f040bd815e11b45db846917720f442378bbf001202fc0868033003a009401583f90d5e3a9c05e836119a606a405a8125174902f6057857308d22ee42378bbf08da2edc00482bb021a00c40258295175a0b1c5d983b10e8a0c7c05dc073174502be00482bb004a00ac018804b01be02bc14a8bad058e2ecc240865e815f00ac15d8025001200cc00e803119a602bc05cc255016b148c6d740af806600ac012801d19a60d8400482bb021a00c40258121024a2e8c21b8ba5177202bc2958bb706ee1e1c33940af84b616041d187531875002615d8033003a0094015804b17560b2c15f82c517662ebc5d680b90c662bac05a8cd306e20024441825f175100265d582cb176602e41668bc1001226ac5df400997560b145d682cd1782151c5dc853b05962ecc05a8371174a0d8415f8baf009600ac15d80b90c662bac0128527174e09c45dd80bf021a12f40d486490c9e183c35f8431085e00241e884c7176e02bc0468bbc816b2eac15f8baf009600ac15d80b90c662bac1658bb3004a149c5d380df04e22eec1628bad059a2f0405f80b5006600c414a8e2305ea0e9c0fd83110bca09042b58bbf024206745d18859176d02e60128bab04e22eec1628bad057e2ebc1658bb3059a2f0405a82bb021a00c4025846f177e02e405d83b1092a0eb414a831f06222e9c1d983bd0a8a13cc1a4833f0eaa2e8a05dc2cd178211a45dc846d176e0f442378bbf058a2eb41658bb3017e04341b08371174a06a4386864881730b345e08469177211b45db83d108de2efc012827117760b145d682bf175e0b2c5d980bf017a02ec05c82bb021a00c42ec856f05260a54156836106e22ea45d28219097a06a4324864f0bf21a6c01f84dd15d613cc1fd4271859a2f0402584630c3109062f185450b5907ae2e182510a61079e16684a50d75078e227845908aa2eec5db8bb901261bfa0f0c2c71759004e0e9806301e6057c0f081e30c16183c3568eb7028a002c00981db178209c437d8bb683c703cc03a41e183a6018c07980030012001401f81451752190475f82350d6e1bec5db852b1782076e22782cf1d95070e1b083ab17490636236804b05ae0004319414785c603c60818f30819b0b5c77840c184ca2eba046c0eb02d601d2040c2c91b4501f602582bb058618cc5d7407b84c209945d480c1175d012e0668bab02fa012c5dd807b08922ee40788bb700fa2ef420a815080fb03345d5804b177601ec2268bbf03d62ecc0f48ba30646077c5d381e5079a03cc27a8161076a1d0a03dc04b1776070c0ed8ba70e462bac03d8bb303ce078c0f58ba3079a2efc279807d01022ef424f8241028d02063918aeb031a1c8c57580f1176e1054040407d81e22edc0668bab018e055c0b08159177a1054266808d175209745d7407b80962eec079872315d607840ed8ba701e22edc0668bab00ca070c06d80c705961894330807d174607a45df84f3076a08140ab861f082a396c010807a876b031c06c83b3076a0bf45d7407d819a2eac032804b177603cc0f081c305963b2c76f80f1176e0c8c127801100fa1f541eec161177907860258bbb01e603c45db80cd1756036c045808701722ee45d283dd03c2078c0f28ba317662efc0a5849f1cb610545de41db80962eec07980cd1756070c21c81db03b207745758ba3174a0f345d9808705960c8c3ea826317620fd45d78b53178103ce07780f30c350fee0c48ba6864b01d400483f881e303345d580f102fb099c57540f181e22e8c19283fb02fa02021fdc04b177603c45d181db174e07a45df84f3177a1274517432580962eec22580f1174607845d28087038603345d5806503b62e9c07981e717660b2c7658ec703d22efc20b8bbd093a0ff2078c04b1776112c0668bab00ca) (ReplayFast.packedGroup 6 0x1ca054c00d17560c7c018872104a5003605e8ba3001a0c8c0548bb2801b09945d78007176e051c05e8ba303aa1294004810d00e6003476d40a982222e9c1328baf000e2edc0548147099200545d280bd17460024086804b063e2ec41de82db075e2eb46138089029603ac4578aea82970754252835d072104461328baf0222051e0038bb7017a2e8c08682d105aa2eb45d98323048211c2088c0bd1746051c079807317760c8c0888bb2828f001c5db8265175e02f45d184a501d300240a58bb317620ef478940a984ca2ebc05e8ba303aa001c5db84a50012043402582d702f6008c1c88edb0152055c1918ba717660f0428f40238066008a054c265175e0b5c0bd80bd174607540038bb7094a002408683911db6057c0ac832315d6051c5d940238112022c5d68bb908d22c7a00ac007176e02f45d180630012021c0e681a9175e03b400a8bbf08ae09c43144015802a2f040118bb30bca00ac0d48baf01d2009402580ed02fe3e4c06f402383522ebc0118bab017a2e8c19180a8835300545e08023175602f45d181cd010e001c5db8009021a0094015804b05ae05ec0bf80df0c66041c0858aeb174e2eec0af844b1762164c3ea8bbf063e0c8c3378bb282ff00545e080bd174607340438007176e018c004844708d211bc3148bb9177e1adc1e884a507fd02be2198bb8815303a407680151782008c5d580bd174607340438007176e018c004804b02fe3cac38780a91d4e1ae42528bad177e02bc272417f800e2edc012802b0096111c22580df1776041410c40e981da00545e08023175602f45d18007176e00cc02580dd05c60b745d98bad064602a422b8451177e2ee421b857109d90056260801501ba001c5db8023175602f45d1804b05a20b545d68bb3043a0c8c0f3817e802b001c5db8023175602f45d1810d004a00ac02580e9002a038407980ed00e6037c5dd8baf0646118422e8bb317622efc5dc83bd1f4a1e1a00ac0231756030405e8ba300462eac00a8bb106462ecc0038bb708b20734004808700c618a435b86270db603a4019804b077a0ebc2ec85690a7622bc57582fd18be032c5dd84371ebe2ee200ac007176e116405e8ba3039a002404380630c521adc3138601004600545d540e9800e2edc22c8023175602f45d181cd010e018c004831f00e602fe31386290c021adc00ac24f002a0fe2039c007176e02f45d1810d004a00ac02580e101e6037c5dd846108ba2efc0398bb8804700c401180bf01da21745d740bf804602fc01881a905b20b7c1698bad17662ebc07480a88353008c11940bf800e2edc012802b0096111c22c845708962f045df8bbb05c23e1405f80de804700c401182df024f0d9c12940a9817a2e8c04381cd021a00243ea815700c6189c34c83651dee01241d9820f174d008e5d9819b000e2edc05e80250056012c01182e10152111c22581e101bd02a605e80070336008c170817b174607340438bb700c60024086804b0c4e18a431286990d6e395c0eb8471177e11bc1fc83d1177224bc0548393175a0d842a38b96804736c4011852f0b4e049a0a2c123024a07ea003c007175606a40be4007828a001c18f80310a563b8417f41a9800e0c7c05e8ba3006209145d98323175606a412984130dce2eea122c1a9028a0094015804b0802193406f82e305aa0bfa0d4c033003a13ba0a2c0330812001c18f80bd17460024086803300620374223846b08ca117c12d8bbf17722eec5d581d5011603cc0d48391028a1012101c15f174d05165d1814502f906a622f8bbb01e602f45d18063088e11ac5df81d5001211945dc808b0d52182c00380330282127c2028bbd081a10545da8f4915d5001e003845f177611b421f40078066396c0d48aeb048a2eac08980310096001c1698202848b05f40d4c413177616345d78007031a14d20a2c189082a0f745d34007817a2e8c0318009021a00cc0a282d305aa0b445d58bb3175a074c04481a91d9603cc5dd8e5b08221ca430084130c7e2bac23b8006848319943944145817a2e8c004810d004a00ac02580df0c6603840838aeb174e057c0e381450faa395c001861100e9080e0f18bc10a5609520ebc0310eb106a676f872881d30c7c12b40bd817a03a45d782d317560b940be40e98cd202f4064801d056502f601580e9017a04860908baa8223080c5d840e9819603a45d980bd175609945d7854305f902be223810d006211b42378469176e2efc5dc84bd03520f4405740e9817a2eac032811d174a021c08f8009021a00c41bf81cf01d205ec0888eaf0482111c236846f08d218a45db8bbf17721afc25e81a907a20d940eb8430848302f40d2cbab00560486025826504ce2ebc3198aea822303a40bd811d174a073c05e8bab00ca021c090811f001218940d2844b08922edc5dc81110c2d0696074811d174a073c0438009017a2eac032817b0c4a00ac012804b088e037c0d28bbf17763e140828baf0433098c57541a5889a07820bdc0250056012c07080f301be118c5dd40e9823a2e940e7837f023e00240868025005600c40258bc101d2038407980df1776117c230845d176e2efc5dc85db097a05ec24e8bbd034a1bb435e85fd09c2075e29d8241175906960798bbb08c22efc22e8bb9097a02dc75786d9034a13740fb8b2b174d05ee2f9872703ad03a65e0827f023a))) (q (ReplayFast.packedGroup 6 0x95408980050192012c08581e317762f04225852b176d000e00180391756001e1b3802b15d63a5420e400380562bac1ec8007175e000c005c02b15d63a4c20e4007800600ac575826904c6001c5d482251755001e00280c900562bac13182531755000e5d980391756001c0058003063e00945d181d3000a03840158aeb001e2ebc0838ba702be187403a4007863e00945d181d3000a03840158aeb00c23b2c75f8007001a044a003c02517460014070802b15d60184003804b1776110c0858ba7175e1a4c0e18048801b00140158aeb020e0032012c0070096053c0ba8154800b0014007c02b0cd100160028bae801b004c5d3400580562bac002806d07b10016000802b15d6001c025800504ce09b40068bab17522ec47b682d31d26089419b83351d66111c196800f071e2ed401f8bb7008e009471a8ba6807f2ed45d98bc108d6119422f8401177e17bc13b819e800b000402582d701be0014006c02b15d6099c1368bab046a2ea2002c04b000200345dd802b15d611a45dc846d176e3d7c35b861308de2efc07982d700722eac294800508a601d45d18bb11c6a080a002c02b15d6001c0028041007e2ed45d48e93044a0e3c18f833b017500e60be802b8c9a00e40158bae8073193401c8bc1000201a4025858d1776118c022402b80ca2edc01c8bc1000206245d380690096003416b802b05fa2eec06f8bb9076603cc225846f07a22efc1fc81cb09e61acc76386610d8a081423d8157098e01c60298ea880cb00e45e0818d175e019408282f680cb00e45e0818d175e11b400080690096011606f82e1066500e62c38bbb00722edc22c8e2d176a0f3c1fc86b50c0201145d580650b122ebc1728bb117460c8c5d982d501e10196082872904ca09845d68baf17520b44205404580ca046c01c8bb708b2161c5dd8e2d176a0f3c1fc86b700ce06245d38621175a0b2403886950c5203b45d78235008901c65658ac30a35019601c8bb708b2161c5dd8e2d176a0f3c1fc8ec700ce15840008189174e01a4003804b0a6601940288225006e143c29785790b862e8c74987331d2a071c5d78bad176603b40bb40658ac200e42998045045a1302022c587177638b45d48039176e11645da83cf07f21abc76981050002012c5d6851b04363db4169845d17720bec14b8080807300e422f872c80730004034800700722ebc132826b17562ea40288225006e0f541f087368073000403e8189174e01a402581031ee218cc7b68bad05aa2eac044821d05ca2ecc032807b1746072420983231776093c0798edf03b500ae23482d70c65008e025846b00560b4c01186f8805711ac5d78409006a219c251402582be172a011cacb020e2e9c0858bbb00272ec418f833506622e8c0098bb2802b141c28e400f800203b45d780f31776012c038800f0dfe2edc0758ba71746008c00a84a1177a062c5d84015800203b45d780f31776012c038800f002a2efc7c2846100da048200ac015174600040768baf01e62eec0258071001e1bfc5db80b701660fdc3598e5702920c7c1bd4023809603ac5d380e1042603b45d780eb09762e9a00ac0eb174e03b45d780f31776012c0ab84bb1db1003e57580ed175e0b4c1ec400d82160332004c009018a111c23f40098002012c35582d71f09001e0198007176e00242238451015d00260068bbf00e6003c0118015174a001c5db80bd17460024086801d004a00ac02580a9175e3e645dd8039174e071c0228aeb0c66040c2338ea91772055c0458390807301cc0068bbf01522ebc01180bd174600e45d5800f01d102a601c8332804700345df804b004632ac0074023800e2edc05e8ba300722eac0068bbf021a00940158023038e074c0a18ba71766062457580b117720f4405480771776098c37d8baf0d6614841e08e5716de063c5d840a981ba3912011c039175602fc5d9802305aa0302011c0a9004602e45e040a9817a2e8c01c8bab01522ec418f80bf176600545d280630012012c7958ed3049a09945d783bd05b60e9c5d683611e3e0a5c17c40a9801a02a45df40bf817a2e8c01c8bab001a2efc19180a9815202fc5e0846f0072069205fc0a900722eac0038bb7017a2e8c0318009017e02e600380390ac200345df8033004a00ac02580890116046c5d68bb908ce10dc06f8f930a922fd2054c039001a2efc003803300960374054808901162eb45dc82dd086e13b42a48bf5023502a60548baf019200e45d580bd17460024086801d0faa055c1318ea915d502a601c8bab017a2e8c031800905a22eb404482490e5101ce0068073177d00e60068bbf007201ce06e804b09c900e601c8007176e02f45d1810d00620ff43598e5704a60c7c38f8136807301cc0068bbf000e2edc05e8ba3001202a409f80b9178200e4575815f174e02c43b38bb8817300545d28125024600c405c40a980e600345df800f002a2e940928123017a2e8c004810d006202a45758189174e071c01c8bc1016a008c12d831f0fa900e605e803104a600e42ab40a9817a2e8c0068bbf001e002408680310152188c0e98bb30062049a058c4671c8902a60068bbf0066022c2d58bb880e700345df804b01622eea007c0250056012c07080f301be11845dd400d800e2edc08680bd174602a423886410d6e00345d581d5094a0024039800f1db501ce0768baf05a6) (q (ReplayFast.packedGroup 6 0x2aa20e1c1c31519009618683951832068c5f18024849b02cc08b4249861a0e545f48c18817b157c05e4245872a0f1a120ce7304463c6a11bc3d103ad08d6377834c81cb156c07242338b9e1c42040c38b1b76133c0d08080845b048c26784d9145d006e267801a809b15b43a58465009908965f1834c81fb1b34262407383ea12bc03940b1844a03f452880af0436240c01388bd016225ba112c21b01fa29440578027120622f44db8a4712de07d474585410b5e12b4264870084430e6c2e0834f012508763ff85e881fb03f43c68a5081fb280c528821b148e03f44b7403985de00e210dc55b1445067e1e0819e843317ac66f85e881fb16bc2dc8027095a12dc07e88bc82fb132c74140fd8c5a05f2056c399194e34c42f4409181fa02b200cc0190121067e00c819e842b006443d40938032024a009c0190025065600c838e827b00641eb41178032363a06fc0191b91035e00c88cc81a7006408b4077803201da062c01901bd00de00c80368167006424640ab83f2205a037c2ef039d01b61468c5b000d009e2e780270ba62912035c46f09d501a60fc88ba804f174c52185d300d228040358027127e0bac51d8c271cf61e34264837f095a01b41db85871dae1a92013c5d30ba229040138183147d01b603585d300d2280414b82eb05f22b62035c5d30ba229042b58a3e80d3174c52185d30ba2290401380b3147d017e2b586e8804f174c2ea89da803304f401380190ede1342014c3eb00290066407813d00be00643b780d7018a01bc03484b500d6125c20340198efa009c06b80d3018a00a400c813d00be1da441a87c3042a01b42568195092e02ac40f84e508662fec4264215804e1da40698069096a1972036c4b500d9084e6b58b9f04be365a035c02701ae034c035806903220efc3ce420f98962c2412f8c4480db009c036806b00d22dfc65c83c1041d08166568c56832f2c6412e8b1681ab097c64d4027827a009c00c8197048e0354062806d00d208620cbc213032e08141a9880e840b081440780d5018a01b4034821504330bf405342158032009c405824683b7076c6624205840a084e0378069096a18c2102c19706b221b425c878d0f95065e09e820501a603140358069096a08440cb4205840a203a107c20f00de01b43a0832309423602107c06b041e32c42508dca841f01bc036806b0e8232fa102c78100bd080e1348b6083fb076c661419580d201ac0ca41fb8ad61bf20a8c151040d04ee445898c8133026409d41b783f606dc0da8c3c83f7000c0d98be483cf246448a84d9124d026604c81b903662f2a0e4c983039226120f1cc011bf610f46fc41e1810e32220edc1db094a127c6f541db9bda12846fb41d780ce116476441d3996e32a42c58cbc839f156c23c858f0ac21e3461384ad09922c320e5c00708d2061a0e3c513051615320e2c1c5039a071c0e98ce2838b072c0e281cf1909072e3d08c6e8123024458841c9932a13644bf41c394fe2a920d6c4cf099628e20d4c39906e906962e7829c833f17a442985ea831f02fc55a418d893a127c65f418b94e2157c4a941898ab61c0a054c0a9077105fe0f281ac82fb1b8434f81fd1d0e088427c416182c22bfa0bdc1f91b2505de0d98d9282eb381c7058c0b173e10ec10a416d87161bc20afca81154100fe188803e82b316cc618414f8ab20a9a09ac0d90269052e295835e81c7038c3ca414981fe01620a3c5cf182d050e1d28dc2827f119c27441378aba18f209ac39d1a69049e0ae8b42824728b452284d3147504861218f37048d03ee07d8058823b16bc4c4411b80c6074c313411185be096205bc0b706dd042e4d089730222259c25985c70f1a16f408540cf85de033a089c4d301e104464c88981022212bc4d08113114104464d081111062256a088c111134626044c884d312f211e427b86df1c2a26742d98c310ac21b8c36481131142050425483f317ae265a089cc8f12e504464d08111096625ca088c78d1341043626983288217042c4d18b9b1321042e4ad8d771345041e2dd8bd70ef620241708af081e7109c7d9842481e307e400d40ed84a208da074c5b307063c6c3d7867e819b068468940c38b760caa060c55d19f502fe2b18ab2817b027c70b82aa817715ac02640b98aa2152c16e857e816f02247724073828201ca059c3990ad639ea058c12d1a0102be2dc84d08127024c2f540a99d0a0c9a024c0670091025e1c185e081270f1c1e288530bd1020638a868d0d9e16dc1b5407d857a396a03dc08b012d01d614688e1180d01ce096816d0c861a5a032c55108d21cfa025ca811555012613a84590c05011e02886f2808b0a3415b403f9832068c1ca811d0c420d3201cc1f3025a2f3a015c12d19a10096241828e804700cc01081348027024c23384e6801f16f43778346801b0a947d383188017168478c40099ca631b2003c28d0aa100162bb857f08d21542001c00300562bac0028bab057e0b2c162825f175e2ecc5d68ba917620ef4306400580122e9c0018005018600ac575804b000e2ecc16083e7175e2eec009800a801300140838baf00060b045d982bf1756154c32f40038006001406580c901860484002802b15d600345d4857d00122edc0158aeb089a113c5df8bc10a56008a004c02b0896116422b8bbb178200245df400d844a0014064802b15d6) (ReplayFast.packedGroup 6 0x1a0433b82aa805705444fc899f060a29d449585d50ab6012c1a7802b11d1012e53a855b02a227e44cf887f012609fc11c8aad14ae0fac00a804a818308ec060415184da0d3c474815115122a9c25785c1058600fc4cf85af156617442aa8c67125509b60a885c1007e012a0a8c1a3072a18840a8424b8b9e314a124c35518e107f62aa855b144d035606a8202831b06340fe4235895e383200fc01f0f6505460a88340807f0e5460c8423046a0c346c881a70356123c00e8033067600fc2d082491ed6092a124c3951832108c11a81ab061a3644247801d00660cec01f85a104920d3c0d383c91cba092e21980b8846b3d545e2422f8f8e254a103c21f040e38bc29c417990b6290a0b9c48709b205ca007c5bd001e0d440bc8e8a80cb141c032801483d716d419387170de1037628285bb18fa2bc406e82e11cb62f5a0c0c3290439056e3f1809682a30d3c0a8407d80fa28ca0a8c30d05f608d20a7c55500f501f603e8a30817b0ba40a7407d8a0a02f449e850b0a2e01f4400825a817b25a42d780270476287405e88fe80fb01f449e855d1362009c4b480098b5e002203ec50500fa145c2858a370b76340c13a407d946e01f40a88a3082470bbc40e407d80fa27fc51a8969146e28c432283510b76141437e8bd7136214c451c830304961ccc091837f071627641bc8375028a08bc389822c824716d40c0832680fb28d42aa896905de0bb451c8a310a0a048c03e89d902d208e428c412392d216bc0138c53136101f651a82ed1472158c1778a3714622f5c2dd85050a620ecc0f58c47061a01f41ae8db506a60cc419a88b710ae0ddc6578b7b024a056c136812318b2016c6af42ed81621bf451b414f8476053c7d38d8a85c71bf4058415182a22f5a160c5af12dd08467a78db3042105de35386850d2205da074c4d301d10ac6158888e857f259411d8934857b0adc15c82d1115d070e0a98f3b018e0bb20b3c16703862a1a13dc3990651077610585a9000d05a6177824082cf070c15f40d581aa059c0b4825d05c6128458c4169969e128458b4167901a09a4131881082c707740ef8b9482c305a43af81631821049e587827b02c2049c0b38b1482c309ec0b08b0283b735ac6e2825d1b2d067615e819c81ab0b042508c9101aa2c720c6c18d03b5091679d8d2d003a00cc122435d81ba3d820d6cd651712097c6c4408f811e06b40ae8169163a099458c41ad835a2d841328b78869b12641a4c5a30b8d0b061718d56822304442f88e7a809715dc271804b058103b614480ec863f12cc74541b7836e339c0db862f185508fe6ca88671cf503ee38380fa8167169c11f80b282fb174c0be40058a0e0012187c5cf0ba62a6a0e0ce770381092618f85c304910936018801d00660932166c031061e0b32007c30d072a003c60c424587e212620bcc30d072a05e41224345861a05c21a1c30d068632d41d1821c86870c341d18170853f0a7c6b442f78dca0bda1a0c39515a900d601a8bc6867f15840c1433d885212fa19dc50d022d0ce62e785fe81db1444076433780163a3a000c66b000107862ad8ca482e7174c0b9410d8b6604320e6c1cd03c10cce2a0873b0b820e6c211842d03460c3460c8221050e2cdc3ff832b816a08d2194c28d0fae2c020d3c5410e7617040d181a7183102f617480bc83970a34435801d0042072c2d48c050415072e00381cb08650c96463890d05ee297a155c2e90555071e1f481c704b500667308018846b0c3411a8376864703641e4431f834630643108be3068503b618780ec86230d1479c834281270e6c2e0809285ff15542ad890e8517009c3164065851a01920e3c28b038e01fc2b68432844b08941bb42fb8c42341217bc4af18d10bd621080b085cb15ac10f426784ce317a171c80d16b609745b942d585de0b5216fca71153210ac55742dd8ae215bc06242db87a6075a16cc55b14d50b5e1ce857485ab0ba449b42d3954624a40fc8a16859f1554557429b85362ac2166c5c1068e3ce42f542cb938a2832164c0c9019615fa163c5cf0c110b162ad8a7085872ad455384d3151101a603488b28583063c6f242bf9e422a6a15dc14119b1057e2ae855b128d012e540804b02be132c54542b3813e3632158c8910716225a04cc0990b8908c6582825d160d039e16f82308133026412f80e6800b00142a6422d9dc20f7c1e4420384061fc45aa82631ab5080e6bd82031a9908166b58dc504d22e7a0d6c1ad04c608120d6cc5102b6328a06cc0c901b20832091c2bd1caa01f201ec2e31dd500ee1168123035a2932001c03d0076000a156ca851532136455842a782822732035cf4f00d50426084847e853b02c44bb41779b5205dc77c40fb81f60ae214cc3eb1b3e1262147c5d1051d0a562aa862c852709cc183428f8ab218b20f5c51103d50a160588a52834f0dc41b9407b8ba2069a032c0650a99003e1a8800e80cf019c03d414381b2050a13fc5d50cb509f61338ef483031c5c0c040cd890e13640664277885614f20e1cbff0385094613e829881cf1fd441280e719b9015e02b82b080031414000850904a1095628a8254833b067426b85e684eb14143bd83d518f909c62e0821d0bd20b841a6425b87d2096a133c0c901ba11fa128cc7d04a2145c12dc50507de093212bc0cb01e5095624885ac80af015c15a424f8996)))) (q (q (ReplayFast.packedGroup 6 0x39fc0868e83095e0e34381868b0dee1b0c0fb814d0bb2195c03180410c721b1c1c185ff06c2027404f80a1011a004403f80670102126c04b8043167219b46864097999619b4594408189560b6c2cf40678b9e134c2b385b30b3a0c24255804900ce14f203fc48b06160462020c3610082027c0da8d1700863354008c11b0faa3cfc008811505020dba020c445181201041908b9c80c70d8430a8f9300c613ac233846b00fe06d422283e5008201240f18321171d01fe03f80810086343c11b8d0a8103333411b8cc880ff12843ea86b11a15018e0f281e900fe31ec031810f0faa06fc0088115013e02da03fc1b3036a073460e8d2f179101862ec84e3007a156c23c806d0ace15942d984d300d62b8c0308acd09f60424370845f08ba1b3c56f8ae110b60f442fd879880c307d40fb81f100c2117c22e8adf15c20f4404581d680c311fc2fb810501fe2b5c55d8abf00c2038c307873480db134c2d985d902b20b1c38c871b0c0e1b942c784fb00da2ba4571846308fe04141378aba80db18547c98ae508de13ac0f28ac9036606d45608d2f157901ae2ec853b0ac60b1c036861500d62b92036cae904fa2b8a01ec06d050a00f2036c06d09a6030c03f808102da1c6c3728a6f04920c92040c831137901fe03f8097141101fe38e86a702f6282201ec06d00fe27f41b085d9106200f203fc33700db29c45148a69034211d42b182d514ed00f603684d309c627ac04088f7071605b438a868d0d9e0c1c709814504e610a403f82ff121e18b42b18ae9007a2b72040c06d0342020423a85610ac626fc4e081450b76081a036c145143e0cdc53440058a0e153400282c900d905164868a6514e626f404089e4817f22c44568337006d01a62e88294806f230c0a28036809b1574004403791660aac026830302d623141c282ef0546226401b88c1070a16d40a883b7117e158434f850d0306153434682931155013603488a50b7a0aac01b88c102d602fc45580c30a0e311c45f8037118201341f188d8817f02fc462416b806e05ac4604069806e2304034816b816207ec45f4069914a0aac45980c3118a00dc4608069047205a416088aa80d3202445f4037918600dc44c822f00d2229412088b302d6358c4624241806e09b444c422f8ac608bc05888c480d3230c01b8831055616bc0344037918600dc0a2c831028908be46185610ac6092c46241458186230c06e88be806f22fc06188b3006e1584398850b1012141437a82ab028a096c1ab41458472230c2dd82ef0e621e044628d3d04822294455830d049a065201bc8c30b760bbc29d873105c623142b1828f0a622f54061850b10121bd4117823905560f5401b8d3d0482051445288ab061a1d3c4418eb31b690a3e28280c280d322cc44c8069051e347a136c5591186009c41882ab00122292125c6fd117d04f62e785ff0d1204f4125416b8b6a05aa08fc11f04d903362e980cc8003170c00042fb865a0bea0d8c55d0361009601f8024863b04b4630421f843e09cc70742c1861a01d206ec8090a12037205fc899017e22ca142c1f902b5086e061821b11ea26bc2ad85af004e18b434f89bb192a26a405589b4843726bc2ad88a50b5e009c47a812d0bfe39d418e8239101226e2061ca3d14a2030c4db833114060b0414280271d16291c25684cf03c2288a061c2c1004e030c342821b0bad030e1988a0312de240c52886dd117a12dc0618a4e8663086c523833103f2240a198c2c1004e0cbe3168818834b03a403e413d8606069412e8e6c800f141c00388e102790ca62dc8342864f264c4c78e2912d906ee2b585bf15a606ea05dc5af0aba1bda009c01301750c561ca822485e727744f8833713d90bb66b184b700f10b9668a8d0885c312cc25a88df119e12b446b85d309960aac2d781e111910b561f58472858738f41df8b948557228c44f83371139024e1a88092852339047ae83c884db0cbc79d422f983e1462112c30d044908764aa823b1335076643e813b03f20afa0ddc2d70a0a0b941488518831f017425983f082d70b9c0a8c3850bbd03ae44d823b113d005e4a982f905aa090c1178d5306b22b3c0c5899915f6386413f8a1704e627d400b830d06fe0dd2046c0611d320232020c06101d63a64020808c818b11bc062406980d2224a09fc4f502d63b7404640bf84762daa036cda500ad002e53a800b143224ac55381f9153a267c2d7855b08f205f4544402b93de04fc2a7400b84da05444fc80bf00da2acc53a855b0556267c2d78aa708f2002c0f781bb1d06132460a8ab519422a72005c26d02a227e405f806d00560f24179821d155a002c52b402b855629d42ad899f0b5e18ac30385d70d0a2a9c23c826d02a227e405f806d005627440c7858f04d6306a036c28d1b9e01b43eb89f308d20b2471880568377066c4cf892b055629d42d78aa70c6e1b0c32b84790ab602fc0a889f904da07bc0ec80e5037612b4094848f09322a740d583e5062a11040b88ab2855702fc0a889f904da173c2e88ab506522aca05fc15113f209b41bf839707322ad455682ab156602fc2aa802b13a216d42e7899f0b5e1c42155c28d0009054615581511256175437b86d5154e2a7442d8a888557156c53a41c1825a1b740fa81c084db24ac4ab802b13a229d404f899f0097157402541518b5e267a025cc6d0476) (q (ReplayFast.packedGroup 6 0x1d4400c874d0eb6306c70f823903961db201ec02b0076008c0428045007a21043f481330ca21a2c0b787cd00321ed40e08739096e1e3201ec023011600f43f687e50086384a01ec02b0ba6008c01d80450b5e021c04580491056121c01e84c48093021c045813303f2194432b8e790d4a14dc2614045810e022c042879b0f1e0c9c3cb81f9090e03f2015c02b10d200ac043884101160114141882a808b00ac19385af161600f673c8189102900ae01d8023010e022c044803d0eae1de43b08201099e012436b874d0d4e1a4402b830d00c61db4146817100560dfc0228e870e49018e0318760807b008c043808b010a00f442a87fd03f203f4243883c807b2c2c043808b00e204cc32886591cf208043cd85af0bae00f42aa8848807b021c045802300e204cc3288e7904021e6c01e86531cea072c11c884518360b043da40718046021c04587e90402010e36986c10085018e04581d080af008c04380890ea208ac3ab4053810a02240d880531cf219d201dc77300461fdc427803b0266218a01dc0870116194473c803a80a7174c043808b00a216442624051810a02242ae8aee80930e14043808b04023bfc6dd404586a63682021c14d0fc100f604380890d1600f43f4885504561f3201ec68b1cf2021c0458089040213140ff87da807713142438836804700ec011884f011600f47098836807b00ec011808b010a1b4c36081ed1041008e0018c95007a008c25980368047010c0458087008a130c2648e130402021441e854100461d72022c0870dae1964348831d02de0112023c4b3000501163ae808b05ca1d3400787508087000c2598790807b209c64a87390f36021c01e87cd02de1a3c32b831d0ec100f63cd8c950e72003c3da80730ec100ee43188411056121c00184ad0106021c04584c5064e1b5c348816f05e6003c01d87b90b72085465383550992129c39e403b90d2003c3dc882b000612b404384d9094e12dc39e402383821eb200fcf37057100560ef80c4800717341aa801500063b9c02380511cce0cdc0904003802a007c02e85cd06aa02dc74583b30b8e1e342dd8ac3092e00ec5628243048e3cec14b82270046220444a803d080638bc7d980cb01b6397402c805703561e7c0db8175077a07142e280ef000500f674585cd06aa01fc2e385bb15862b1479d80230f1a2254440805d048e089c01a83f10b4a03e4631812107860ef43cf8375036606e40d78687115100ee00f80150b8e125c74585bb158602dc19b85c70b7601fc2d0878d0b9a0d5474580370076008c0a9829101b61cfc71880b911e608d452440238b9a049c1e1808e803f00542e683550b8e0d342d085170e1100562e68355016e3a2c3c68043002a22041a68023003e00dc03c859a803f007c77387050c8e165c79a80c9020a01e419b825300d6076c075829f11b90056021834d0f1a17341aa80b700fe3a2c7818023003e011400a8ee70e0a191c2cb8f350192032c0828079066e094c20482b9011a038c0668d1d093a348200ac0b70b9a1e3403f8e8b1e0601140218079007a0cdc00a8577007623cc15d821a807b01242e6807f1d163c0c05b878d008a014c094830f02ce084c257803d05b23402029c5cd06aa007c745822c809317341aa801f004601fc7458f030786036472e825300f2102406a404580fe3a2c19381c9095e335c0a088ef03ea34fc04e80a08087125c74585cd06aa01fc05b878d0086014c1e183bd00e201e407383ed1196018c19b804911ce010c74585cd00a601c41e180e707da232c1aa807f016e1e3403c8337077a018c02488950132066c44081ad07ca0114368813911a9011673a88a7055616bc1c58c6d017e226c022808080c70d2c781811f06ee026403181ad01fe0ac2031c1e709a6018a07fc213095e2492073ce8b0b9a014c038804306aa125c07382a10489039e2e68355009200da038c0791595014e02985cd06aa3a2c2e387bb0b76039c191825880a7029c021c5cd06aa3a2c77381c31b72103c7c8805300e201e419b8e3f0192040c12c80430572038e05b807f0b9a0d5474580e3019a03fc01e88dd0282326424e8c9281ff13c414f40e3827603ac0fa887c819b076c64b84a51acd02de72585c6814301fc2e6835505560c9c25783c305860724102409d80fe17341aa82ab064e12bc74583c301b20b0c7c48e3f03921d8c0ed408d90fa03ac04687c0812f16e40ce408d80e6222a040cd3b118e236c46a827711c501fe03c8a8300db0cdc03e4049824e0f0c0244003800604fa024c049040501ae15c80510241019e17482b28033170463c83a318ea304c0f280190bd1018e265892280c31754072404980c20584024815d032d0186107823104d2098c621404982c21e0a021c04304c209ac69240439a36099468c40418606352c1c287bd04ba07aa01ec9cb066e26d2008c4d30b6617642e7803d0ab611e4035806d0aca159c03081e1019a39fc31c87030dee043474184af071a0e0c363868b0cae1b0c0fb814d00c6010423e801106c606d40e6808103da122421886bf0c521f9c425831f0f610046269803d0ab611e42d9806d0aca159c2e7806103c239fc0868e83095e0e3437b86c303ee053432b86390d8e12b40088445037e0f940248129021e12ac24284988023134c01e855b08f216cc035806d0aca159c2e7806103c2) (ReplayFast.packedGroup 6 0x3440468f1d141e003e19b8000800b003c4188004801f2a4401289e9001e24840148063002229f2012c00f10a20014186839518320d145f1802500c6150439d85c1044209c459b805e804b003c0028395068a2a7c2aa830d06ea09cc08e8563029e1654013400f931201144a7855d1312047400283391cea362c005802513d10016002800f1531009e54082c6801f022c0028a690ab626244e48303023a0ce473a803b063100160238001801e00d4002897100020a72007c035000a003c020802d01a2262c01b807d12c2134c067400f806a20c40164005804e00d40168005140a003c4ef830500fa325401b8041120a01c4096831b14b20bdc3414027800a030c01680351062202428286f50fbe017428487bb022d001601a8005016200040208035005a0014068803705de33f434f803913be0184194855d1281001606180350072009c4ef8041005a16f4177800500c21a7c67e8d61006d01862d7828a800b15542ae8a55000a2502013c0410b5e00d4016802701860bbc03080d1006e3e0467e40618dea00d42ad855d03fa18ec0e3893a807300e4030823900820bbc0618809034a296201cc061047200d401680b11012034401b80391209018601a8e730cfa1a7c020802d05de05a40558cfd006e0d4c0b28908808300b401a8327100e29242de80c30dea202428283ef07d208e451080d70ab609fc1798c4704aa0d2201ac0c3005a0374016807d006a3254030403592e200d452c807d1372292450284d3008100d601680b10b7200d437a81070dfa07ec0a5827480c3018401b403592e2019c50285af149200b401382ef006a2892033c02d00ce02bc01b406780ce018403e4067805a0374058406192e226e45248073120900b6016897480a716bc09e402d805a241a028c55b0bad00b65258051005a281c2d78027009318b401ec69f015500b601e89e1005a250c48389751452362c7d38066807b00b44a1855d12ea009c1578677007a00244dd403d805a250c4ba81a304e60302016ca4b12ea00b452d804914ba02c413d89e1007a28a2024c5d9005a296c48389750b5e01f405985b300222784028808f058d00b64ba89070b5e009c2aa802d13c21c0c73c817900f900b64ba85af004e15542eb868500c229741cc804913760c3460c873b0b8215040168b37016a0c52024c0b112ea306c029823901420122030c9750b5e01a438a8c8700f901462ad8a28806b156c31b862b0dca181c0e7402d996a060200acccf006a082401680510732339465385e90286005201ace5d002600d202fc30d065500d61cc807f043100b601680b9172900b67308163015e0832009c0350b7e15ac2f483bf0c8a00d40098209005a010a009c05f05ae004a016c0350b7e15ac2f483bf073200b40cf805f05ae01dc264886103de0184193897b12be11e42ad85d515b63a0a030c06101362982030c15703de156c720808303a60184153408393ce020c48b40618b5e12bc04b8061134d025e25785af012e039204dc9c314da01cc4884097828211e45634035806a02fc5564035817e16e40b18035001e0e6467281110bd2067c16e827b0202090c0534035906202ec2b881630b72000c05f809b0be2067c16e80df0202029c2b881630ade034c1218035158a007c0c78317012e0bd205fc00b0006124c23940bb9cf602e61df8780816f0634036409d83aa0272059c07d09a62972036ca8300da002a056cc6d04463c72052c23d01d902862d48518801b00342fa409d801a0e4204cc2e905de24e2049c4790aba04dc3158ab70ac219dc11c821e80cf08ec033408f867e002a046c08d03ea07cc506408d916a07e4469407186a20e6c03840879522029450a407f8b4a06a409a85bf073215ec2f683690dd500ee0058239101100a6037807f148600a46638a9f0aaa0c1413f8cd10472021c54c4029953200a413d89e9047200ea045c063011301bc5218a990cd6002a043c129124204b41708298810b156c2ae8944808b018c54c894f010a069c4f480bd008a2a7a042c94f1392012c534809f124101fe037898880e316e42f582cd047e0c42037c07100fe20140378a01015e22e451d8085012626ca042c96b00e62402037c07f12d616bc0138a1f0ab618b4370862b0c0e01bc51d4083825a18d2040c2e905de24ca03fc4b30f1901c603e833714f1018e5508a45066e2a6a02bc55d03f2354201dc03b14d1014e2dc80518b7e002a024cca706d202b2022c1bb0015010e472800b0cd6230a01ecab7047200ee2ad827e8057019411c830100e900161468004804702cc1b6400d804600f4006803b0e5e00ac096878e805700f40438085037e195433b8023001a00ac3bf80850112157417482a880770034011878f00761ea4015877f010a012a01dc03b007a008c015800d010e02143f68043037e04a40de81ef06a612dc0b2819303321ff42718c8317c63bbc5ec40438046003401d8353008605943fe4043804600342e7878f0cae008c015800d01761dfa006c03d005600343c281330cae1a94055400d807a021c042800d037a195c3528f1c801b003411d803d03f20c9a006c00d007a0b9c0428089054a19e432b8133064d00362d782eb010a0224006859900a100f63b080230eae00ac02987468057022c015803d0ec21d943a4875d0b5e132c70984870da21b5c73a869102de))) (q (q (ReplayFast.packedGroup 5 0x174455182cf15f61c0c73c802b000900b655182c513ea001449485d515f61c0c73c885b150900ae16f8c5c802b24a45388043133204b400a8953013e0094013c04b139d00961628999034e009a00ac043133204b400a8025066627d2012c2c5004900564cc89cf0606010c09682c506b6005413c89f4805327d44a980bd1331009e31a89f4804b18d44cc402386fe0e141a289ce803b300c5424019830a165a006c41f0001001e1d48251016d0016045800d0032001400389d511fa00445054019801a001c00c88f112ba25f4008808a8033001c006801911f6022c48982ef01d1006604581f90032156c4f1815b060a0e0c302823914f2202453340198b5e173c024400d864e001400382f3141a24642ea85af0112018c0bb805114c5001e006801d0046001c54683270032306c11c8809151d00660028a0d0cfa1a7c77d806f0595001e04585cf0032008c0028025004e013450789331422001440486f50a1608e450580071836284c33d8e15190d009e18185af0b6a173c00281f9070a2f7c61a80570226315402980f10152181409586a10d461a7426a82390d12385410b8bf90ace16142c1809d01c2097c07b8095004e0adc15c828705f9009e4a58809129900962ec800512c607246bb4023803a003400789c6803b00344e4801d000a006450a8989152207e405580ad0d3e253c33e802b15310076002811d0032003454f89c9142a2a442aa81f9028e022a00cc921000a23f400688f911e2246400c80230b9e048c00e823911d6019448d402380c6246c0fd891c8033001447e82ef11f2247c549891d05da018a006c00d0031007647885af000a23f448d809312150066490800f1235003600c8063000a0c340128027001a2854499801d06fe008c5098075141d008e2d780050aaa158c11985b3141500760028033141d00360068a8d00320094006894910860c3454780a50045003601385af0032009403185cf000a0c340fc801d005201d4016837f07120e1c1bb8375033609cc019884b153e15542b1806900f600bc04387150b2a1404281812f02560bc42ee800c80670c341ba828906ee2f8c21685bd044a0d1c17d880906da1bd40928194805b07e42e783b907b61a742aa8e1514f500a60fc85cf00520eec34f80850c5900a60028080803b252c00e85af152e01a401e401d885a0c34002834504160a341cf83a1181a123c00e803306762a52013c019004a0c34496802700ea261a013c00512c60c9c0fc801900c6173c08585550ac60cbc193800509c6260c566821115d1009603180251312003c4c34025800a173c2d78025142a015c54840258aba16bc316869f000a) (ReplayFast.packedGroup 4 0x7402c83210292031c065801b03210076004800d0022034424b801900060af415c819104ce3c541ae801b82aa1dc403c80f28033003c00440118012000c1ab882d00110036004849900060034098801104ce007c05182b88023002419b847c801b00242e68499001a109c000400d80120c843238019066e01aa005c00900060084000807907da1264027805b00aa0ae415b82d118be0d74204800c8013002c0088008802f01b426c824e802b00c41898229044e3012009c2bf027608743e081d900350046335800080132a8c542800913ea004c5588011125100260048017031500260098ab1002e254c00a8a17005600fc4e785cf0012266200bc02b13322bec5428015142e00fc4e78303000a0a340098ab10b662a8c00b85610a9e10a40c384ff02e5005e243815908ea1c540cd86cf067a077200ac9990766005c162801500262ac40128023000a16bc00e402580262a140028aaf0b5e0ab42438e1f14e1005600983b3156227d414d8a85055a16cc33f871d02ee24a2009ca71154611e4162801305a62bec542817d0009004e0168013155e00bc0144013805a005401780131252009c1cd8541069e00941e5809102fe1f4a013ca71005a254c494809f004e2662017c02d12a626640d38a71139e012c04f8928805b00b413d802b955e)) (q (ReplayFast.packedGroup 2 0x16c42d18003000e003c17c84e30026057c121800b0132005c6ae400b80da0be426c8d5d15a2162416340078012002c00680030022034400c800701f6006a003c00900062b141238e5101ea089c00a85b90b76138c00e82b51e2a0d740aa8fb3000d007602c8f570642095a00dc009001a125c00880d10032) (ReplayFast.packedGroup 0 0x1001212cc00485cd000a1e342e385bd0b76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23770 : (runProg 6 (evenMask 217) (s23770,get4 s23770 0) p23770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h52 h56 h64 h84 h90 h106 h107 h110 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u56 (R u52 (R u20 Z2673 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2679 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2684 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2685 20) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u106 Z2380 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2386 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2391 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2393 106) 110) 126)
  have good : Claims4 f s23770 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4480 u36 36) u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z780,(R (R Z5590 u36 36) u109 109),Z780,Z780⟩,⟨Z1797,Z7017,Z1797,Z1797⟩,⟨Z3326,Z7824,Z3326,Z3326⟩⟩,⟨⟨(R Z192 u84 84),(R Z4706 u51 51),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1046,(R (R (R Z5800 u60 60) u107 107) u112 112),Z1046,Z1046⟩,⟨(R (R Z2081 u112 112) u120 120),Z7190,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3568⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4994 u36 36) u78 78) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,Z6732,Z1235,Z1235⟩,⟨(R u57 Z2524 57),(R Z7356 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3868⟩,⟨⟨Z583,(R (R Z5386 u90 90) u107 107),Z583,Z583⟩,⟨Z1554,(R Z6845 u28 28),Z1554,Z1554⟩,⟨Z2877,(R Z7593 u28 28),Z2877,Z2877⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4547 u60 60) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z827 1),(R (R (R Z5656 u36 36) u102 102) u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1867 u116 116),Z7050,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3384⟩,⟨⟨Z268,(R Z4795 u90 90),Z268,Z268⟩,⟨Z1086,(R (R Z5837 u60 60) u109 109),Z1086,Z1086⟩,⟨Z2198,Z7221,Z2198,Z2198⟩,Z3616⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5034 u60 60) u78 78) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1353,Z6755,Z1353,Z1353⟩,⟨Z2651,Z7408,Z2651,Z2651⟩,(R Z3966 u60 60)⟩,⟨⟨Z609,(R (R Z5413 u60 60) u90 90),Z609,Z609⟩,⟨Z1591,Z6882,Z1591,Z1591⟩,⟨(R u121 Z2955 121),(R Z7649 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4306 u60 60) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4623 u109 109) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5683 u36 36) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1945 u46 46),Z7079,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3430⟩,⟨⟨(R u7 Z317 7),(R Z4845 u36 36),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),Z6149,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2318 u46 46),Z7259,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3675⟩,⟨⟨Z503,(R (R Z5253 u36 36) u51 51),Z503,Z503⟩,⟨Z1387,Z6787,Z1387,Z1387⟩,⟨Z2740,Z7489,Z2740,Z2740⟩,(R Z4042 u60 60)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5460 u102 102),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1640,Z6900,Z1640,Z1640⟩,⟨(R u121 Z3057 121),Z7720,(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4356⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4666 u60 60) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 (R u20 Z974 20) 52),(R (R (R Z5723 u60 60) u102 102) u107 107),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R u71 Z2012 71),Z7152,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3472⟩,⟨⟨Z334,(R Z4888 u112 112),Z334,Z334⟩,⟨(R u71 Z1174 71),Z6661,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2427,(R Z7297 u28 28),Z2427,Z2427⟩,Z3759⟩,⟨⟨Z553,(R (R Z5340 u36 36) u90 90),Z553,Z553⟩,⟨Z1447,Z6814,Z1447,Z1447⟩,⟨Z2825,(R Z7525 u28 28),Z2825,Z2825⟩,(R (R Z4091 u78 78) u109 109)⟩,⟨⟨(R u71 Z742 71),(R (R Z5530 u36 36) u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z6936 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z3234 u64 64),(R Z7760 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4427 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4490 u36 36) u50 50),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z801,(R (R Z5602 u50 50) u102 102),Z801,Z801⟩,⟨(R Z1817 u107 107),Z7028,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3341,Z7839,Z3341,Z3341⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4716 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,(R (R (R Z5809 u51 51) u60 60) u107 107),Z1054,Z1054⟩,⟨(R u57 Z2097 57),Z7196,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3575⟩,⟨⟨(R u71 Z369 71),(R (R Z5001 u36 36) u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1253 57),Z6737,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2541 121),Z7377,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3876⟩,⟨⟨Z589,(R (R (R Z5395 u60 60) u90 90) u109 109),Z589,Z589⟩,⟨Z1563,Z6853,Z1563,Z1563⟩,⟨(R u56 (R u52 Z2885 52) 56),Z7602,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩,(R Z4236 u51 51)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4592 u107 107) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5661 u36 36) u60 60) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z7062,Z1871,Z1871⟩,Z3390⟩,⟨⟨(R Z294 u78 78),(R Z4808 u51 51),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1100 u30 30),(R (R Z5846 u51 51) u112 112),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2214,(R Z7238 u28 28),Z2214,Z2214⟩,Z3620⟩,⟨⟨Z440,(R (R (R Z5045 u50 50) u60 60) u78 78),Z440,Z440⟩,⟨(R Z1364 u28 28),Z6761,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2657,Z7417,Z2657,Z2657⟩,(R Z3988 u90 90)⟩,⟨⟨Z625,(R Z5431 u36 36),Z625,Z625⟩,⟨Z1601,Z6887,Z1601,Z1601⟩,⟨(R u121 Z2962 121),Z7673,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4319⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4635 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5688 u36 36) u51 51) u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z7095,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3445⟩,⟨⟨(R u71 Z321 71),(R (R Z4857 u60 60) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),Z6273,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2401,Z7273,Z2401,Z2401⟩,Z3719⟩,⟨⟨Z518,(R (R Z5285 u109 109) u112 112),Z518,Z518⟩,⟨Z1391,Z6794,Z1391,Z1391⟩,⟨Z2764,Z7495,Z2764,Z2764⟩,(R (R Z4059 u78 78) u90 90)⟩,⟨⟨(R u7 Z713 7),(R (R Z5486 u60 60) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6912,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7735 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,Z4372⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4671 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z982 20),(R (R (R Z5730 u60 60) u102 102) u109 109),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2019 71),Z7160,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3512⟩,⟨⟨(R u7 Z338 7),(R (R Z4896 u51 51) u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z6705,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R Z2451 u109 109) u112 112),Z7307,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3803⟩,⟨⟨Z561,(R (R (R Z5354 u36 36) u90 90) u107 107),Z561,Z561⟩,⟨(R Z1469 u30 30),Z6822,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2851 u51 51),Z7558,(R Z2851 u51 51),(R Z2851 u51 51)⟩,(R (R Z4103 u51 51) u78 78)⟩,⟨⟨(R u71 Z749 71),(R (R Z5564 u60 60) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u106 Z1746 106),Z6953,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7776,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R Z4439 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4508 u36 36) u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z808 u78 78) u112 112),(R (R Z5627 u51 51) u109 109),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1849,Z7040,Z1849,Z1849⟩,Z3355⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4737 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R (R (R Z5821 u60 60) u109 109) u112 112),Z1070,Z1070⟩,⟨(R u106 Z2164 106),Z7204,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3596⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5010 u60 60) u78 78) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z6745,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2548 121),Z7384,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3880⟩,⟨⟨Z594,(R (R Z5399 u90 90) u112 112),Z594,Z594⟩,⟨Z1577,Z6866,Z1577,Z1577⟩,⟨(R u57 Z2936 57),Z7619,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4267 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4602 u51 51) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5674 u36 36) u50 50) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z7070,Z1897,Z1897⟩,Z3413⟩,⟨⟨(R u7 Z302 7),(R Z4824 u60 60),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5862 u50 50) u60 60),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z7248 u28 28),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3645⟩,⟨⟨Z461,(R Z5216 u50 50),Z461,Z461⟩,⟨Z1372,(R Z6769 u28 28),Z1372,Z1372⟩,⟨(R Z2661 u116 116),(R Z7447 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4004 u36 36)⟩,⟨⟨(R Z651 u109 109),(R (R Z5445 u36 36) u107 107),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1605,(R Z6891 u28 28),Z1605,Z1605⟩,⟨Z3018,(R Z7691 u28 28),Z3018,Z3018⟩,(R Z4337 u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4644 u60 60) u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,(R (R (R Z5696 u36 36) u50 50) u60 60),Z958,Z958⟩,⟨(R u7 Z1990 7),Z7103,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3451⟩,⟨⟨(R u71 Z326 71),(R Z4875 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),Z6389,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2406,Z7280,Z2406,Z2406⟩,Z3737⟩,⟨⟨(R Z543 u107 107),(R (R Z5292 u50 50) u112 112),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1427,Z6800,Z1427,Z1427⟩,⟨(R (R Z2770 u118 118) u125 125),Z7506,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4067 u78 78)⟩,⟨⟨(R u7 Z720 7),(R (R Z5501 u51 51) u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R Z6922 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7745 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4400 u50 50)⟩⟩,⟨⟨⟨Z141,(R Z4680 u50 50),Z141,Z141⟩,⟨(R (R u20 Z991 20) u28 28),(R (R (R Z5741 u50 50) u60 60) u102 102),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z2030,Z7174,Z2030,Z2030⟩,Z3522⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4944 u78 78) u90 90) u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1202 56),Z6716,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2461,(R Z7322 u28 28),Z2461,Z2461⟩,Z3824⟩,⟨⟨Z574,(R (R (R Z5358 u36 36) u51 51) u90 90),Z574,Z574⟩,⟨Z1487,Z6830,Z1487,Z1487⟩,⟨Z2866,Z7572,Z2866,Z2866⟩,(R (R Z4114 u60 60) u78 78)⟩,⟨⟨Z762,(R (R Z5570 u60 60) u112 112),Z762,Z762⟩,⟨(R Z1761 u102 102),Z6965,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z3317,Z7783,Z3317,Z3317⟩,(R Z4451 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4535 u51 51) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R Z5645 u51 51) u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1859,Z7044,Z1859,Z1859⟩,Z3375⟩,⟨⟨Z262,(R Z4772 u36 36),Z262,Z262⟩,⟨Z1077,(R (R (R Z5826 u50 50) u60 60) u109 109),Z1077,Z1077⟩,⟨(R (R u106 Z2186 106) u122 122),Z7212,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3611⟩,⟨⟨Z410,(R (R (R Z5029 u78 78) u109 109) u112 112),Z410,Z410⟩,⟨(R (R Z1310 u28 28) u30 30),Z6751,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7398,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3884⟩,⟨⟨Z598,(R (R (R Z5406 u50 50) u60 60) u90 90),Z598,Z598⟩,⟨Z1583,Z6871,Z1583,Z1583⟩,⟨(R u57 Z2944 57),Z7635,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4282 u90 90) u109 109)⟩⟩,⟨⟨⟨Z35,(R (R Z4616 u60 60) u107 107),Z35,Z35⟩,⟨Z864,(R (R Z5679 u36 36) u107 107),Z864,Z864⟩,⟨Z1925,Z7075,Z1925,Z1925⟩,Z3424⟩,⟨⟨(R u7 Z309 7),(R (R Z4841 u36 36) u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6007,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2288,(R Z7253 u28 28),Z2288,Z2288⟩,Z3663⟩,⟨⟨Z494,Z5246,Z494,Z494⟩,⟨Z1377,Z6776,Z1377,Z1377⟩,⟨Z2665,Z7474,Z2665,Z2665⟩,(R Z4019 u109 109)⟩,⟨⟨Z663,(R (R Z5449 u36 36) u51 51),Z663,Z663⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6895,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z3045 121),Z7706,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4343 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4650 u50 50) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z968 u84 84),(R (R Z5701 u36 36) u51 51),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),Z7127,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3458⟩,⟨⟨(R u71 Z330 71),(R Z4882 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),Z6531,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2413,Z7291,Z2413,Z2413⟩,Z3754⟩,⟨⟨Z547,(R (R Z5321 u50 50) u90 90),Z547,Z547⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6808 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2781 62),Z7516,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4076 u36 36) u78 78)⟩,⟨⟨(R u71 Z733 71),(R (R Z5523 u36 36) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z6929,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z3211,(R Z7754 u28 28),Z3211,Z3211⟩,(R Z4416 u60 60)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4696 u51 51),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1032,(R (R (R Z5790 u50 50) u107 107) u109 109),Z1032,Z1032⟩,⟨(R u56 Z2044 56),Z7182,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3533⟩,⟨⟨(R u71 Z361 71),(R (R Z4958 u78 78) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6722,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7329,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3837⟩,⟨⟨Z579,(R (R Z5369 u90 90) u102 102),Z579,Z579⟩,⟨(R (R Z1497 u94 94) u125 125),Z6835,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2873 u120 120),Z7582,(R Z2873 u120 120),(R Z2873 u120 120)⟩,(R Z4119 u78 78)⟩,⟨⟨Z774,(R (R Z5579 u51 51) u60 60),Z774,Z774⟩,⟨(R (R Z1788 u36 36) u51 51),(R Z6995 u28 28),(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,⟨Z3321,Z7798,Z3321,Z3321⟩,(R Z4464 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4482 u36 36) u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z781,(R (R Z5592 u36 36) u50 50),Z781,Z781⟩,⟨(R Z1813 u107 107),Z7022,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z3328,Z7827,Z3328,Z3328⟩⟩,⟨⟨Z194,(R Z4707 u51 51),Z194,Z194⟩,⟨Z1047,(R (R (R Z5802 u50 50) u51 51) u107 107),Z1047,Z1047⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R Z7192 u28 28),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,Z3569⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4996 u36 36) u50 50) u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),Z6733,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2525 57),(R Z7359 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3873⟩,⟨⟨Z584,(R (R Z5389 u90 90) u107 107),Z584,Z584⟩,⟨Z1557,(R Z6847 u28 28),Z1557,Z1557⟩,⟨(R u56 Z2881 56),(R Z7594 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4548 u60 60) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z830 1),(R (R (R Z5657 u36 36) u50 50) u102 102),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1868 u116 116),Z7054,(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3385⟩,⟨⟨Z269,(R (R Z4797 u60 60) u90 90),Z269,Z269⟩,⟨Z1088,(R (R (R Z5841 u50 50) u60 60) u112 112),Z1088,Z1088⟩,⟨Z2204,Z7223,Z2204,Z2204⟩,Z3617⟩,⟨⟨(R u65 Z430 65),(R (R Z5035 u78 78) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z6758,Z1358,Z1358⟩,⟨Z2652,Z7411,Z2652,Z2652⟩,(R Z3967 u60 60)⟩,⟨⟨Z620,(R Z5414 u90 90),Z620,Z620⟩,⟨Z1592,Z6884,Z1592,Z1592⟩,⟨(R u121 Z2956 121),Z7654,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4308 u60 60) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4624 u109 109) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5685 u36 36) u60 60) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1948 u46 46),Z7082,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3433⟩,⟨⟨(R u71 Z318 71),(R (R Z4847 u36 36) u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),Z6209,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2319 u46 46),Z7261,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3677⟩,⟨⟨Z512,(R (R Z5256 u36 36) u60 60),Z512,Z512⟩,⟨Z1388,Z6789,Z1388,Z1388⟩,⟨Z2741,Z7490,Z2741,Z2741⟩,Z4046⟩,⟨⟨Z705,(R (R Z5462 u60 60) u102 102),Z705,Z705⟩,⟨Z1649,Z6901,Z1649,Z1649⟩,⟨(R u121 Z3059 121),Z7722,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4362 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4667 u60 60) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z976 20),(R (R (R Z5725 u102 102) u109 109) u112 112),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2013 71),Z7155,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3501⟩,⟨⟨(R u7 Z335 7),(R Z4890 u50 50),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),Z6677,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),Z7298,(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,Z3760⟩,⟨⟨Z555,(R (R Z5344 u90 90) u109 109),Z555,Z555⟩,⟨Z1459,Z6818,Z1459,Z1459⟩,⟨(R u56 Z2827 56),Z7533,(R u56 Z2827 56),(R u56 Z2827 56)⟩,(R (R Z4092 u78 78) u109 109)⟩,⟨⟨(R u71 Z745 71),(R (R Z5534 u102 102) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z6940,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z3255,(R Z7763 u28 28),Z3255,Z3255⟩,(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4494 u36 36) u51 51),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z805 u78 78),(R (R Z5617 u107 107) u109 109),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1845,Z7031,Z1845,Z1845⟩,⟨Z3351,Z7843,Z3351,Z3351⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4730 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,(R (R Z5816 u60 60) u107 107),Z1056,Z1056⟩,⟨(R u57 Z2099 57),Z7198,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3589⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5004 u78 78) u102 102) u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1254 57),(R Z6738 u28 28),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2542 121),Z7378,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3877⟩,⟨⟨Z591,(R (R Z5396 u90 90) u109 109),Z591,Z591⟩,⟨Z1566,Z6855,Z1566,Z1566⟩,⟨(R u56 Z2888 56),Z7606,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4248 u60 60)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4595 u107 107) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R (R Z5662 u36 36) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,Z7063,Z1879,Z1879⟩,Z3395⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4814 u36 36),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1102 u30 30),(R (R Z5852 u60 60) u112 112),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2215,Z7242,Z2215,Z2215⟩,Z3633⟩,⟨⟨Z446,(R (R (R Z5049 u51 51) u60 60) u78 78),Z446,Z446⟩,⟨Z1368,Z6764,Z1368,Z1368⟩,⟨Z2658,Z7420,Z2658,Z2658⟩,Z3992⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5435 u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1602,Z6888,Z1602,Z1602⟩,⟨(R u121 Z2963 121),Z7674,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4641 u60 60) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R (R (R Z5691 u36 36) u60 60) u112 112),Z917,Z917⟩,⟨(R u7 Z1984 7),Z7096,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3446⟩,⟨⟨(R u71 Z322 71),(R (R Z4868 u107 107) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),Z6281,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2402,Z7275,Z2402,Z2402⟩,Z3732⟩,⟨⟨Z519,(R (R Z5286 u50 50) u109 109),Z519,Z519⟩,⟨Z1392,Z6795,Z1392,Z1392⟩,⟨(R (R Z2766 u118 118) u125 125),Z7496,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R Z4060 u78 78) u90 90)⟩,⟨⟨(R u7 Z714 7),(R (R Z5488 u50 50) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1657 u128 128),Z6918,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7737 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4672 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u52 (R u20 Z983 20) 52),(R (R (R Z5732 u50 50) u102 102) u112 112),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u71 Z2021 71),Z7162,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3517⟩,⟨⟨(R u7 Z339 7),(R (R Z4929 u78 78) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 Z1197 56),Z6713,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2452 u107 107) u112 112),Z7309,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3806⟩,⟨⟨Z564,(R (R (R Z5355 u36 36) u90 90) u109 109),Z564,Z564⟩,⟨(R Z1470 u30 30),Z6823,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2862,Z7561,Z2862,Z2862⟩,(R (R Z4104 u51 51) u78 78)⟩,⟨⟨(R u71 Z751 71),(R Z5565 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 Z1752 106),Z6959,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7778,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R Z4440 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4510 u36 36),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z809 u112 112),(R Z5628 u109 109),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1851,Z7041,Z1851,Z1851⟩,Z3359⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4739 u36 36) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,(R (R Z5822 u109 109) u112 112),Z1072,Z1072⟩,⟨(R u110 (R u106 Z2173 106) 110),Z7208,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,Z3608⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5021 u78 78) u107 107) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z6748,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2551 121),Z7385,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3881⟩,⟨⟨Z595,(R (R (R Z5401 u60 60) u90 90) u112 112),Z595,Z595⟩,⟨Z1579,Z6868,Z1579,Z1579⟩,⟨(R u57 Z2937 57),Z7620,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R Z4268 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4604 u51 51) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5675 u36 36) u51 51) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1919 u102 102) u109 109),Z7071,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,Z3415⟩,⟨⟨(R u7 Z304 7),(R Z4826 u36 36),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1125 u118 118),(R (R Z5864 u51 51) u60 60),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u106 Z2282 106),(R Z7250 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3647⟩,⟨⟨(R Z462 u42 42),(R Z5239 u109 109),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1373,Z6770,Z1373,Z1373⟩,⟨(R Z2662 u116 116),(R Z7450 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4014 u107 107)⟩,⟨⟨Z653,(R (R Z5446 u36 36) u109 109),Z653,Z653⟩,⟨Z1606,Z6892,Z1606,Z1606⟩,⟨(R u57 Z3030 57),(R Z7693 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4338 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4646 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z964 u84 84),(R (R Z5697 u36 36) u50 50),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),Z7112,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3454⟩,⟨⟨(R u71 Z327 71),(R (R Z4876 u109 109) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),Z6425,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2407,Z7282,Z2407,Z2407⟩,Z3738⟩,⟨⟨(R Z544 u107 107),(R (R Z5301 u50 50) u60 60),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1430,Z6801,Z1430,Z1430⟩,⟨(R Z2771 u125 125),(R Z7512 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4068 u78 78)⟩,⟨⟨(R u7 Z722 7),(R Z5502 u51 51),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),Z6923,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7748 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4403 u51 51)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4686 u50 50) u60 60),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1023,(R (R Z5742 u50 50) u102 102),Z1023,Z1023⟩,⟨Z2032,Z7175,Z2032,Z2032⟩,Z3524⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4946 u50 50) u78 78) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,Z6717,Z1210,Z1210⟩,⟨Z2463,Z7323,Z2463,Z2463⟩,Z3829⟩,⟨⟨Z575,(R (R Z5359 u36 36) u90 90),Z575,Z575⟩,⟨Z1490,Z6832,Z1490,Z1490⟩,⟨Z2868,Z7575,Z2868,Z2868⟩,(R (R Z4115 u60 60) u78 78)⟩,⟨⟨Z770,(R Z5573 u50 50),Z770,Z770⟩,⟨Z1765,Z6971,Z1765,Z1765⟩,⟨Z3318,Z7784,Z3318,Z3318⟩,(R Z4452 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4536 u51 51) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z5646 u51 51),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1862,Z7047,Z1862,Z1862⟩,Z3376⟩,⟨⟨Z264,(R Z4778 u50 50),Z264,Z264⟩,⟨Z1079,(R (R Z5827 u50 50) u109 109),Z1079,Z1079⟩,⟨Z2191,Z7216,Z2191,Z2191⟩,Z3613⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5030 u50 50) u78 78) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6752,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7400,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3885⟩,⟨⟨Z599,(R (R Z5407 u50 50) u90 90),Z599,Z599⟩,⟨Z1586,Z6873,Z1586,Z1586⟩,⟨(R u57 Z2945 57),Z7637,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4283 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4618 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z875 20),(R (R (R Z5680 u36 36) u109 109) u112 112),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1928,Z7076,Z1928,Z1928⟩,Z3425⟩,⟨⟨(R u7 Z312 7),(R (R Z4842 u36 36) u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1129,Z6017,Z1129,Z1129⟩,⟨Z2308,(R Z7254 u28 28),Z2308,Z2308⟩,Z3665⟩,⟨⟨Z496,(R (R Z5247 u36 36) u102 102),Z496,Z496⟩,⟨Z1381,Z6778,Z1381,Z1381⟩,⟨Z2719,Z7476,Z2719,Z2719⟩,(R Z4020 u109 109)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5452 u36 36) u60 60),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6896,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z3046 121),Z7712,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4344 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4654 u51 51) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,(R (R Z5703 u36 36) u60 60),Z969,Z969⟩,⟨(R u7 Z1997 7),(R Z7131 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3469⟩,⟨⟨(R u71 Z331 71),(R (R Z4883 u50 50) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R Z6549 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2415,Z7293,Z2415,Z2415⟩,Z3756⟩,⟨⟨Z548,(R Z5323 u90 90),Z548,Z548⟩,⟨(R (R Z1444 u84 84) u90 90),Z6811,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7518,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R (R Z4079 u78 78) u102 102)⟩,⟨⟨(R u71 Z736 71),(R (R Z5524 u36 36) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),Z6932,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z3231,(R Z7755 u28 28),Z3231,Z3231⟩,Z4419⟩⟩,⟨⟨⟨Z189,(R (R Z4702 u51 51) u60 60),Z189,Z189⟩,⟨Z1038,(R (R Z5792 u107 107) u109 109),Z1038,Z1038⟩,⟨(R Z2052 u36 36),Z7183,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3563⟩,⟨⟨(R u71 Z362 71),(R (R Z4971 u78 78) u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6725,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7333 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3854⟩,⟨⟨Z580,(R (R (R Z5371 u60 60) u90 90) u102 102),Z580,Z580⟩,⟨(R (R Z1498 u94 94) u125 125),Z6838,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2874 u120 120),Z7584,(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R Z4120 u78 78)⟩,⟨⟨Z775,(R Z5580 u51 51),Z775,Z775⟩,⟨(R (R Z1789 u36 36) u51 51),(R Z6998 u28 28),(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,⟨Z3322,Z7818,Z3322,Z3322⟩,Z4466⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4484 u36 36) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z783,(R (R Z5593 u36 36) u51 51),Z783,Z783⟩,⟨(R Z1815 u107 107),Z7024,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z3333,Z7834,Z3333,Z3333⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4708 u51 51),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R (R (R Z5805 u50 50) u60 60) u107 107),Z1049,Z1049⟩,⟨Z2083,Z7193,Z2083,Z2083⟩,Z3570⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4997 u36 36) u51 51) u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),Z6734,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2535 121),Z7364,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3874⟩,⟨⟨Z586,(R (R (R Z5390 u90 90) u109 109) u112 112),Z586,Z586⟩,⟨Z1560,Z6849,Z1560,Z1560⟩,⟨(R u56 Z2882 56),Z7598,(R u56 Z2882 56),(R u56 Z2882 56)⟩,(R Z4227 u112 112)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4590 u107 107) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5658 u36 36) u51 51) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1869 u116 116),Z7055,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3386⟩,⟨⟨Z270,(R Z4801 u36 36),Z270,Z270⟩,⟨(R Z1097 u30 30),(R (R Z5842 u50 50) u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2207,Z7232,Z2207,Z2207⟩,Z3618⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5037 u51 51) u78 78) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1360,Z6759,Z1360,Z1360⟩,⟨Z2655,Z7412,Z2655,Z2655⟩,(R Z3975 u78 78)⟩,⟨⟨Z621,(R Z5426 u51 51),Z621,Z621⟩,⟨Z1594,Z6885,Z1594,Z1594⟩,⟨(R u121 Z2957 121),Z7661,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4310 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4627 u50 50) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R (R Z5686 u36 36) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1950 u46 46),Z7084,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3441⟩,⟨⟨(R u71 Z319 71),(R Z4848 u36 36),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),Z6211,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2320 u46 46),Z7262,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3691⟩,⟨⟨Z514,(R (R Z5260 u102 102) u109 109),Z514,Z514⟩,⟨Z1389,Z6790,Z1389,Z1389⟩,⟨Z2758,(R Z7491 u28 28),Z2758,Z2758⟩,Z4048⟩,⟨⟨(R u7 Z707 7),(R (R Z5481 u109 109) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6902,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z3107,Z7727,Z3107,Z3107⟩,(R Z4364 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4668 u60 60) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 (R u20 Z977 20) 52),(R (R (R Z5726 u50 50) u102 102) u109 109),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u71 Z2016 71),Z7158,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3503⟩,⟨⟨(R u7 Z336 7),(R (R Z4892 u50 50) u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,Z6685,Z1182,Z1182⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),Z7301,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,Z3762⟩,⟨⟨Z557,(R (R Z5346 u50 50) u90 90),Z557,Z557⟩,⟨Z1461,(R Z6819 u28 28),Z1461,Z1461⟩,⟨(R u56 Z2833 56),Z7536,(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R (R Z4095 u78 78) u112 112)⟩,⟨⟨(R u71 Z746 71),(R (R Z5536 u50 50) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,Z6941,Z1712,Z1712⟩,⟨Z3257,(R Z7767 u28 28),Z3257,Z3257⟩,(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4496 u36 36) u51 51),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z806 u78 78) u112 112),(R (R Z5625 u109 109) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1846,Z7037,Z1846,Z1846⟩,⟨Z3352,Z7850,Z3352,Z3352⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4732 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1058,(R (R (R Z5817 u50 50) u109 109) u112 112),Z1058,Z1058⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7199,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3591⟩,⟨⟨Z387,(R (R (R Z5006 u50 50) u78 78) u102 102),Z387,Z387⟩,⟨(R u121 Z1274 121),Z6742,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2544 121),Z7380,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3878⟩,⟨⟨Z592,(R (R (R Z5397 u50 50) u90 90) u112 112),Z592,Z592⟩,⟨Z1569,Z6863,Z1569,Z1569⟩,⟨(R u56 (R u52 Z2897 52) 56),Z7612,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩,(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4596 u107 107) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5672 u36 36) u107 107) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,Z7068,Z1893,Z1893⟩,Z3405⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4820 u50 50),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1103,(R (R (R Z5855 u50 50) u51 51) u60 60),Z1103,Z1103⟩,⟨Z2242,Z7244,Z2242,Z2242⟩,Z3642⟩,⟨⟨Z452,(R (R Z5200 u90 90) u109 109),Z452,Z452⟩,⟨Z1369,Z6766,Z1369,Z1369⟩,⟨Z2659,Z7428,Z2659,Z2659⟩,Z3996⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5438 u51 51),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1603,Z6889,Z1603,Z1603⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7675,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4335 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4642 u60 60) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z919 20),(R (R Z5692 u36 36) u112 112),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1986 7),Z7100,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3447⟩,⟨⟨(R u71 Z324 71),(R (R Z4869 u107 107) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),Z6337,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2403,Z7278,Z2403,Z2403⟩,Z3733⟩,⟨⟨Z540,(R (R Z5287 u51 51) u109 109),Z540,Z540⟩,⟨Z1393,Z6797,Z1393,Z1393⟩,⟨(R (R Z2767 u118 118) u125 125),Z7497,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4063 u78 78)⟩,⟨⟨(R u7 Z716 7),(R (R Z5492 u60 60) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z6919,Z1659,Z1659⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7738 u28 28),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,(R Z4391 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4674 u50 50) u51 51),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 (R u20 Z986 20) 52),(R (R (R Z5736 u60 60) u102 102) u112 112),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u71 Z2022 71),Z7167,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3519⟩,⟨⟨(R u7 Z340 7),(R (R Z4931 u50 50) u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u20 Z1199 20),Z6714,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R Z2453 u107 107) u109 109),Z7314,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,Z3822⟩,⟨⟨(R Z569 u28 28),(R (R (R Z5356 u36 36) u90 90) u112 112),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1471 u30 30),Z6826,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2863,(R Z7568 u28 28),Z2863,Z2863⟩,(R Z4107 u78 78)⟩,⟨⟨Z754,(R (R Z5566 u50 50) u112 112),Z754,Z754⟩,⟨(R u106 Z1753 106),(R Z6961 u28 28),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7779,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,(R Z4443 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4527 u102 102) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z810 u78 78) u112 112),(R (R Z5630 u60 60) u109 109),(R (R Z810 u78 78) u112 112),(R (R Z810 u78 78) u112 112)⟩,⟨Z1853,Z7042,Z1853,Z1853⟩,Z3372⟩,⟨⟨Z247,(R (R Z4745 u50 50) u78 78),Z247,Z247⟩,⟨Z1075,(R (R (R Z5823 u50 50) u51 51) u109 109),Z1075,Z1075⟩,⟨(R u110 (R u106 Z2175 106) 110),Z7209,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,Z3609⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5022 u78 78) u107 107) u112 112),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1280 121),Z6749,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2596,Z7387,Z2596,Z2596⟩,Z3882⟩,⟨⟨Z596,(R (R Z5402 u90 90) u112 112),Z596,Z596⟩,⟨Z1580,Z6869,Z1580,Z1580⟩,⟨(R u57 Z2939 57),Z7622,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4614 u60 60) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R (R Z5676 u36 36) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1922 u102 102) u109 109),(R Z7072 u28 28),(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,Z3417⟩,⟨⟨(R u7 Z305 7),(R Z4830 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5868 u51 51) u60 60),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u106 Z2283 106),(R Z7251 u28 28),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3649⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5241 u50 50),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1375,Z6772,Z1375,Z1375⟩,⟨(R Z2663 u116 116),Z7455,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4016 u107 107)⟩,⟨⟨Z654,(R (R Z5447 u36 36) u112 112),Z654,Z654⟩,⟨Z1614,Z6893,Z1614,Z1614⟩,⟨(R u57 Z3031 57),(R Z7696 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4339 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4647 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R (R Z5698 u36 36) u51 51),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),Z7122,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3455⟩,⟨⟨(R u71 Z328 71),(R (R Z4877 u50 50) u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),Z6427,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2409,Z7284,Z2409,Z2409⟩,Z3739⟩,⟨⟨(R Z545 u107 107),(R Z5302 u50 50),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1439,Z6802,Z1439,Z1439⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7513,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R Z4070 u78 78)⟩,⟨⟨(R u7 Z723 7),(R Z5513 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z6926,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7750 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4404 u51 51)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4688 u50 50) u60 60),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1025,(R (R (R Z5745 u51 51) u60 60) u102 102),Z1025,Z1025⟩,⟨(R u56 Z2033 56),(R Z7178 u28 28),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3527⟩,⟨⟨(R u7 Z344 7),(R (R Z4954 u36 36) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,Z6719,Z1222,Z1222⟩,⟨Z2472,Z7325,Z2472,Z2472⟩,Z3830⟩,⟨⟨Z577,(R (R (R Z5361 u36 36) u60 60) u90 90),Z577,Z577⟩,⟨(R (R Z1495 u94 94) u125 125),Z6833,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2869,(R Z7578 u28 28),Z2869,Z2869⟩,(R (R Z4116 u60 60) u78 78)⟩,⟨⟨Z771,(R (R Z5575 u50 50) u60 60),Z771,Z771⟩,⟨Z1776,Z6976,Z1776,Z1776⟩,⟨Z3319,Z7786,Z3319,Z3319⟩,(R Z4462 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4540 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5654 u36 36) u102 102) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1865 u116 116),Z7048,(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z3378⟩,⟨⟨Z265,(R (R Z4787 u36 36) u90 90),Z265,Z265⟩,⟨Z1080,(R (R (R Z5830 u51 51) u60 60) u109 109),Z1080,Z1080⟩,⟨Z2194,(R Z7217 u28 28),Z2194,Z2194⟩,Z3614⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5031 u51 51) u78 78) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6753,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7404,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3886⟩,⟨⟨Z602,(R (R Z5408 u51 51) u90 90),Z602,Z602⟩,⟨Z1588,Z6875,Z1588,Z1588⟩,⟨(R u57 Z2947 57),Z7638,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4295 u51 51) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4619 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R (R (R Z5681 u36 36) u50 50) u109 109),Z897,Z897⟩,⟨Z1931,Z7077,Z1931,Z1931⟩,Z3427⟩,⟨⟨(R u7 Z314 7),(R (R Z4843 u36 36) u50 50),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),Z6081,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2310,(R Z7256 u28 28),Z2310,Z2310⟩,Z3666⟩,⟨⟨Z499,(R (R Z5249 u36 36) u107 107),Z499,Z499⟩,⟨Z1384,(R Z6783 u28 28),Z1384,Z1384⟩,⟨Z2731,Z7478,Z2731,Z2731⟩,(R Z4023 u112 112)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5458 u50 50) u102 102),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1637,Z6897,Z1637,Z1637⟩,⟨(R u121 Z3048 121),Z7718,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4348 u50 50)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4655 u51 51) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z971 20),(R (R Z5707 u36 36) u60 60),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2007 71),Z7139,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3470⟩,⟨⟨(R u71 Z332 71),(R (R Z4884 u51 51) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),Z6589,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2425,Z7294,Z2425,Z2425⟩,Z3757⟩,⟨⟨Z550,(R (R Z5332 u90 90) u109 109),Z550,Z550⟩,⟨(R Z1445 u84 84),Z6812,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7519,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R (R Z4087 u78 78) u107 107)⟩,⟨⟨(R u71 Z739 71),(R (R Z5525 u36 36) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),Z6933,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z3232 u64 64),(R Z7756 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4420⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4703 u51 51) u60 60),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1041,(R (R (R Z5794 u60 60) u107 107) u109 109),Z1041,Z1041⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),Z7185,(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,Z3564⟩,⟨⟨(R u71 Z363 71),(R (R Z4983 u78 78) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6730,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7337,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3861⟩,⟨⟨Z581,(R (R (R Z5382 u90 90) u107 107) u109 109),Z581,Z581⟩,⟨(R Z1499 u125 125),(R Z6842 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2875 u120 120),(R Z7590 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩,Z4196⟩,⟨⟨Z777,(R (R Z5587 u36 36) u102 102),Z777,Z777⟩,⟨(R (R Z1790 u36 36) u51 51),Z7003,(R (R Z1790 u36 36) u51 51),(R (R Z1790 u36 36) u51 51)⟩,⟨Z3323,Z7819,Z3323,Z3323⟩,Z4467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4488 u36 36) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z790,(R (R Z5596 u36 36) u60 60),Z790,Z790⟩,⟨(R Z1816 u107 107),Z7026,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z3335,Z7837,Z3335,Z3335⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4714 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,(R (R Z5806 u50 50) u107 107),Z1051,Z1051⟩,⟨(R u57 Z2095 57),Z7195,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3572⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5000 u36 36) u60 60) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),Z6735,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2538 121),Z7367,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3875⟩,⟨⟨Z587,(R (R (R Z5391 u50 50) u90 90) u109 109),Z587,Z587⟩,⟨Z1562,Z6850,Z1562,Z1562⟩,⟨(R u56 (R u52 Z2884 52) 56),Z7599,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩,(R Z4232 u50 50)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4591 u107 107) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R (R Z5659 u36 36) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1870 u116 116),Z7056,(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z3388⟩,⟨⟨Z271,(R Z4807 u50 50),Z271,Z271⟩,⟨(R Z1098 u30 30),(R (R (R Z5845 u51 51) u60 60) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2212,Z7235,Z2212,Z2212⟩,Z3619⟩,⟨⟨Z436,(R (R Z5041 u78 78) u112 112),Z436,Z436⟩,⟨(R Z1363 u28 28),Z6760,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2656,Z7416,Z2656,Z2656⟩,(R Z3976 u78 78)⟩,⟨⟨Z623,(R Z5429 u60 60),Z623,Z623⟩,⟨Z1600,Z6886,Z1600,Z1600⟩,⟨(R u121 Z2961 121),Z7667,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4316⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4631 u51 51) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5687 u36 36) u50 50) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1977,Z7089,Z1977,Z1977⟩,Z3443⟩,⟨⟨(R u71 Z320 71),(R (R Z4853 u50 50) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),Z6215,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2321,Z7272,Z2321,Z2321⟩,Z3718⟩,⟨⟨Z515,(R (R Z5262 u50 50) u102 102),Z515,Z515⟩,⟨Z1390,Z6793,Z1390,Z1390⟩,⟨Z2761,Z7494,Z2761,Z2761⟩,(R Z4055 u78 78)⟩,⟨⟨(R u7 Z710 7),(R (R Z5482 u50 50) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6911,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7734 u28 28),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,Z4366⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4670 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u52 (R u20 Z980 20) 52),(R (R (R Z5727 u51 51) u102 102) u109 109),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u71 Z2018 71),Z7159,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3505⟩,⟨⟨(R u7 Z337 7),(R Z4893 u50 50),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u20 Z1193 20),Z6689,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),Z7302,(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,Z3763⟩,⟨⟨Z559,(R Z5348 u90 90),Z559,Z559⟩,⟨Z1464,Z6820,Z1464,Z1464⟩,⟨(R u56 Z2834 56),Z7548,(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R (R Z4096 u78 78) u112 112)⟩,⟨⟨(R u71 Z748 71),(R (R Z5557 u60 60) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1735 u36 36) u50 50),Z6948,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7770,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R Z4437 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4506 u36 36) u60 60),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z807 u78 78) u112 112),(R (R Z5626 u50 50) u109 109),(R (R Z807 u78 78) u112 112),(R (R Z807 u78 78) u112 112)⟩,⟨Z1848,Z7038,Z1848,Z1848⟩,Z3353⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4736 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1067,(R (R (R Z5818 u51 51) u109 109) u112 112),Z1067,Z1067⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7202,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3595⟩,⟨⟨(R u1 Z389 1),(R (R Z5008 u78 78) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z6744,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2547 121),Z7383,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3879⟩,⟨⟨Z593,(R (R (R Z5398 u51 51) u90 90) u112 112),Z593,Z593⟩,⟨Z1574,Z6864,Z1574,Z1574⟩,⟨(R (R u56 Z2902 56) u64 64),Z7618,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4600 u50 50) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5673 u36 36) u107 107) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,Z7069,Z1895,Z1895⟩,Z3412⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4822,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1114,(R (R Z5858 u50 50) u60 60),Z1114,Z1114⟩,⟨Z2249,Z7247,Z2249,Z2249⟩,Z3644⟩,⟨⟨Z457,(R Z5214 u109 109),Z457,Z457⟩,⟨Z1370,Z6767,Z1370,Z1370⟩,⟨(R Z2660 u116 116),Z7438,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3999⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5443 u36 36) u102 102),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1604,Z6890,Z1604,Z1604⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7677,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4643 u60 60) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z943 u51 51),(R (R (R Z5693 u36 36) u50 50) u51 51),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u7 Z1987 7),Z7101,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3449⟩,⟨⟨(R u71 Z325 71),(R (R Z4874 u60 60) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),Z6359,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2404,Z7279,Z2404,Z2404⟩,Z3735⟩,⟨⟨(R Z541 u107 107),(R (R Z5290 u60 60) u109 109),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1426,Z6799,Z1426,Z1426⟩,⟨(R (R Z2769 u118 118) u125 125),Z7501,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4064 u78 78)⟩,⟨⟨(R u7 Z719 7),(R (R Z5497 u50 50) u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),Z6920,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7740 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4676 u50 50) u51 51),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u52 (R u20 Z989 20) 52),(R (R (R Z5738 u50 50) u51 51) u102 102),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u71 Z2023 71),Z7173,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3521⟩,⟨⟨(R u7 Z341 7),(R (R Z4937 u78 78) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6715,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2459,Z7320,Z2459,Z2459⟩,Z3823⟩,⟨⟨Z573,(R (R (R Z5357 u36 36) u50 50) u90 90),Z573,Z573⟩,⟨(R Z1472 u30 30),(R Z6829 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2865,Z7569,Z2865,Z2865⟩,(R Z4108 u78 78)⟩,⟨⟨Z758,(R Z5568 u112 112),Z758,Z758⟩,⟨(R u106 Z1758 106),Z6964,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z3263 u125 125),Z7782,(R Z3263 u125 125),(R Z3263 u125 125)⟩,(R Z4448 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4532 u50 50) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R Z5641 u50 50) u60 60),Z811,Z811⟩,⟨Z1857,(R Z7043 u28 28),Z1857,Z1857⟩,Z3373⟩,⟨⟨Z261,(R Z4750 u78 78),Z261,Z261⟩,⟨Z1076,(R (R Z5824 u50 50) u109 109),Z1076,Z1076⟩,⟨(R u110 (R u106 Z2180 106) 110),Z7211,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,Z3610⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5027 u60 60) u78 78) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1282 u90 90),Z6750,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7389,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3883⟩,⟨⟨Z597,(R (R Z5404 u50 50) u90 90),Z597,Z597⟩,⟨Z1581,Z6870,Z1581,Z1581⟩,⟨(R u57 Z2940 57),Z7627,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4615 u60 60) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,(R (R (R Z5678 u36 36) u60 60) u107 107),Z859,Z859⟩,⟨(R Z1923 u109 109),Z7073,(R Z1923 u109 109),(R Z1923 u109 109)⟩,Z3422⟩,⟨⟨(R u7 Z306 7),(R (R Z4840 u36 36) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6005,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u106 Z2284 106),(R Z7252 u28 28),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3651⟩,⟨⟨Z493,(R Z5245 u60 60),Z493,Z493⟩,⟨Z1376,Z6773,Z1376,Z1376⟩,⟨(R Z2664 u116 116),Z7471,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4018 u109 109)⟩,⟨⟨Z657,(R (R Z5448 u36 36) u50 50),Z657,Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6894,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3034 57),Z7699,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4648 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5700 u36 36) u51 51) u60 60),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),Z7124,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3456⟩,⟨⟨(R u71 Z329 71),(R (R Z4881 u60 60) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),Z6521,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2412,Z7287,Z2412,Z2412⟩,Z3741⟩,⟨⟨Z546,(R (R Z5305 u51 51) u60 60),Z546,Z546⟩,⟨(R (R Z1441 u84 84) u90 90),Z6807,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u62 Z2780 62),Z7515,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4071 u78 78)⟩,⟨⟨(R u7 Z725 7),(R Z5516 u51 51),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z6927,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7751 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R Z4414 u60 60)⟩⟩,⟨⟨⟨Z185,(R Z4692 u50 50),Z185,Z185⟩,⟨Z1028,(R (R Z5748 u60 60) u102 102),Z1028,Z1028⟩,⟨(R u56 Z2038 56),Z7179,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3531⟩,⟨⟨Z360,(R (R Z4955 u78 78) u102 102),Z360,Z360⟩,⟨(R Z1229 u84 84),Z6720,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7326,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3833⟩,⟨⟨Z578,(R (R Z5362 u36 36) u90 90),Z578,Z578⟩,⟨(R (R Z1496 u94 94) u125 125),Z6834,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2872 u120 120),Z7581,(R Z2872 u120 120),(R Z2872 u120 120)⟩,(R Z4118 u78 78)⟩,⟨⟨Z773,(R Z5576 u50 50),Z773,Z773⟩,⟨(R Z1787 u36 36),Z6986,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z3320,Z7791,Z3320,Z3320⟩,(R Z4463 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4546 u60 60) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R (R (R Z5655 u36 36) u102 102) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1866,Z7049,Z1866,Z1866⟩,Z3382⟩,⟨⟨Z267,(R (R Z4793 u50 50) u90 90),Z267,Z267⟩,⟨Z1082,(R (R Z5833 u60 60) u109 109),Z1082,Z1082⟩,⟨Z2196,Z7218,Z2196,Z2196⟩,Z3615⟩,⟨⟨(R u65 Z427 65),(R (R Z5032 u78 78) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z6754 u28 28),Z1341,Z1341⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7405,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,(R Z3942 u109 109)⟩,⟨⟨Z605,(R (R (R Z5410 u51 51) u60 60) u90 90),Z605,Z605⟩,⟨Z1590,Z6878,Z1590,Z1590⟩,⟨(R u57 Z2948 57),(R Z7646 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4296 u51 51) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4620 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,(R (R (R Z5682 u36 36) u51 51) u109 109),Z909,Z909⟩,⟨Z1937,Z7078,Z1937,Z1937⟩,Z3428⟩,⟨⟨(R u7 Z316 7),(R (R Z4844 u36 36) u51 51),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),Z6089,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2316 u46 46),Z7258,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3670⟩,⟨⟨Z500,(R (R Z5250 u36 36) u109 109),Z500,Z500⟩,⟨Z1386,Z6786,Z1386,Z1386⟩,⟨Z2735,Z7483,Z2735,Z2735⟩,(R Z4024 u112 112)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5459 u51 51) u102 102),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1638,Z6898,Z1638,Z1638⟩,⟨(R u121 Z3055 121),Z7719,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4352 u51 51)⟩⟩,⟨⟨⟨Z88,(R (R Z4656 u51 51) u112 112),Z88,Z88⟩,⟨(R u20 Z973 20),(R (R (R Z5719 u50 50) u102 102) u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2010 71),Z7146,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3471⟩,⟨⟨(R u71 Z333 71),(R (R Z4887 u60 60) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),Z6641,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2426,Z7295,Z2426,Z2426⟩,Z3758⟩,⟨⟨Z551,(R (R Z5338 u60 60) u90 90),Z551,Z551⟩,⟨(R (R Z1446 u84 84) u90 90),Z6813,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2792 62),Z7521,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4088 u78 78) u107 107)⟩,⟨⟨(R u71 Z740 71),(R (R Z5527 u36 36) u51 51),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z6934,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z3233 u64 64),(R Z7758 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4424 u36 36)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4704 u51 51) u60 60),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1044,(R (R (R Z5796 u50 50) u107 107) u112 112),Z1044,Z1044⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z7189,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,Z3566⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4993 u36 36) u78 78) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6731,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2507,Z7347,Z2507,Z2507⟩,Z3866⟩,⟨⟨Z582,(R (R (R Z5383 u90 90) u107 107) u112 112),Z582,Z582⟩,⟨Z1553,(R Z6844 u28 28),Z1553,Z1553⟩,⟨(R Z2876 u120 120),(R Z7591 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z4203⟩,⟨⟨Z779,(R (R Z5589 u36 36) u107 107),Z779,Z779⟩,⟨(R Z1791 u51 51),Z7016,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z3325,Z7820,Z3325,Z3325⟩,(R (R Z4478 u36 36) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23770 ok23770)
