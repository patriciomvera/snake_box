import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s31643 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080962875676033076) (lf 90117) (lf 90117)) (node (lf 99517145063557) (lf 92365688209448) (lf 99517145063557) (lf 99517145063557)) (node (lf 112163408068740) (lf 8634112159970596012096) (lf 112163408068740) (lf 112163408068740)) (node (lf 1818814) (lf 6493992586751244533782) (lf 1818814) (lf 1818814))) (node (node (lf 221195) (lf 981896874993221643) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 1080958476085690412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 6711672918) (lf 7449731143) (lf 7449731143)) (node (lf 3227943) (lf 7453376406470775062560) (lf 3227943) (lf 3227943))) (node (node (lf 12013756563) (lf 1080992560946429963) (lf 12013756563) (lf 12013756563)) (node (lf 1080961229026328744) (lf 1053941275965423668) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122610245066955) (lf 6493992579054663139336) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473751) (lf 8191264192615101841456) (lf 3473751) (lf 3473751))) (node (node (lf 88521223348365) (lf 85768618639388) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466155389082) (lf 1035927976699265078) (lf 104466155389082) (lf 104466155389082)) (node (lf 131407411765419) (lf 7231817308207136849932) (lf 131407411765419) (lf 131407411765419)) (lf 1080949679992307723))) (node (node (node (lf 1204359) (lf 100064618643510) (lf 1204359) (lf 1204359)) (node (lf 96218610196643) (lf 981877083784003624) (lf 96218610196643) (lf 96218610196643)) (node (lf 113263053914246) (lf 128649974677576) (lf 113263053914246) (lf 113263053914246)) (node (lf 3293449) (lf 7674701301061115166742) (lf 3293449) (lf 3293449))) (node (node (lf 112711552835717) (lf 119852807913483) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 8855491092258906521644) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750412361) (lf 1080990361923141728) (lf 53331750412361) (lf 53331750412361)) (node (lf 3178809) (lf 7453277329477995986980) (lf 3178809) (lf 3178809))) (node (node (lf 10256632915856606773254) (lf 810733699665920028) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824083) (lf 1035926877187637300) (lf 12550824083) (lf 12550824083)) (node (lf 14967070879) (lf 7453250292487068925960) (lf 14967070879) (lf 14967070879)) (lf 3539297)) (node (node (lf 10805829783) (lf 774711501327269928) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372719) (lf 1053944574500208698) (lf 106115691372719) (lf 106115691372719)) (node (lf 630829) (lf 7453232280287582666764) (lf 630829) (lf 630829)) (lf 92368037249064))) (node (node (node (lf 2483134469) (lf 105562176553024) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 1053934678895788072) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206375243971) (lf 131948912345160) (lf 129206375243971) (lf 129206375243971)) (node (lf 3195157) (lf 7453232287984164061210) (lf 3195157) (lf 3195157))) (node (node (lf 81605370723245044590002182) (lf 9060483158) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 8486340042399976734772) (lf 11879702699) (lf 11879702699)) (node (lf 16107839692) (lf 7674476113383164837896) (lf 16107839692) (lf 16107839692)) (node (lf 3350935) (lf 7305703377987562766374) (lf 3350935) (lf 3350935))) (node (node (lf 1220745) (lf 837755297430192156) (lf 1220745) (lf 1220745)) (node (lf 34638307581975) (lf 8486367065097252634678) (lf 34638307581975) (lf 34638307581975)) (node (lf 1053968771877191842) (lf 7453376393276635529224) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3506545)) (node (node (lf 10805829789) (lf 7084369471799921393704) (lf 10805829789) (lf 10805829789)) (node (lf 4362477601) (lf 105559827742784) (lf 4362477601) (lf 4362477601)) (node (lf 132507192058031) (lf 7453160227091591118868) (lf 132507192058031) (lf 132507192058031)) (lf 94567060373548))) (node (node (node (lf 188423) (lf 9060401224) (lf 188423) (lf 188423)) (node (lf 11342749833) (lf 8486322023603420708908) (lf 11342749833) (lf 11342749833)) (node (lf 13758980293) (lf 131948912230484) (lf 13758980293) (lf 13758980293)) (node (lf 3391773) (lf 7010510433512864399392) (lf 3391773) (lf 3391773))) (node (node (lf 3288473609) (lf 1080983766665396314) (lf 3288473609) (lf 3288473609)) (node (lf 91880723694654925561987088) (lf 98962489540660) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641372183) (lf 7674521149379438624776) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244363) (lf 7453277332776530870314) (lf 3244363) (lf 3244363))) (node (node (lf 8043492070650799079562) (lf 1053928081825792028) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 171528109342760) (lf 981884780365381686) (lf 171528109342760) (lf 171528109342760)) (node (lf 15503777959) (lf 7231790286609372577804) (lf 15503777959) (lf 15503777959)) (lf 810733698323546123)) (node (node (lf 12013887651) (lf 8855274917277769089064) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 105559559422016) (lf 15235326147) (lf 15235326147)) (node (lf 16174948529) (lf 7305793440084505690132) (lf 16174948529) (lf 16174948529)) (lf 98960878764043)))) (node (node (node (node (lf 155659) (lf 864791188308672523) (lf 155659) (lf 155659)) (node (lf 774711505958748292) (lf 918826688732299304) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1630279) (lf 112155958018120) (lf 1630279) (lf 1630279)) (node (lf 3195139) (lf 8191093041535610290198) (lf 3195139) (lf 3195139))) (node (node (lf 1269899) (lf 112159246549068) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 94564711563308) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 131948912345174) (lf 14966989007) (lf 14966989007)) (node (lf 3162411) (lf 8781559994178788212768) (lf 3162411) (lf 3162411))) (node (node (lf 46732801187861) (lf 7084306414808068325404) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 98962758090804) (lf 3691421747) (lf 3691421747)) (node (lf 999919527894007962) (lf 7674584199774221926408) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440987) (lf 7674728344649111994430) (lf 3440987) (lf 3440987))) (node (node (lf 1302559) (lf 1053928081826021404) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 8855491097756464660534) (lf 35738356244535) (lf 35738356244535)) (node (lf 130857655943338) (lf 6125039685380314759180) (lf 130857655943338) (lf 130857655943338)) (lf 810740295393411083))) (node (node (node (lf 1335435) (lf 1080963975187660854) (lf 1335435) (lf 1335435)) (node (lf 127005875314855) (lf 1053934678895673384) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035941177349128326) (lf 126450683002952) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 3244301) (lf 7453376400973216923670) (lf 3244301) (lf 3244301))) (node (node (lf 918828891447050372) (lf 9060515924) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 96768634421388) (lf 819754093999734836) (lf 96768634421388) (lf 96768634421388)) (node (lf 62128917192781) (lf 8855491124144743727206) (lf 62128917192781) (lf 62128917192781)) (node (lf 3309881) (lf 7674728330355460833316) (lf 3309881) (lf 3309881))) (node (node (lf 12282159251) (lf 8486313007608072929308) (lf 12282159251) (lf 12282159251)) (node (lf 3557072917) (lf 8855473082258443518004) (lf 3557072917) (lf 3557072917)) (node (lf 193520556818464) (lf 7453277314084833198088) (lf 193520556818464) (lf 193520556818464)) (lf 3359079)) (node (node (lf 12819095707) (lf 8855211866882985787432) (lf 12819095707) (lf 12819095707)) (node (lf 12953575583) (lf 102261292957754) (lf 12953575583) (lf 12953575583)) (node (lf 62129856929839) (lf 7453250294686092181516) (lf 62129856929839) (lf 62129856929839)) (lf 1053934680841994280))) (node (node (node (lf 4630814725) (lf 105558888153099) (lf 4630814725) (lf 4630814725)) (node (lf 3288670245) (lf 8855491090059883266088) (lf 3288670245) (lf 3288670245)) (node (lf 8043708269824413548682) (lf 1080976068271833164) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3211543) (lf 7453340374375221149722) (lf 3211543) (lf 3211543))) (node (node (lf 1302663) (lf 9328951382) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 864790090139303988) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 7231790284410349322248) (lf 6107619411) (lf 6107619411)) (node (lf 3547567) (lf 7453340380972290916390) (lf 3547567) (lf 3547567))) (node (node (lf 32437673631771) (lf 864776895999770652) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015642742935) (lf 100061330079798) (lf 105015642742935) (lf 105015642742935)) (node (lf 56631493189671) (lf 8191264170624869285896) (lf 56631493189671) (lf 56631493189671)) (lf 3473779)) (node (node (lf 105563922088092) (lf 8043600163634562908200) (lf 105563922088092) (lf 105563922088092)) (node (lf 12953567408) (lf 918839882737614912) (lf 12953567408) (lf 12953567408)) (node (lf 131407411994831) (lf 7674539170375017906196) (lf 131407411994831) (lf 131407411994831)) (lf 94567328825388))) (node (node (node (lf 1237127) (lf 119856096297032) (lf 1237127) (lf 1237127)) (node (lf 32438747504683) (lf 837764095402262572) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432077) (lf 6711672916) (lf 14027432077) (lf 14027432077)) (node (lf 3178785) (lf 8191102054232423186464) (lf 3178785) (lf 3178785))) (node (node (lf 5436219409) (lf 126450683084811) (lf 5436219409) (lf 5436219409)) (node (lf 91882494649641645491159056) (lf 1080962874132201524) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 12618104422856248573974) (lf 6125012661583527231496) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3211601) (lf 7453376411968333201450) (lf 3211601) (lf 3211601))) (node (node (lf 1286173) (lf 918820092602056732) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 1053942375477051446) (lf 34638576050203) (lf 34638576050203)) (node (lf 1071983720075411622) (lf 8191020978444014092300) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 864776894657298443)) (node (node (lf 29140078338083) (lf 864783493203755048) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161633475) (lf 1080969471202082880) (lf 14161633475) (lf 14161633475)) (node (lf 679987) (lf 7674737328758622568468) (lf 679987) (lf 679987)) (lf 98965106901044)))) (node (node (node (node (lf 548883) (lf 918834384642424843) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 8855355982071061905448) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 1035940071326974024) (lf 56630151028807) (lf 56630151028807)) (node (lf 3293443) (lf 6494019608349008805910) (lf 3293443) (lf 3293443))) (node (node (lf 42334217707533) (lf 1053954472319729740) (lf 42334217707533) (lf 42334217707533)) (node (lf 24741897609229) (lf 981879283478380588) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 1035947767908565082) (lf 16040714443) (lf 16040714443)) (node (lf 3309867) (lf 7453232293481722200100) (lf 3309867) (lf 3309867))) (node (node (lf 12147925139) (lf 756690505076899868) (lf 12147925139) (lf 12147925139)) (node (lf 12282405043) (lf 981883681524891700) (lf 12282405043) (lf 12282405043)) (node (lf 14631403676) (lf 7231871349203642138632) (lf 14631403676) (lf 14631403676)) (node (lf 3277151) (lf 8191264200311683235902) (lf 3277151) (lf 3277151))) (node (node (lf 6375612447) (lf 6715389554328785485864) (lf 6375612447) (lf 6375612447)) (node (lf 11732417495893935570990) (lf 864793389479493690) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 876645) (lf 7674566187574735667212) (lf 876645) (lf 876645)) (lf 92368037019688))) (node (node (node (lf 1597603) (lf 102260219002891) (lf 1597603) (lf 1597603)) (node (lf 6715398561535624495238) (lf 8486484150990983086120) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120437257) (lf 1053962166686400584) (lf 44535120437257) (lf 44535120437257)) (node (lf 3162383) (lf 8781559988681230073878) (lf 3162383) (lf 3162383))) (node (node (lf 385041) (lf 126450682986507) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 8486322028001467220020) (lf 4228259887) (lf 4228259887)) (node (lf 101553901283135817486237712) (lf 5903588682303826657288) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3506491) (lf 7674755351953225105444) (lf 3506491) (lf 3506491))) (node (node (lf 10805764245) (lf 819740898920677404) (lf 10805764245) (lf 10805764245)) (node (lf 12148162708) (lf 837769592691966006) (lf 12148162708) (lf 12148162708)) (node (lf 7181475939) (lf 7305766411889671651336) (lf 7181475939) (lf 7181475939)) (lf 3244399)) (node (node (lf 14966841503) (lf 810740297540993064) (lf 14966841503) (lf 14966841503)) (node (lf 12819325087) (lf 1080966172667281466) (lf 12819325087) (lf 12819325087)) (node (lf 13503521126143666798638) (lf 7674638245168773726220) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 1080956278874701864))) (node (node (node (lf 13221568645) (lf 105559827677195) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824421) (lf 810742497637990444) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634058124478159274122) (lf 112156897706060) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3326231) (lf 7674737332057157451802) (lf 3326231) (lf 3326231))) (node (node (lf 1695903) (lf 119856096346202) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 864790091213045812) (lf 16040452263) (lf 16040452263)) (node (lf 119860928987282) (lf 5682272789415183171592) (lf 119860928987282) (lf 119860928987282)) (node (lf 3227975) (lf 7674728331454972461094) (lf 3227975) (lf 3227975))) (node (node (lf 85231410240267290920763402) (lf 8486367050803601473564) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104465886920854) (lf 1035927976699035702) (lf 104465886920854) (lf 104465886920854)) (node (lf 13208400242012121219110) (lf 5534689831825006821388) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3449251)) (node (node (lf 2886000675) (lf 8633895973994342301736) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 105558888316992) (lf 1597507) (lf 1597507)) (node (lf 16040911023) (lf 7674566191972782178324) (lf 16040911023) (lf 16040911023)) (lf 94567328940076))) (node (node (node (lf 9740061023700435124228) (lf 9328951368) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90068884478223274941366282) (lf 864785693166534700) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 128649974808660) (lf 5436465227) (lf 5436465227)) (node (lf 3293473) (lf 7305703374689027883040) (lf 3293473) (lf 3293473))) (node (node (lf 1812127763) (lf 126453166162020) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783081) (lf 8486421107193269551156) (lf 106114751783081) (lf 106114751783081)) (node (lf 1558297154224275482) (lf 6051252706886319079432) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391829) (lf 8781559999676346351658) (lf 3391829) (lf 3391829))) (node (node (lf 18143888187405) (lf 85768618541084) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814563866) (lf 100062269718582) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1974441) (lf 6272568601973985820684) (lf 1974441) (lf 1974441)) (lf 85767544340491)) (node (node (lf 29140078338053) (lf 8486367057400671240232) (lf 29140078338053) (lf 29140078338053)) (node (lf 55530236715075) (lf 8855419045659984740416) (lf 55530236715075) (lf 55530236715075)) (node (lf 1728691) (lf 7453178242589612261398) (lf 1728691) (lf 1728691)) (lf 98965106982964)))) (node (node (node (node (lf 1138821) (lf 100064618528822) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 92365688307752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 119852807913544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3178761) (lf 7453277321781414592534) (lf 3178761) (lf 3178761))) (node (node (lf 81000833945388945089052676) (lf 9060401236) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288702989) (lf 1035922479141126188) (lf 3288702989) (lf 3288702989)) (node (lf 1712209) (lf 126450683117664) (lf 1712209) (lf 1712209)) (node (lf 3244337) (lf 7231889378995314442276) (lf 3244337) (lf 3244337))) (node (node (lf 810733704834072708) (lf 8486258964412544385052) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550856883) (lf 98962758172724) (lf 12550856883) (lf 12550856883)) (node (lf 53332690001999) (lf 8191102041038283653128) (lf 53332690001999) (lf 53332690001999)) (node (lf 3408225) (lf 8191291225207982391364) (lf 3408225) (lf 3408225))) (node (node (lf 4228112407) (lf 7527046293573482151976) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405495) (lf 102260219117626) (lf 106115691405495) (lf 106115691405495)) (node (lf 925773) (lf 7305649320498383061004) (lf 925773) (lf 925773)) (lf 92368305553448))) (node (node (node (lf 1409359877) (lf 102263910334522) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 1035920280117837864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 128649974775880) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3293455) (lf 7453205266386399789082) (lf 3293455) (lf 3293455))) (node (node (lf 385031) (lf 131950724382804) (lf 385031) (lf 385031)) (node (lf 7449468971) (lf 837768492375031860) (lf 7449468971) (lf 7449468971)) (node (lf 14027440332) (lf 6493884492663606050824) (lf 14027440332) (lf 14027440332)) (node (lf 3244351) (lf 7453250308979743342630) (lf 3244351) (lf 3244351))) (node (node (lf 1319063) (lf 819740900531290140) (lf 1319063) (lf 1319063)) (node (lf 4228309031) (lf 864791189785149494) (lf 4228309031) (lf 4228309031)) (node (lf 15504007363) (lf 7453367386077380771848) (lf 15504007363) (lf 15504007363)) (lf 3342703)) (node (node (lf 53330676293661) (lf 810740298614734888) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 105558754000960) (lf 1581121) (lf 1581121)) (node (lf 16175194347) (lf 7453376395475658784780) (lf 16175194347) (lf 16175194347)) (lf 864785690750451723))) (node (node (node (lf 11074183301) (lf 1080969472745799744) (lf 11074183301) (lf 11074183301)) (node (lf 11879653543) (lf 7084369473998944649260) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 1080976068271964236) (lf 42336231399437) (lf 42336231399437)) (node (lf 3277083) (lf 6125057710773940551712) (lf 3277083) (lf 3277083))) (node (node (lf 2214731789) (lf 1035947767908483083) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672361) (lf 918833285130944564) (lf 62125695672361) (lf 62125695672361)) (node (lf 186922681532436) (lf 7010438362724686807048) (lf 186922681532436) (lf 186922681532436)) (node (lf 3408201) (lf 8191264187117543702566) (lf 3408201) (lf 3408201))) (node (node (lf 102815008792731) (lf 85767544700956) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362526761) (lf 918834385984782390) (lf 4362526761) (lf 4362526761)) (node (lf 15504007367) (lf 6124985642184786214924) (lf 15504007367) (lf 15504007367)) (lf 3383707)) (node (node (lf 15235063971) (lf 837761895305265192) (lf 15235063971) (lf 15235063971)) (node (lf 97322144410151951708749891) (lf 1035933474257272896) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1657386792661942320) (lf 7674593213570546450452) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 837768490630152203))) (node (node (node (lf 9740205152083120300038) (lf 131950724382792) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 96218878664867) (lf 918828887084433452) (lf 96218878664867) (lf 96218878664867)) (node (lf 5302214727) (lf 1080992560946430036) (lf 5302214727) (lf 5302214727)) (node (lf 3260709) (lf 7453340377673756033056) (lf 3260709) (lf 3260709))) (node (node (lf 14161191059) (lf 131950724382820) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833321) (lf 981883680853753908) (lf 132503030833321) (lf 132503030833321)) (node (lf 14967070875) (lf 7453205256490795139080) (lf 14967070875) (lf 14967070875)) (node (lf 3539285) (lf 7674728336952530599984) (lf 3539285) (lf 3539285))) (node (node (lf 1279039888305586188) (lf 85768618557468) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911211163) (lf 8855419040162426601526) (lf 105015911211163) (lf 105015911211163)) (node (lf 61030076604459) (lf 7674521151578461880332) (lf 61030076604459) (lf 61030076604459)) (lf 85771235885084)) (node (node (lf 88255274414891845003001860) (lf 92364614467624) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55530505183301) (lf 1080969471202164800) (lf 55530505183301) (lf 55530505183301)) (node (lf 7986667575) (lf 7453205264187376533526) (lf 7986667575) (lf 7986667575)) (lf 1035926879402246196))))) (node (node (node (node (node (lf 155653) (lf 1080962874132037643) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 1035920280117641256) (lf 99517413499013) (lf 99517413499013)) (node (lf 112163408068740) (lf 8855473088855513284672) (lf 112163408068740) (lf 112163408068740)) (node (lf 15973728446) (lf 7231862349700968775702) (lf 15973728446) (lf 15973728446))) (node (node (lf 352267) (lf 981896878281670732) (lf 352267) (lf 352267)) (node (lf 8633859947400709554314) (lf 918828888695078956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449862223) (lf 131948912312406) (lf 7449862223) (lf 7449862223)) (node (lf 3260711) (lf 7674737335355692335136) (lf 3260711) (lf 3260711))) (node (node (lf 14161240211) (lf 1080992562758418538) (lf 14161240211) (lf 14161240211)) (node (lf 1080969475564880044) (lf 1080962874132299828) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122610245066907) (lf 7231862342004387381256) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490135) (lf 8781560002974881234992) (lf 3490135) (lf 3490135))) (node (node (lf 10805813389) (lf 1035913683048071196) (lf 10805813389) (lf 10805813389)) (node (lf 102816283967642) (lf 1053942375477182518) (lf 102816283967642) (lf 102816283967642)) (node (lf 129207851638955) (lf 7305604284502109274124) (lf 129207851638955) (lf 129207851638955)) (lf 1080949681804935196))) (node (node (node (lf 1335431) (lf 100064887078966) (lf 1335431) (lf 1335431)) (node (lf 100616656707747) (lf 92365419888680) (lf 100616656707747) (lf 100616656707747)) (node (lf 1035941177349128326) (lf 131948912214088) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 3326217) (lf 7305793441184017317910) (lf 3326217) (lf 3326217))) (node (node (lf 112711552966797) (lf 119856096297044) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768634470564) (lf 6863008549512073887796) (lf 96768634470564) (lf 96768634470564)) (node (lf 62128917192783) (lf 1080992560946430048) (lf 62128917192783) (lf 62128917192783)) (node (lf 3211577) (lf 7453340379872779288612) (lf 3211577) (lf 3211577))) (node (node (lf 10256777031044682629126) (lf 810733700471226396) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 6863008549520194945170) (lf 1053941275965554740) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610177917086) (lf 7674611221371986198536) (lf 122610177917086) (lf 122610177917086)) (lf 3391845)) (node (node (lf 12819112095) (lf 774711501595705384) (lf 12819112095) (lf 12819112095)) (node (lf 106115691372703) (lf 1080966172667084858) (lf 106115691372703) (lf 106115691372703)) (node (lf 1957999) (lf 7674593209172499939340) (lf 1957999) (lf 1957999)) (lf 92368305684520))) (node (node (node (lf 4630618117) (lf 105562176651328) (lf 4630618117) (lf 4630618117)) (node (lf 3288670247) (lf 1080956277062664232) (lf 3288670247) (lf 3288670247)) (node (lf 129207314784459) (lf 1080992560946430024) (lf 129207314784459) (lf 129207314784459)) (node (lf 3227925) (lf 8191102050933888303130) (lf 3227925) (lf 3227925))) (node (node (lf 1302667) (lf 6443155467) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 8633913994989921583156) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 5682263782215928414216) (lf 1728595) (lf 1728595)) (node (lf 3375425) (lf 7453277330577507614758) (lf 3375425) (lf 3375425))) (node (node (lf 1319049) (lf 837755299309240348) (lf 1319049) (lf 1319049)) (node (lf 105015642841255) (lf 8633941017687197483062) (lf 105015642841255) (lf 105015642841255)) (node (lf 1603336999258325028) (lf 7674737322161552801800) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359091)) (node (node (lf 106113677910173) (lf 7527091329569755938856) (lf 106113677910173) (lf 106113677910173)) (node (lf 1441187619047604256) (lf 1035933474257174592) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16175194319) (lf 7231817312605183361044) (lf 16175194319) (lf 16175194319)) (lf 94563637493771))) (node (node (node (lf 319495) (lf 9328836680) (lf 319495) (lf 319495)) (node (lf 11879653513) (lf 8633895976193365557292) (lf 11879653513) (lf 11879653513)) (node (lf 13758980237) (lf 119853210615892) (lf 13758980237) (lf 13758980237)) (node (lf 3440925) (lf 7305658338692754096160) (lf 3440925) (lf 3440925))) (node (node (lf 5435957257) (lf 9060515936) (lf 5435957257) (lf 5435957257)) (node (lf 91882494649641645491191848) (lf 98962757976116) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12618104422856248672326) (lf 8191029983444245594120) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260747) (lf 7453340383171314171946) (lf 3260747) (lf 3260747))) (node (node (lf 8043618172539944263818) (lf 1080949679992668188) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 171528109326376) (lf 100062001266742) (lf 171528109326376) (lf 171528109326376)) (node (lf 131407143526567) (lf 7305577262904345001996) (lf 131407143526567) (lf 131407143526567)) (lf 819740897712504843)) (node (node (lf 15235113123) (lf 864783492264230952) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 105559827857472) (lf 13624729795) (lf 13624729795)) (node (lf 132507124760752) (lf 7453367392674450538516) (lf 132507124760752) (lf 132507124760752)) (lf 918833285130780683)))) (node (node (node (node (lf 286731) (lf 100064618414134) (lf 286731) (lf 286731)) (node (lf 810740302977712260) (lf 918826689403387944) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 47833655337027) (lf 981896874993221704) (lf 47833655337027) (lf 47833655337027)) (node (lf 3219847) (lf 6494001593950499291158) (lf 3219847) (lf 3219847))) (node (node (lf 1400971) (lf 112159514984524) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 1080958476085788716) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 1080990361923141718) (lf 16040730831) (lf 16040730831)) (node (lf 3195179) (lf 6272640672762163413028) (lf 3195179) (lf 3195179))) (node (node (lf 10182836931262867980292) (lf 756690504137375772) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959857203) (lf 1035926877187522612) (lf 3959857203) (lf 3959857203)) (node (lf 1794253) (lf 8781388844198808289288) (lf 1794253) (lf 1794253)) (node (lf 3490139) (lf 7453376422963449479230) (lf 3490139) (lf 3490139))) (node (node (lf 2214846491) (lf 1080949679992897564) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244511) (lf 864793387868880954) (lf 35738356244511) (lf 35738356244511)) (node (lf 129207784521898) (lf 7231844329804901122060) (lf 129207784521898) (lf 129207784521898)) (lf 819747500218302504))) (node (node (node (lf 1597579) (lf 1080963975456096310) (lf 1597579) (lf 1597579)) (node (lf 127005338427555) (lf 1080956277062549544) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535120453701) (lf 128649974693960) (lf 44535120453701) (lf 44535120453701)) (node (lf 3260685) (lf 7674737329858134196246) (lf 3260685) (lf 3260685))) (node (node (lf 918828892453707914) (lf 6711574539) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1433647) (lf 8043600170231632674868) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 5460866824533992112136) (lf 62128917192777) (lf 62128917192777)) (node (lf 3359035) (lf 7453376408669798318116) (lf 3359035) (lf 3359035))) (node (node (lf 12282224791) (lf 8633886960198017777692) (lf 12282224791) (lf 12282224791)) (node (lf 1387137825643986964) (lf 8855491096656953032756) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 193520556703776) (lf 7674638242969750470664) (lf 193520556703776) (lf 193520556703776)) (lf 3408231)) (node (node (lf 14966579355) (lf 6715425583125804515368) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309471) (lf 1080966172667183162) (lf 105015911309471) (lf 105015911309471)) (node (lf 62129856897103) (lf 7674611223571009454092) (lf 62129856897103) (lf 62129856897103)) (lf 1053934681110429736))) (node (node (node (lf 9463472261) (lf 981890277923356683) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 6715425585324827770924) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 112156897624140) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3227927) (lf 7453367395972985421850) (lf 3227927) (lf 3227927))) (node (node (lf 1433735) (lf 126452897726550) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 864790090273521716) (lf 12819226795) (lf 12819226795)) (node (lf 6107586627) (lf 7305577260705321746440) (lf 6107586627) (lf 6107586627)) (node (lf 3457347) (lf 7674701309857208188966) (lf 3457347) (lf 3457347))) (node (node (lf 50031738724379) (lf 864776896133988380) (lf 50031738724379) (lf 50031738724379)) (node (lf 104465887019174) (lf 981884780365283382) (lf 104465887019174) (lf 104465887019174)) (node (lf 61029808136231) (lf 8781559980984648679432) (lf 61029808136231) (lf 61029808136231)) (lf 3506547)) (node (node (lf 1335331) (lf 819747497601056808) (lf 1335331) (lf 1335331)) (node (lf 12953567392) (lf 918839883811356736) (lf 12953567392) (lf 12953567392)) (node (lf 16040943823) (lf 7231844334202947633172) (lf 16040943823) (lf 16040943823)) (lf 981879282806915083))) (node (node (node (lf 1368199) (lf 9060483144) (lf 1368199) (lf 1368199)) (node (lf 32438613270563) (lf 8855274919476792344620) (lf 32438613270563) (lf 32438613270563)) (node (lf 13758931085) (lf 128649974775892) (lf 13758931085) (lf 13758931085)) (node (lf 3211553) (lf 7305676353091263610912) (lf 3211553) (lf 3211553))) (node (node (lf 1204243) (lf 131950455947360) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 918833285667848244) (lf 97318524526761) (lf 97318524526761)) (node (lf 1794139) (lf 6272586614173472079880) (lf 1794139) (lf 1794139)) (node (lf 3244369) (lf 7674737340853250474026) (lf 3244369) (lf 3244369))) (node (node (lf 18143888236565) (lf 8486421093999130017820) (lf 18143888236565) (lf 18143888236565)) (node (lf 32439015923739) (lf 1080963973643927606) (lf 32439015923739) (lf 32439015923739)) (node (lf 1974503) (lf 8781316788803793485836) (lf 1974503) (lf 1974503)) (lf 85770967253020)) (node (node (lf 29140078370853) (lf 8043645199630836695080) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235375299) (lf 981890278594658368) (lf 15235375299) (lf 15235375299)) (node (lf 1666396739890462770) (lf 7674755343157132083220) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 98961818288139)))) (node (node (node (node (lf 548899) (lf 100064618512438) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 92364748783656) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687899719) (lf 1053954470104891464) (lf 56630687899719) (lf 56630687899719)) (node (lf 3318163) (lf 7453250300183650320406) (lf 3318163) (lf 3318163))) (node (node (lf 42334217674757) (lf 1080976069815566412) (lf 42334217674757) (lf 42334217674757)) (node (lf 3020251173) (lf 8634058105779951190060) (lf 3020251173) (lf 3020251173)) (node (lf 14966972615) (lf 1053962166686482522) (lf 14966972615) (lf 14966972615)) (node (lf 3326251) (lf 7674593222366639472676) (lf 3326251) (lf 3326251))) (node (node (lf 10537312389) (lf 8043537106642709839900) (lf 10537312389) (lf 10537312389)) (node (lf 12550840499) (lf 8486484157588052852788) (lf 12550840499) (lf 12550840499)) (node (lf 1826911) (lf 7305658325498614562824) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 7674737355146901635140) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 6862963506918730334248) (lf 2080595991) (lf 2080595991)) (node (lf 11732417495893935505438) (lf 864793389747929146) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 876621) (lf 6125057699778824273932) (lf 876621) (lf 876621)) (lf 92368305455144))) (node (node (node (lf 7158066364012550996100) (lf 102260353220619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 8634058103580927934504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1477224663142154308) (lf 1080983764853276744) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 3211535) (lf 8781587010278994346006) (lf 3211535) (lf 3211535))) (node (node (lf 647185) (lf 128652189450324) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 8633895980591412068404) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298487312) (lf 6051162634893771505672) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3522875) (lf 8191264186018032074788) (lf 3522875) (lf 3522875))) (node (node (lf 10134659209) (lf 7527091322972686172188) (lf 10134659209) (lf 10134659209)) (node (lf 99517749035156) (lf 8855274924974350483510) (lf 99517749035156) (lf 99517749035156)) (node (lf 7181492323) (lf 7453340364479616499720) (lf 7181492323) (lf 7181492323)) (lf 3260783)) (node (node (lf 1318945) (lf 810740297675210792) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 1080966172667314234) (lf 12819292335) (lf 12819292335)) (node (lf 13503521126143398363182) (lf 7453340366678639755276) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 810742494416699403))) (node (node (node (lf 10000375941) (lf 105562445217856) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 8486313016404165951532) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 1080976068271931468) (lf 1679437) (lf 1679437)) (node (lf 3162395) (lf 7674755346455666966554) (lf 3162395) (lf 3162395))) (node (node (lf 1695919) (lf 119855827943514) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 8486367063997741006900) (lf 16040583343) (lf 16040583343)) (node (lf 186922681647172) (lf 5903633718300100444168) (lf 186922681647172) (lf 186922681647172)) (node (lf 3260743) (lf 7453376409769309945894) (lf 3260743) (lf 3260743))) (node (node (lf 85232590831888008332066826) (lf 8633941003393546321948) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855784546461073558) (lf 1053942375476953142) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 13208400238163494748198) (lf 5682263784414951669772) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3187075)) (node (node (lf 11208532131) (lf 8855256902879259574312) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 981890277923520576) (lf 4765294659) (lf 4765294659)) (node (lf 8855513644349823500462) (lf 6493992585651732906004) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1035922481355735084))) (node (node (node (lf 9740205138888510980100) (lf 126452897726536) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884532267570048622602) (lf 8486367059599694495788) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465223) (lf 131948912345172) (lf 5436465223) (lf 5436465223)) (node (lf 3178789) (lf 7453277327278972731424) (lf 3178789) (lf 3178789))) (node (node (lf 82814444134824463330082835) (lf 128652189450340) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 132503030849705) (lf 8633995059783214399540) (lf 132503030849705) (lf 132503030849705)) (node (lf 1558295504352788506) (lf 6125039683181291503624) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424597) (lf 7453340386469849055280) (lf 3424597) (lf 3424597))) (node (node (lf 1279039888305635348) (lf 1080949679992766492) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414162721943142426) (lf 1035927976699150390) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16108011688) (lf 6493929530858903093260) (lf 16108011688) (lf 16108011688)) (lf 85771235786780)) (node (node (lf 55528894341157) (lf 8633941009990616088616) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412128323) (lf 105559827939392) (lf 46734412128323) (lf 46734412128323)) (node (lf 15168323762) (lf 8191048005539336503318) (lf 15168323762) (lf 15168323762)) (lf 98965375418420)))) (node (node (node (node (lf 1204357) (lf 981884780365135883) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 1035920280117739560) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 6443139144) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3211529) (lf 7674638250666331865110) (lf 3211529) (lf 3211529))) (node (node (lf 81000834017446539126980612) (lf 5772050443) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 1053936877919043628) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523156041) (lf 128649974808672) (lf 44535523156041) (lf 44535523156041)) (node (lf 3260721) (lf 7305676355290286866468) (lf 3260721) (lf 3260721))) (node (node (lf 1237015) (lf 8633832917002489233436) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 1035926877187604532) (lf 12282388643) (lf 12282388643)) (node (lf 53332690001951) (lf 8781397851398063046664) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440993) (lf 7674755370644922777670) (lf 3440993) (lf 3440993))) (node (node (lf 6375596055) (lf 774711500521963560) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405487) (lf 981886979388538938) (lf 106115691405487) (lf 106115691405487)) (node (lf 925741) (lf 7453223273088327909388) (lf 925741) (lf 925741)) (lf 92368037134376))) (node (node (node (lf 2483101701) (lf 1035930175722176523) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 1053934678895755304) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385855918090) (lf 131948912312392) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3326223) (lf 7674566195271317061658) (lf 3326223) (lf 3326223))) (node (node (lf 385055) (lf 119855827861590) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 837768492509249588) (lf 4228243495) (lf 4228243495)) (node (lf 131955422773452) (lf 7231754255613330292744) (lf 131955422773452) (lf 131955422773452)) (node (lf 3277119) (lf 8191120071929467584550) (lf 3277119) (lf 3277119))) (node (node (lf 1237129) (lf 819740900799725596) (lf 1237129) (lf 1237129)) (node (lf 4228309015) (lf 8043645207327418089526) (lf 4228309015) (lf 4228309015)) (node (lf 15504007331) (lf 7674728314962298044424) (lf 15504007331) (lf 15504007331)) (lf 3408241)) (node (node (lf 10625612834976808796176) (lf 8486313014205142695976) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362592305) (lf 105558888218688) (lf 4362592305) (lf 4362592305)) (node (lf 132507192090831) (lf 7674737324360576057356) (lf 132507192090831) (lf 132507192090831)) (lf 94567060275244))) (node (node (node (lf 13221666949) (lf 112159246352456) (lf 13221666949) (lf 13221666949)) (node (lf 11342766217) (lf 819749695013699628) (lf 11342766217) (lf 11342766217)) (node (lf 44535388872717) (lf 8855473095452583051340) (lf 44535388872717) (lf 44535388872717)) (node (lf 3293467) (lf 7305649331493499338784) (lf 3293467) (lf 3293467))) (node (node (lf 3288473613) (lf 1053962168632688730) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446957) (lf 98961684234292) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641470535) (lf 7231799291609604079624) (lf 52232641470535) (lf 52232641470535)) (node (lf 3457353) (lf 8781559997477323096102) (lf 3457353) (lf 3457353))) (node (node (lf 120407060603027) (lf 85768350007324) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362510377) (lf 918834386253217846) (lf 4362510377) (lf 4362510377)) (node (lf 15504007335) (lf 6272559594774731063308) (lf 15504007335) (lf 15504007335)) (lf 9060286475)) (node (node (lf 11476983971) (lf 837761896110571560) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 1053947873035190336) (lf 13356277955) (lf 13356277955)) (node (lf 16175194321) (lf 7453250299084138692628) (lf 16175194321) (lf 16175194321)) (lf 864790093561856052))) (node (node (node (lf 92368171745412) (lf 112159246417996) (lf 92368171745412) (lf 92368171745412)) (node (lf 129204361732267) (lf 981879282807144492) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989323) (lf 119853210615894) (lf 6375989323) (lf 6375989323)) (node (lf 3309861) (lf 7305793446681575456800) (lf 3309861) (lf 3309861))) (node (node (lf 10403111059) (lf 1053968763756265483) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607917) (lf 98962489638964) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569931) (lf 7674566185375712411656) (lf 14698569931) (lf 14698569931)) (node (lf 3359063) (lf 7453376415266868084784) (lf 3359063) (lf 3359063))) (node (node (lf 10805813403) (lf 1080949679992782876) (lf 10805813403) (lf 10805813403)) (node (lf 102816351084699) (lf 100062269800502) (lf 102816351084699) (lf 102816351084699)) (node (lf 58830516477995) (lf 8191029985643268849676) (lf 58830516477995) (lf 58830516477995)) (lf 85771235917852)) (node (node (lf 99517145063587) (lf 92364748685352) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042054213) (lf 1035933474257403968) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040845503) (lf 7674566193072293806102) (lf 16040845503) (lf 16040845503)) (lf 1035926879670681652))))) (node (node (node (node (node (lf 286725) (lf 837769590141796363) (lf 286725) (lf 286725)) (node (lf 6641602578041397330052) (lf 1053934678895558696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13222035588) (lf 8855491103254022799424) (lf 13222035588) (lf 13222035588)) (node (lf 3162371) (lf 7453223278585886048278) (lf 3162371) (lf 3162371))) (node (node (lf 614411) (lf 112156629106699) (lf 614411) (lf 614411)) (node (lf 8633913991695816810634) (lf 8633995055385167888428) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448523) (lf 126450683117654) (lf 14027448523) (lf 14027448523)) (node (lf 3309863) (lf 7674755349754201849888) (lf 3309863) (lf 3309863))) (node (node (lf 7748434236364146507923) (lf 6346436651858344083484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080969475564880040) (lf 981883680853770292) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 122610245001371) (lf 7305649318299359805448) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359067) (lf 7305793463174249873470) (lf 3359067) (lf 3359067))) (node (node (lf 10537312397) (lf 1080949679992864796) (lf 10537312397) (lf 10537312397)) (node (lf 855786745484361882) (lf 1080963973644058678) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 130857656139978) (lf 7453178237092054122508) (lf 130857656139978) (lf 130857656139978)) (lf 774711504212951080))) (node (node (node (lf 1597575) (lf 1035927978913873974) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 92365688324136) (lf 100617059377319) (lf 100617059377319)) (node (lf 126457193447558) (lf 6443155528) (lf 126457193447558) (lf 126457193447558)) (node (lf 3178765) (lf 7453367393773962166294) (lf 3178765) (lf 3178765))) (node (node (lf 774704907278172292) (lf 9060483156) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 96768634470540) (lf 819754093060210740) (lf 96768634470540) (lf 96768634470540)) (node (lf 53331750395977) (lf 1080990361923141732) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227961) (lf 7305793448880598712356) (lf 3227961) (lf 3227961))) (node (node (lf 10256777044239291965446) (lf 810733700605444124) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1482805) (lf 1080962874132430900) (lf 1482805) (lf 1482805)) (node (lf 53332689952801) (lf 7231916385199915925512) (lf 53332689952801) (lf 53332689952801)) (lf 3457381)) (node (node (lf 14966595743) (lf 8486276985408123666472) (lf 14966595743) (lf 14966595743)) (node (lf 12953575607) (lf 8855355991966666555450) (lf 12953575607) (lf 12953575607)) (node (lf 62129856929895) (lf 8191102043237306908684) (lf 62129856929895) (lf 62129856929895)) (lf 1035920282332479528))) (node (node (node (lf 2483200005) (lf 105558753935371) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663433) (lf 8634112146776456478760) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509461699) (lf 112156629172300) (lf 129206509461699) (lf 129206509461699)) (node (lf 3293461) (lf 7453250302382673575962) (lf 3293461) (lf 3293461))) (node (node (lf 1433739) (lf 9328918614) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 8855274923874838855732) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 5903624711100845686792) (lf 5839167571) (lf 5839167571)) (node (lf 3408193) (lf 7674638259462424887334) (lf 3408193) (lf 3408193))) (node (node (lf 87970997764232) (lf 8855274910680699322396) (lf 87970997764232) (lf 87970997764232)) (node (lf 105015642841239) (lf 8855301946572114755638) (lf 105015642841239) (lf 105015642841239)) (node (lf 1892455) (lf 8191246156226359771144) (lf 1892455) (lf 1892455)) (lf 3391859)) (node (node (lf 12953329823) (lf 819747496795750440) (lf 12953329823) (lf 12953329823)) (node (lf 106115691323553) (lf 1053947873035092032) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175194287) (lf 7305604288900155785236) (lf 16175194287) (lf 16175194287)) (lf 94567328809004))) (node (node (node (lf 581639) (lf 119855827861576) (lf 581639) (lf 581639)) (node (lf 792726454291169416) (lf 8855256905078282829868) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027432133) (lf 119853479051348) (lf 14027432133) (lf 14027432133)) (node (lf 3490077) (lf 7453232291282698944544) (lf 3490077) (lf 3490077))) (node (node (lf 3288604689) (lf 9328951392) (lf 3288604689) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 1035926877187407924) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12618104422856248672278) (lf 5903651732698609958920) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3342667) (lf 7453367404769078444074) (lf 3342667) (lf 3342667))) (node (node (lf 8043618171440365453450) (lf 918820091528314908) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1531963) (lf 100062269702198) (lf 1531963) (lf 1531963)) (node (lf 127008828350631) (lf 7453151215494289850380) (lf 127008828350631) (lf 127008828350631)) (lf 819740903416971292)) (node (node (lf 8338730055520019054755) (lf 7527136365566029725736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 1035933474257289280) (lf 14161600707) (lf 14161600707)) (node (lf 811091) (lf 7674728321559367811092) (lf 811091) (lf 811091)) (lf 98965106884660)))) (node (node (node (node (lf 548875) (lf 100060390408203) (lf 548875) (lf 548875)) (node (lf 810742502000967812) (lf 918826689671823400) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56629748359235) (lf 112156629106760) (lf 56629748359235) (lf 56629748359235)) (node (lf 3227907) (lf 7453232285785140805654) (lf 3227907) (lf 3227907))) (node (node (lf 1663115) (lf 1035940071326973963) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 94564711579692) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 1080992560946430038) (lf 13893198023) (lf 13893198023)) (node (lf 3244331) (lf 6494001601647080685604) (lf 3244331) (lf 3244331))) (node (node (lf 10182981046450943836164) (lf 7527028272577902870556) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959873587) (lf 1053941275965440052) (lf 3959873587) (lf 3959873587)) (node (lf 1794205) (lf 6272640657369000624136) (lf 1794205) (lf 1794205)) (node (lf 3539291) (lf 7674737351848366751806) (lf 3539291) (lf 3539291))) (node (node (lf 2214846487) (lf 8855473069064303984668) (lf 2214846487) (lf 2214846487)) (node (lf 34638576148511) (lf 864793388674187322) (lf 34638576148511) (lf 34638576148511)) (node (lf 1071985919098699946) (lf 7305631306099873546252) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 864783496492089384))) (node (node (node (lf 1335443) (lf 102259413696523) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 981877084186689576) (lf 127005875298467) (lf 127005875298467)) (node (lf 40136939708425) (lf 131948912230472) (lf 40136939708425) (lf 40136939708425)) (node (lf 3293453) (lf 7674755344256643710998) (lf 3293453) (lf 3293453))) (node (node (lf 139275) (lf 9328951380) (lf 139275) (lf 139275)) (node (lf 3288719403) (lf 819754094670823476) (lf 3288719403) (lf 3288719403)) (node (lf 53331750363153) (lf 5534653800828964536328) (lf 53331750363153) (lf 53331750363153)) (node (lf 3391803) (lf 7674737337554715590692) (lf 3391803) (lf 3391803))) (node (node (lf 100615985488019) (lf 8855247889082935050268) (lf 100615985488019) (lf 100615985488019)) (node (lf 99517816152213) (lf 837769591081353270) (lf 99517816152213) (lf 99517816152213)) (node (lf 1859683) (lf 8781442887394336833544) (lf 1859683) (lf 1859683)) (lf 3457383)) (node (node (lf 12819095703) (lf 7084360464600666636328) (lf 12819095703) (lf 12819095703)) (node (lf 12819325111) (lf 1080966172667199546) (lf 12819325111) (lf 12819325111)) (node (lf 13503521126143666995278) (lf 7305703363693911605260) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 1080956278606266408))) (node (node (node (lf 10000343173) (lf 105562176749632) (lf 10000343173) (lf 10000343173)) (node (lf 2751766537) (lf 7527082324569524437036) (lf 2751766537) (lf 2751766537)) (node (lf 8634058124478226456714) (lf 1080976068271849548) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3277079) (lf 7674728324857902694426) (lf 3277079) (lf 3277079))) (node (node (lf 1695879) (lf 131950455947350) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 8043645206227906461748) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 7453151213295266594824) (lf 14698569923) (lf 14698569923)) (node (lf 3162439) (lf 7305793449980110340134) (lf 3162439) (lf 3162439))) (node (node (lf 32437673615379) (lf 864776896805077020) (lf 32437673615379) (lf 32437673615379)) (node (lf 104465887019158) (lf 100062001168438) (lf 104465887019158) (lf 104465887019158)) (node (lf 65427854647335) (lf 8191291192222633558024) (lf 65427854647335) (lf 65427854647335)) (lf 3539315)) (node (node (lf 2617548835) (lf 819747497869492264) (lf 2617548835) (lf 2617548835)) (node (lf 106115624206496) (lf 8486421113790339317824) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040943791) (lf 7305631310497920057364) (lf 16040943791) (lf 16040943791)) (lf 981879286095626284))) (node (node (node (lf 1630343) (lf 6443040779) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 864785692092792876) (lf 58827831877675) (lf 58827831877675)) (node (lf 936861435992506508) (lf 131948912312404) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3244321) (lf 7453250305681208459296) (lf 3244321) (lf 3244321))) (node (node (lf 1543675923) (lf 126452897726564) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 918833285802065972) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909840411) (lf 7453178234893030866952) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342673) (lf 7674755355251759988778) (lf 3342673) (lf 3342673))) (node (node (lf 18143888236557) (lf 981870486714220572) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814629418) (lf 981884780365398070) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16175128745) (lf 5682272791614206427148) (lf 16175128745) (lf 16175128745)) (lf 85771235688476)) (node (node (lf 55528357437477) (lf 864783493874843688) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 8486484164185122619456) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859795) (lf 8781559987581718446100) (lf 1859795) (lf 1859795)) (lf 98965375336500)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100061195714571) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 981877083783987240) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630151012419) (lf 1080976068271767624) (lf 56630151012419) (lf 56630151012419)) (node (lf 3482023) (lf 8191120063133374562326) (lf 3482023) (lf 3482023))) (node (node (lf 42334217805837) (lf 1080976068271767563) (lf 42334217805837) (lf 42334217805837)) (node (lf 3020251149) (lf 94564711661612) (lf 3020251149) (lf 3020251149)) (node (lf 16040714439) (lf 1080983764853358682) (lf 16040714439) (lf 16040714439)) (node (lf 3178801) (lf 8191102056431446442020) (lf 3178801) (lf 3178801))) (node (node (lf 12147990677) (lf 756690505747988508) (lf 12147990677) (lf 12147990677)) (node (lf 12148170915) (lf 8634058110177997701172) (lf 12148170915) (lf 12148170915)) (node (lf 53332690034775) (lf 7453232278088559411208) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342687) (lf 8191246189211708604484) (lf 3342687) (lf 3342687))) (node (node (lf 4228112411) (lf 7084324435803647606824) (lf 4228112411) (lf 4228112411)) (node (lf 11732417495893667069982) (lf 8486367067296275890234) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 876589) (lf 6272631652368769122316) (lf 876589) (lf 876589)) (lf 918826692289069096))) (node (node (node (lf 1089541) (lf 981886979388424203) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 8855419032465845207080) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1477220814650114056) (lf 6711672904) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 3244303) (lf 7231844337501482516506) (lf 3244303) (lf 3244303))) (node (node (lf 253963) (lf 131950455947348) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 8855256909476329340980) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298454544) (lf 6124949611188743929864) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3162431) (lf 8781559996377811468324) (lf 3162431) (lf 3162431))) (node (node (lf 1237141) (lf 819740899725983772) (lf 1237141) (lf 1237141)) (node (lf 12148048020) (lf 864791188845625398) (lf 12148048020) (lf 12148048020)) (node (lf 6913024067) (lf 7674701293364533772296) (lf 6913024067) (lf 6913024067)) (lf 3285391)) (node (node (lf 35736342732817) (lf 8043591156435308150824) (lf 35736342732817) (lf 35736342732817)) (node (lf 12819292319) (lf 8855473085556978401338) (lf 12819292319) (lf 12819292319)) (node (lf 13503516619794991923246) (lf 7453367388276404027404) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 819749699509993516))) (node (node (node (lf 11074117765) (lf 1035933476472012864) (lf 11074117765) (lf 11074117765)) (node (lf 11342766245) (lf 8633886968994110799916) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921925) (lf 1035940071327170636) (lf 44535388921925) (lf 44535388921925)) (node (lf 3195163) (lf 8191264180520473935898) (lf 3195163) (lf 3195163))) (node (node (lf 927837191354269830) (lf 119853479051275) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 1450033) (lf 8633941016587685855284) (lf 1450033) (lf 1450033)) (node (lf 186922681647124) (lf 6051207670890045292552) (lf 186922681647124) (lf 186922681647124)) (node (lf 3293511) (lf 7674737338654227218470) (lf 3293511) (lf 3293511))) (node (node (lf 85232590957989897477251082) (lf 8855301932278463594524) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362526773) (lf 1080963973643829302) (lf 4362526773) (lf 4362526773)) (node (lf 13208400242012120989734) (lf 5903624713299868942348) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3219847)) (node (node (lf 11476967587) (lf 7084387486198430908456) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 105559559405632) (lf 5033730115) (lf 5033730115)) (node (lf 1974385) (lf 7453223277486374420500) (lf 1974385) (lf 1974385)) (lf 819754091852234763))) (node (node (node (lf 79791760605864921497911300) (lf 128652189450312) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532266470469812234) (lf 8633941012189639344172) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6376005711) (lf 1053968763756265556) (lf 6376005711) (lf 6376005711)) (node (lf 3195173) (lf 7674638256163890004000) (lf 3195173) (lf 3195173))) (node (node (lf 10134659219) (lf 131948912345095) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 8855355988668131672116) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967070931) (lf 7231844327605877866504) (lf 14967070931) (lf 14967070931)) (node (lf 3473749) (lf 7305793455477668479024) (lf 3473749) (lf 3473749))) (node (node (lf 1279039888305635340) (lf 981870486714236956) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911276715) (lf 1080963973643943990) (lf 105015911276715) (lf 105015911276715)) (node (lf 1925227) (lf 7231799293808627335180) (lf 1925227) (lf 1925227)) (lf 85771235803164)) (node (node (lf 88253503491431971867082756) (lf 8855301938875533361192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042021443) (lf 1035933474257371200) (lf 55531042021443) (lf 55531042021443)) (node (lf 7986798679) (lf 6493974572352735019030) (lf 7986798679) (lf 7986798679)) (lf 98965107015732)))) (node (node (node (node (lf 1335429) (lf 100064618610742) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 1053934678895657000) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821735768226848774) (lf 6711574600) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 3227913) (lf 8191147084731138834454) (lf 3227913) (lf 3227913))) (node (node (lf 81000834017453136196747268) (lf 9328836692) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390292621) (lf 1080958476085919788) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412365) (lf 131948912345184) (lf 53331750412365) (lf 53331750412365)) (node (lf 3309873) (lf 7453250307880231714852) (lf 3309873) (lf 3309873))) (node (node (lf 47832446984211) (lf 8855193845887406506012) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282388627) (lf 1053941275965521972) (lf 12282388627) (lf 12282388627)) (node (lf 12913153249393756454942) (lf 6494019600652427411464) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3490145) (lf 8191291226307494019142) (lf 3490145) (lf 3490145))) (node (node (lf 6375858207) (lf 774711500656181288) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405471) (lf 102261024423994) (lf 106115691405471) (lf 106115691405471)) (node (lf 827469) (lf 7231871351402665394188) (lf 827469) (lf 827469)) (lf 92368305569832))) (node (node (node (lf 4630585349) (lf 1080966174210916410) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 1080956277062631464) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 126450683117640) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3522835) (lf 7453223280784909303834) (lf 3522835) (lf 3522835))) (node (node (lf 647199) (lf 119852807929867) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 837768493180338228) (lf 7449468967) (lf 7449468967)) (node (lf 131955422773452) (lf 7305541231908302716936) (lf 131955422773452) (lf 131955422773452)) (node (lf 3309887) (lf 7010555472807673069606) (lf 3309887) (lf 3309887))) (node (node (lf 10805747849) (lf 8486322014807327686684) (lf 10805747849) (lf 10805747849)) (node (lf 3691307031) (lf 864791190456238134) (lf 3691307031) (lf 3691307031)) (node (lf 15772442819) (lf 8191237149027105013768) (lf 15772442819) (lf 15772442819)) (lf 3457393)) (node (node (lf 10625756950164884652048) (lf 8633886966795087544360) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4362592289) (lf 981890277923422272) (lf 4362592289) (lf 4362592289)) (node (lf 132507192090799) (lf 7674755338759085572108) (lf 132507192090799) (lf 132507192090799)) (lf 94562832187403))) (node (node (node (lf 13221798021) (lf 112159514787912) (lf 13221798021) (lf 13221798021)) (node (lf 97318121808009) (lf 819749695819005996) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724082885) (lf 8855491109851092566092) (lf 114912724082885) (lf 114912724082885)) (node (lf 3326235) (lf 7453223284083444187168) (lf 3326235) (lf 3326235))) (node (node (lf 5435957261) (lf 1053962168901124186) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446953) (lf 98961818452020) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232641470487) (lf 7305586267904576503816) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162443) (lf 8191291208715307974694) (lf 3162443) (lf 3162443))) (node (node (lf 120409073868947) (lf 85768618442780) (lf 120409073868947) (lf 120409073868947)) (node (lf 1405158271735988264) (lf 8855355989767643299894) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 16040911047) (lf 6493920523659648335884) (lf 16040911047) (lf 16040911047)) (lf 756690508633669660)) (node (node (lf 12013854883) (lf 837761896379007016) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 1080969471202066496) (lf 13624713411) (lf 13624713411)) (node (lf 16175194289) (lf 7453277320681902964756) (lf 16175194289) (lf 16175194289)) (lf 864790088797028363))) (node (node (node (lf 1138699) (lf 112155823800331) (lf 1138699) (lf 1138699)) (node (lf 102815948431523) (lf 94564711465004) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 119853479051350) (lf 7449731147) (lf 7449731147)) (node (lf 3162407) (lf 7453367399271520305184) (lf 3162407) (lf 3162407))) (node (node (lf 12013723795) (lf 1080990363466727526) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607913) (lf 98962758074420) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698569883) (lf 6125057697579801018376) (lf 14698569883) (lf 14698569883)) (node (lf 3408215) (lf 7674737344151785357360) (lf 3408215) (lf 3408215))) (node (node (lf 10537361557) (lf 981870487385358364) (lf 10537361557) (lf 10537361557)) (node (lf 104466155454634) (lf 1035927976699232310) (lf 104466155454634) (lf 104466155454634)) (node (lf 131407411962059) (lf 6125012663782550487052) (lf 131407411962059) (lf 131407411962059)) (lf 1035913683047514123)) (node (node (lf 99517413499043) (lf 981877083783888936) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042086981) (lf 1053947873035321408) (lf 55531042086981) (lf 55531042086981)) (node (lf 1949918) (lf 8191075027137100775446) (lf 1949918) (lf 1949918)) (lf 1053941277911760948))))) (node (node (node (node (node (lf 548869) (lf 864791193073483830) (lf 548869) (lf 548869)) (node (lf 810742502202319010) (lf 918826688598081576) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 13691822212) (lf 112155823800392) (lf 13691822212) (lf 13691822212)) (node (lf 3187075) (lf 7674584207470803320854) (lf 3187075) (lf 3187075))) (node (node (lf 1155211) (lf 112159514951756) (lf 1155211) (lf 1155211)) (node (lf 8633913991695749628042) (lf 8855355984270085161004) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448519) (lf 128649974808662) (lf 14027448519) (lf 14027448519)) (node (lf 3326247) (lf 8191264183819008819232) (lf 3326247) (lf 3326247))) (node (node (lf 1220629) (lf 6715371533333206204444) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 98962489655348) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 7453223270889304653832) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391835) (lf 7453367415764194721854) (lf 3391835) (lf 3391835))) (node (node (lf 720662262378037388) (lf 1035913683048103964) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564735) (lf 8855473083357955145782) (lf 1564735) (lf 1564735)) (node (lf 130857656139946) (lf 7674539165976971395084) (lf 130857656139946) (lf 130857656139946)) (lf 810740300963545128))) (node (node (node (lf 1204363) (lf 1053942377423388726) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 1035920280117755944) (lf 127005338443943) (lf 127005338443943)) (node (lf 126457663250566) (lf 6711590984) (lf 126457663250566) (lf 126457663250566)) (node (lf 3195149) (lf 7674728322658879438870) (lf 3195149) (lf 3195149))) (node (node (lf 918820095354028164) (lf 9328918612) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 95119165653132) (lf 819754093865517108) (lf 95119165653132) (lf 95119165653132)) (node (lf 62127843418185) (lf 1080992560946430052) (lf 62127843418185) (lf 62127843418185)) (node (lf 3277113) (lf 7453367401470543560740) (lf 3277113) (lf 3277113))) (node (node (lf 84023517546408279781031942) (lf 810733701544968220) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187621) (lf 8634112153373526245428) (lf 3557187621) (lf 3557187621)) (node (lf 193520556818512) (lf 7305703361494888349704) (lf 193520556818512) (lf 193520556818512)) (lf 3506533)) (node (node (lf 10671579287) (lf 8633850937998068514856) (lf 10671579287) (lf 10671579287)) (node (lf 12953575599) (lf 102261024522298) (lf 12953575599) (lf 12953575599)) (node (lf 62129856929871) (lf 7305676342096147333132) (lf 62129856929871) (lf 62129856929871)) (lf 1035920282600914984))) (node (node (node (lf 4630683653) (lf 105562176667712) (lf 4630683653) (lf 4630683653)) (node (lf 2751782921) (lf 8855473075661373751336) (lf 2751782921) (lf 2751782921)) (node (lf 129207314768067) (lf 112156897607756) (lf 129207314768067) (lf 129207314768067)) (node (lf 3162391) (lf 7453277323980437848090) (lf 3162391) (lf 3162391))) (node (node (lf 1695883) (lf 9060515926) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 864790089333997620) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 6051198663690790535176) (lf 6107603027) (lf 6107603027)) (node (lf 3522881) (lf 8191147093527231856678) (lf 3522881) (lf 3522881))) (node (node (lf 1269787) (lf 864776895194464284) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 100061195862070) (lf 100617327796375) (lf 100617327796375)) (node (lf 61029808365607) (lf 7674755336560062316552) (lf 61029808365607) (lf 61029808365607)) (lf 3424627)) (node (node (lf 12953329821) (lf 819747496929968168) (lf 12953329821) (lf 12953329821)) (node (lf 106115624206496) (lf 1080969471201968192) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040943847) (lf 7453178241490100633620) (lf 16040943847) (lf 16040943847)) (lf 94567060389932))) (node (node (node (lf 1122439) (lf 119852807815179) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 837764093523214380) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 1080983764853276756) (lf 114912724033677) (lf 114912724033677)) (node (lf 3522845) (lf 7674593220167616217120) (lf 3522845) (lf 3522845))) (node (node (lf 5436088337) (lf 126452897726560) (lf 5436088337) (lf 5436088337)) (node (lf 91882494649641645491191824) (lf 1053941275965325364) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12618104419007622332438) (lf 6051225685288554807304) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178833) (lf 7674728333653995716650) (lf 3178833) (lf 3178833))) (node (node (lf 8043618172539877081226) (lf 918820091662532636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576115755) (lf 1035927976699134006) (lf 34638576115755) (lf 34638576115755)) (node (lf 131407143297191) (lf 7674512144379207122956) (lf 131407143297191) (lf 131407143297191)) (lf 837755296490422283)) (node (node (lf 1351717) (lf 864783493069537320) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 1053947873035206720) (lf 15235342531) (lf 15235342531)) (node (lf 811059) (lf 7453376399873705295892) (lf 811059) (lf 811059)) (lf 98961684070411)))) (node (node (node (node (lf 286739) (lf 918834388602028086) (lf 286739) (lf 286739)) (node (lf 810742502202318980) (lf 8486421100596199784488) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 47834058006599) (lf 112156897542216) (lf 47834058006599) (lf 47834058006599)) (node (lf 3252619) (lf 7674593214670058078230) (lf 3252619) (lf 3252619))) (node (node (lf 1155085) (lf 1053954470104891403) (lf 1155085) (lf 1155085)) (node (lf 3288703019) (lf 1080958476085805100) (lf 3288703019) (lf 3288703019)) (node (lf 14966972619) (lf 119853479100506) (lf 14966972619) (lf 14966972619)) (node (lf 3260715) (lf 7305658340891777351716) (lf 3260715) (lf 3260715))) (node (node (lf 10182981059645083369476) (lf 756690504942682140) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959840787) (lf 1080962874132316212) (lf 3959840787) (lf 3959840787)) (node (lf 1679517) (lf 6494001586253917896712) (lf 1679517) (lf 1679517)) (node (lf 3162463) (lf 7674755366246876266558) (lf 3162463) (lf 3162463))) (node (node (lf 4228128799) (lf 8855491083462813499420) (lf 4228128799) (lf 4228128799)) (node (lf 96111964126363120197550110) (lf 864793388808405050) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 925803) (lf 7453205258689818394636) (lf 925803) (lf 925803)) (lf 864783491727163403))) (node (node (node (lf 1597587) (lf 918836583665713163) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 981877084455125032) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 119853479051336) (lf 44535120453641) (lf 44535120453641)) (node (lf 3326221) (lf 8191264178321450680342) (lf 3326221) (lf 3326221))) (node (node (lf 253969) (lf 126452897726548) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 819754094939258932) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 5682227753418909384712) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3440955) (lf 8781541981979301953572) (lf 3440955) (lf 3440955))) (node (node (lf 819742003734659206) (lf 6863008536317934354460) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12148162724) (lf 837769591886659638) (lf 12148162724) (lf 12148162724)) (node (lf 6913040483) (lf 7231979435594699227144) (lf 6913040483) (lf 6913040483)) (lf 3162479)) (node (node (lf 14966579351) (lf 7527082322370501181480) (lf 14966579351) (lf 14966579351)) (node (lf 12819325103) (lf 102261293056058) (lf 12819325103) (lf 12819325103)) (node (lf 110620845065368920025317422) (lf 7453277316283856453644) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1080956277062172683))) (node (node (node (lf 11074084997) (lf 105562176782400) (lf 11074084997) (lf 11074084997)) (node (lf 3288670217) (lf 810742496698466348) (lf 3288670217) (lf 3288670217)) (node (lf 8634058123378647646346) (lf 981896875664425036) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3293463) (lf 7453376403172240179226) (lf 3293463) (lf 3293463))) (node (node (lf 1433759) (lf 119853210615819) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 864790090944610356) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 7674512142180183867400) (lf 14698569875) (lf 14698569875)) (node (lf 3211591) (lf 7453367402570055188518) (lf 3211591) (lf 3211591))) (node (node (lf 50031738740763) (lf 864776897073512476) (lf 50031738740763) (lf 50031738740763)) (node (lf 100617260679318) (lf 100062269603894) (lf 100617260679318) (lf 100617260679318)) (node (lf 13208400242012121219142) (lf 8781587002582412951560) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3252619)) (node (node (lf 2885984291) (lf 8486322021404397453352) (lf 2885984291) (lf 2885984291)) (node (lf 12953452704) (lf 8855355995265201438784) (lf 12953452704) (lf 12953452704)) (node (lf 16040911055) (lf 7453205263087864905748) (lf 16040911055) (lf 16040911055)) (lf 94567328907308))) (node (node (node (lf 40134926016521) (lf 9060515912) (lf 40134926016521) (lf 40134926016521)) (node (lf 90067113590792198824411146) (lf 864785692227010604) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 126450683117652) (lf 1695823) (lf 1695823)) (node (lf 3277089) (lf 8191120068630932701216) (lf 3277089) (lf 3277089))) (node (node (lf 1812111379) (lf 126450683117579) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 918833286741590068) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558297154224275530) (lf 7674539163777948139528) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375445) (lf 8191264189316566958122) (lf 3375445) (lf 3375445))) (node (node (lf 15944730714125) (lf 85768350105628) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629402) (lf 100062001283126) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1892521) (lf 6051207673089068548108) (lf 1892521) (lf 1892521)) (lf 918820090991050763)) (node (node (lf 55528894308389) (lf 864783494143279144) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 8634058116775067467840) (lf 1613893) (lf 1613893)) (node (lf 1859763) (lf 7010456384819777716246) (lf 1859763) (lf 1859763)) (lf 981883680853491723)))) (node (node (node (node (lf 1106053) (lf 100064886947894) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 92365419872296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687948871) (lf 5772050504) (lf 56630687948871) (lf 56630687948871)) (node (lf 3383707) (lf 7010555464011580047382) (lf 3383707) (lf 3383707))) (node (node (lf 80999653353768227677749252) (lf 1080976070084001868) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1080958476085887020) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 8855473103149164445786) (lf 16040845519) (lf 16040845519)) (node (lf 3211569) (lf 8781397866791225835556) (lf 3211569) (lf 3211569))) (node (node (lf 12147925125) (lf 756690506016423964) (lf 12147925125) (lf 12147925125)) (node (lf 12148170899) (lf 8855419039062914973748) (lf 12148170899) (lf 12148170899)) (node (lf 53332690034767) (lf 7674593206973476683784) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375457) (lf 7674755369545411149892) (lf 3375457) (lf 3375457))) (node (node (lf 6375596059) (lf 774711499716657192) (lf 6375596059) (lf 6375596059)) (node (lf 11732412989545260630046) (lf 918836583665827898) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 925797) (lf 7231862344203410636812) (lf 925797) (lf 925797)) (lf 92368037117992))) (node (node (node (lf 872488965) (lf 102261292744715) (lf 872488965) (lf 872488965)) (node (lf 8486322024707362447494) (lf 92365688406056) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1663051) (lf 126450683084872) (lf 1663051) (lf 1663051)) (node (lf 3260687) (lf 7305631313796454940698) (lf 3260687) (lf 3260687))) (node (node (lf 385035) (lf 131948912214027) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 837768491569725492) (lf 4228243499) (lf 4228243499)) (node (lf 132505178595533) (lf 6272523563778688778248) (lf 132505178595533) (lf 132505178595533)) (node (lf 3211583) (lf 8781587017975575740452) (lf 3211583) (lf 3211583))) (node (node (lf 10805764233) (lf 819740899860201500) (lf 10805764233) (lf 10805764233)) (node (lf 1499191) (lf 864791189650931766) (lf 1499191) (lf 1499191)) (node (lf 15772475619) (lf 7305793433487435923464) (lf 15772475619) (lf 15772475619)) (lf 3309935)) (node (node (lf 53328528777233) (lf 810740298346299432) (lf 53328528777233) (lf 53328528777233)) (node (lf 7084410014100092207262) (lf 918839882200711232) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 132507192090855) (lf 7674728317161321299980) (lf 132507192090855) (lf 132507192090855)) (lf 837764098019508268))) (node (node (node (lf 13221601413) (lf 1035933474257109003) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824393) (lf 8855247897879028072492) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921869) (lf 1053954470105088076) (lf 44535388921869) (lf 44535388921869)) (node (lf 3244315) (lf 8781559990880253329434) (lf 3244315) (lf 3244315))) (node (node (lf 1140957193) (lf 119856096378970) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605737) (lf 8855301945472603127860) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531270608053633044) (lf 6272568599774962565128) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3342663) (lf 7674755353052736733222) (lf 3342663) (lf 3342663))) (node (node (lf 85232590957989897410068490) (lf 918820090991411228) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3691421737) (lf 918834385179476022) (lf 3691421737) (lf 3691421737)) (node (lf 16040911075) (lf 6051198665889813790732) (lf 16040911075) (lf 16040911075)) (lf 3416479)) (node (node (lf 12013838499) (lf 837761894499958824) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 105559827841088) (lf 5033746499) (lf 5033746499)) (node (lf 62129856716849) (lf 7453232284685629177876) (lf 62129856716849) (lf 62129856716849)) (lf 819754097556504628))) (node (node (node (lf 9740205152082650513412) (lf 131950455947336) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 90068884532267569981440010) (lf 8855301941074556616748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 1080990361923141716) (lf 7449747535) (lf 7449747535)) (node (lf 3227941) (lf 8191147090228696973344) (lf 3227941) (lf 3227941))) (node (node (lf 10403094675) (lf 131950455947364) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766697) (lf 98961818550324) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967070923) (lf 7305631303900850290696) (lf 14967070923) (lf 14967070923)) (node (lf 3490133) (lf 7453367408067613327408) (lf 3490133) (lf 3490133))) (node (node (lf 1279038238836817932) (lf 85768350122012) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911276699) (lf 981884781036519478) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181262891) (lf 7453160222693544607756) (lf 7181262891) (lf 7181262891)) (lf 981870486713761803)) (node (node (lf 88255274378863047984037892) (lf 918826688061177896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 1053947873035288640) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798647) (lf 7010483406417541988374) (lf 7986798647) (lf 7986798647)) (lf 98962757812235)))) (node (node (node (node (lf 1597573) (lf 100062001020939) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1080956277062533160) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 126450682986568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3260681) (lf 7453340372176197894166) (lf 3260681) (lf 3260681))) (node (node (lf 95118293049477) (lf 119855827861588) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 8855473077860397006892) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434573) (lf 1053968763756265568) (lf 62127843434573) (lf 62127843434573)) (node (lf 3522869) (lf 7305703376888051138596) (lf 3522869) (lf 3522869))) (node (node (lf 47832447049751) (lf 774704902646890524) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824099) (lf 1080962874132398132) (lf 12550824099) (lf 12550824099)) (node (lf 14967070927) (lf 7231889363602151653384) (lf 14967070927) (lf 14967070927)) (node (lf 3514795) (lf 8781587036667273412678) (lf 3514795) (lf 3514795))) (node (node (lf 10805829787) (lf 8043555127638289121320) (lf 10805829787) (lf 10805829787)) (node (lf 12953575611) (lf 102261292859450) (lf 12953575611) (lf 12953575611)) (node (lf 827437) (lf 7305658327697637818380) (lf 827437) (lf 827437)) (lf 92368037216296))) (node (node (node (lf 1409392645) (lf 1080966174479351866) (lf 1409392645) (lf 1409392645)) (node (lf 2751782949) (lf 1035920280117870632) (lf 2751782949) (lf 2751782949)) (node (lf 129206509478091) (lf 128649974808648) (lf 129206509478091) (lf 129206509478091)) (node (lf 3178773) (lf 7010510430214329516058) (lf 3178773) (lf 3178773))) (node (node (lf 647215) (lf 119856096297046) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 837768493448773684) (lf 7449600047) (lf 7449600047)) (node (lf 16107839694) (lf 7453115184498247565320) (lf 16107839694) (lf 16107839694)) (node (lf 3326271) (lf 7231916401692590342182) (lf 3326271) (lf 3326271))) (node (node (lf 1319061) (lf 8855256896282189807644) (lf 1319061) (lf 1319061)) (node (lf 7986405415) (lf 864791190724673590) (lf 7986405415) (lf 7986405415)) (node (lf 15772442787) (lf 8781532959386884407304) (lf 15772442787) (lf 15772442787)) (lf 3482023)) (node (node (lf 10625756967207516225552) (lf 8855247895680004816936) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356162593) (lf 105559559307328) (lf 35738356162593) (lf 35738356162593)) (node (lf 16175194343) (lf 8781559983183671934988) (lf 16175194343) (lf 16175194343)) (lf 918828891312324652))) (node (node (node (lf 73735) (lf 9060384840) (lf 73735) (lf 73735)) (node (lf 11879653541) (lf 819749696892747820) (lf 11879653541) (lf 11879653541)) (node (lf 14027432139) (lf 6711590996) (lf 14027432139) (lf 14027432139)) (node (lf 3375389) (lf 6272640670563140157472) (lf 3375389) (lf 3375389))) (node (node (lf 2214731785) (lf 1080983766396960858) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446929) (lf 981883680853655604) (lf 62126769446929) (lf 62126769446929)) (node (lf 65427317907527) (lf 7453160220494521352200) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195211) (lf 7305703380186586021930) (lf 3195211) (lf 3195211))) (node (node (lf 6862900449933387776138) (lf 1035913683047874588) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 171527438237736) (lf 100061330178102) (lf 171527438237736) (lf 171527438237736)) (node (lf 16040911015) (lf 7010429357724455305228) (lf 16040911015) (lf 16040911015)) (lf 774704907143184412)) (node (node (lf 15235080355) (lf 8633913988392851816488) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 981890277923536960) (lf 14161584323) (lf 14161584323)) (node (lf 132507191877809) (lf 7453340371076686266388) (lf 132507191877809) (lf 132507191877809)) (lf 98965106786356))) (node (node (node (lf 106507) (lf 112159514869836) (lf 106507) (lf 106507)) (node (lf 129205167038635) (lf 1053936877918814252) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989319) (lf 1080983764853276758) (lf 6375989319) (lf 6375989319)) (node (lf 3211559) (lf 7674728328156437577760) (lf 3211559) (lf 3211559))) (node (node (lf 14161207443) (lf 1080990361923141643) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544936) (lf 1035926877187506228) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698504347) (lf 6272631650169745866760) (lf 14698504347) (lf 14698504347)) (node (lf 3424599) (lf 7674755358550294872112) (lf 3424599) (lf 3424599))) (node (node (lf 10537361549) (lf 8486484144393913319452) (lf 10537361549) (lf 10537361549)) (node (lf 104466155454618) (lf 1080963973644025910) (lf 104466155454618) (lf 104466155454618)) (node (lf 131407411962027) (lf 6272586616372495335436) (lf 131407411962027) (lf 131407411962027)) (lf 1053928084040663068)) (node (node (lf 99517413531813) (lf 92365419773992) (lf 99517413531813) (lf 99517413531813)) (node (lf 13691822274) (lf 1080969471202197568) (lf 13691822274) (lf 13691822274)) (node (lf 1949886) (lf 6272631657866327261206) (lf 1949886) (lf 1949886)) (lf 1053941278180196404))))))
set_option maxRecDepth 524288 in
private def p31643 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34a2860c3bb077a39ca85fc3390676383285ec1991f811b9636086e4a1771d4c32950b9867a090c4e050b781da048285ac02f003610127a1c04f1e8542ce0d080d4a163125c84750af83a60822856c5e104ae0b0c1e58304a043408413b4f2d81163cb2855c4930ad142a60748475018118de31b80c0a09f018c82750a78046007403d50a5890e0352851c48901a901ee131807aa13f17842b9463580be030402f86310c6a1d4c3a786190c9601c484f8120a143175c258509f84760cdc118509d8d9a1862819c06b2065426e81e81bea0e70f5c839509780be425a84cc00500e1425e1238071000a085a7f4cfe90181425615a8fb68dbf1d5436f509381160b0406a444d811a1132848c24700be030431887530c3201d40028fb89fd703047f5812288a30234228508f80d60b0c06a5087832a0204843508d86723eda845c3b9072942261a08fc0a10f03c41a09014a10b0a24104508384ee003c0a85081806e026a83ec47100be0f5c83e507f80be41f6217841aa0f341e4060507b8dce12c283cc635202e01d2817c05f0076073c81782768c7718ec06050778a4a147283ac05f024541ce2bc843ca0e3405c375506f877a0e4a836c28b05c141ae1478270a0d318c40604fb99f7208623a2c7570e8a17aa833c5e10609419602f8241007601c2831c369071d418680b8698a0bf0f6c210505d81be09141578fc0a0b70efc17450598312033c2d983950baa415e1dc83049f83017c7fd87130d0a085c00780051f813fee02f86210c9e3fea7f4cfe904391aee39a86baa0ab0a7c829c5e10601414614482fea09f03c40c9808306d20d040a89043209b3fbc32b4fcf802a03047e78608a0971c4c34850498416411e0ea82a48daf1b0436b46338c66030280cd0190375411680b8628a08703c4090426f86d209ba820c4c90a2a13c27d5c06b1f5540fe041826e8d5b1d5c356503d9fde19b281dc7350d1d40e604b90378d221c4c3165035853e0bfa819c561084d40c6043829f200d40be34880150e261842816c2c304613eae1618faa8e0f1d5c383502b9fde1a3231cc63901811bc63ab86f09ecb0c2c1b746ab8d123d9417046178c2e1aaa814c6b30d921c34278502789160352812c32903e93ebe0618faea04709c4810c0c11f9e1a2a80fc7530d1140760e8854b043d406e3a78680a03319b480bc74f0c39403603182452019405603080c11fd6049a809c69505d140463ac86aaa01f1a2c7fa82e4a01b00e4038500b8eaa189a804cfb305c9401e02a80a49fff020c03181d11ffe09c433f90058eaa1a2a7f4cfe90d013f8e0318ffe8c27021c02580a48c0f19f434286070c26186436a8fe2a00718d40604fe39fc601d2368c74f0da1400633e8fff83a208627fec3d709c2107a7fdc071000604827fcc04f1e813fde04b82e10c4e3fd63aa86969fe7023424280d49fe33fac0604fe79fce03027f7c74f0c953fb607283c11f693fae3258fe98e9e18d27f3c6371fcb3d74090469d8c261a727f1c00708353f8604381811f5d3f7e3a986468c1701843054fdd80c200ec06f8fb180e203047d886189fb71cd432c4fd9877206ea7decfbd0cf93f5e0c981209fab0f041704fd38ea619f27e8c7550ca91b363a986cc9f9f1d543194fcd8cd206f27e5c083055a0f040728fc49f93018c12183c1042e06ec33e87530cd13f1e2378fc58376183e0608fb10cd1058e04481628c1703c406086310c6618d4303860b0c1e19a432a864b037a054c28a81229f87193439a86829f8304840388fbf8c8e3ef63a986188c831d54320420f8116083a7a8c08d1ea13eee30986849f731a1406086130c71083e1658284840f081c00e820e82cf02240b34fb783a2085a0b3c0fb02cd3ed61708fb381821a547d8c7530c613ebe02980a49f5b01ac1678fab83a608c239ec06b059e074c11946158c2a1cf27d4c0511e693e9e04481669f4b16fc2ff41df83ba077c2f94fa3829605ca7d0c1151f353e7e2b882fe9f3b17d420984e29f370c441984f9986b62942361cf550065185e30b86c29f2f14a4262871b1f2b1bcc26a4f93822a3e4618983309f1f149c7c6c6f10eae1c627c5c4c709a93e2626284d48e8f1d1c2f54f878cc61bce3a886f28e0b1c143ac865e9f0b1bbc7c1c7590e093e0627885eb0e121d443a34f7f89c63df637786fb8eb21bea7bdc37f07020c7c1414f779eee17ca7bcc2f501a93dde016802f0a813dd60f182cd05053dce16582809ee30b241414f6f898a134a7b6c01b005e10027b5c1d703aa0e0a7b4c37f0706022c0ea82cb05053cf61f18f3c9ecf023424683e308a13d963a986949ec7124c0d785229ec30ac417383930d2a1ad63a986b49ebf1b4c7aec7350c993d6e21185590be53d66189832e9eaf031c06680329eab075c0ec85f29ea701b424684209ea3123c2284f4f892e035207cc0f909a13d360d285229e9700bc1ef83e102320cb42f9470f8ea61c3a7a4c489097d3d1e1828f45819e07227a1c06704ba01ea7a0c06704c201ea79fc11103fa00ca79ec08d091a1122798c08d07ba3cc279dc4871e7301b41ed84229e6f121c25f4f3580ce01ea799c067090e108a798c45d090a1122797c48708413cb616682849e57076c14047238eae1c8a794c10302c13c9e186838906d93c960ed82c904713c8e28a84c909dd3c8625284130865) (ReplayFast.packedGroup 6 0x5820afc08902bd05960448164884b01b4212442780da109a210c06d08411a161f18f528c6301ac792461d85a6409a060c64701823b247798e491dc60abc04081d10c3a39e407286311b660a3412183c10ca518c6779861d1cf2392477186311a66127c09a8dde8ca71aac138449f81ca074404082af093d18c60438ef30c3a39e40728e4903163b8c0e88081055e012c0998ddf078205ac0dd866f0e6a1a3c13882890c26143c054461d9c9204c46ef8ee303a2020477982af026e34cc070849fa01a18643a9868920d50306323868b0ca63edc15880c1093e39046768d851c8a38e4122807f051a07441388f112131127e0ca849f00c618746908da91cda03841228037077e05b4313d01900e1187604082b106d2074413b861d048a423230ec2b119f2436465f449f81020ac475c8d151cca36841b480e102da00dc14686848183417c7228da90262376c0b78eb91a4209140708063032a020401c82b1201a186430d861d0ea61d543a786310c4e1a640608099093e4324174449f88a611bc2ea849f09763bb282fc1310562020c82f8dc71c8233b46c281d1051a09c4346874f0c3a410a82fc08302620ac40ca836921c6074413b868d0e9e417a872cccd02de32fa871c0831b42375c14680ef02de09cc32c81508ca71a2c3298fb79c8e3b0c340cee101020da415d81d10d0119f604080ef02d60542329c68b0c8e194c7228eb91a42065433e8e6d077e3edc870c1351bb5437629e8032a1a3119c25d4fb781c205ac80c900c8cfb3ae412280e100c60ac404381312192376c19c900d0c3218743a9874f0cfa1a6410b82e1039a0a2474e805503060292329c2b10d16191c32990d121ba33b471c8245077e0ce47db90df8cfa1d4c3508360a1bb074404182b106d21a0613b868d0e9e1a02868c2b11a2a390473280e1032a0da41df9063026a375a831c16b2071194e04182b10d16191c32981d10262417c3a7868d04ee0da46768dc720863ef47db505f85621a063408fb780c60ce48618fb6a0870384806465381060ac434586471a2a390402f80e1032a0da40988dd7049e00e407780710c321d4c329868902a205a4803468b8c8e410c7238ec31dc20aec04081d106d209dc34587550d6e065409b83392182418a821c64720be410c09b90d0a1b704cc0c350d19cda0efc0728e45032a0ac41e38339048627040998ddb02d63f240e682611d39410e158808303a204dc86890431b0a38e414682710d161d5434b82432131436606d828d02da1a4286ad0d502da05ac6b250d59b1e05bc6e7469181060da413b86910e2618b481d8003012d42661589098a1a3074403182b1208638e40c780e5077e0ce486a50cf8d021d3c862504383a2020c03182b106d209dc346874f0d020ce4821508d8d1a1d3c34080630562423284cc0e5077e0b82841c33921a140ee041819506d240ec0a8505f85623ae47208083032a0da409b8e6501ca3f946d0828d02da09cc34887130c5a196c86c4fe5877e03941b4819505623f94144861302d240e632a81ba9feb149476c4655810619bc33587350eaa1a3c32a90829fcb0ac41b480e5077e065404182730d161d543358133037605ac6eb4f119fea1a2a342d03904e5191e78886471d923bcc7718e1f1c9203c40c982af00c60cf41218fb71fca1a0a323c6471c8e3b0c7708e19010206541b482bb03a20d0413b868b0eaa1adc1cb46478d0a426482f8646a07b0654800903d0375417e158808303a2433c82f8df0a1b3025c0018150a19f0744041806305620d0486c834103a2020c03182b106d2433c13b50d99b0a0a3413890cfa19e1a3284cc2b11d7239047068da1010606541b480f1051a09cc34887130cb605440b6816f1cca04f46eb46858c961a14323ce451c260d0480086470ea61a84864824306c11a1615890991be206641a0868521b2039471c50d9868206640e8806305621a1471c83bf21ab4314867c74f0d02410a862c0830cda1a340dd827102d20a24309468583a2020c03182431f6e1a1434087130e9e193c346812104e203b414490bd9fc2371a84cc1d101060ac482fc36904ee1a343a7868100c60ac485f904384863eda800c19500c60d04821464b9c82383403081951d720da4158900102d2401c325868ca00338340788061032a0da404181510cae192e3a7864b217e410a788d099219e3922259c0e100e200f47838079010e0a24054845308ce3c3c259842f1e223c2c036849320bd10a6031905f085218642a28753200142a6018820ca0bf01c401e905f1e0d12ce85484750a4a18c43a986690dce06fc16d84b2884700840178422a13342f47618eb91a2a390470690bf0c99401e041808704ee09cc0e78289200e3a42326c19501c2017c1b480830562410c323864d0c961d4c39a874f0c32426434786b904e60b5c831509980be020c7fd87130d22426413b50bda17e0aec8628ced1c8e37c407082452179431615d80630102065486a836903a209dc346868b0e9e1d5434086b71f6e431483150d5a1aa3b8286bc06d0851435615d81951c2634847e0c2451f81434e7f786b8a07709dc32cd03b0cb11af638986bc9f8303847e050d18576018c0ca9063218e3eda861c2432185433e7648ef31a66387c15780e1048a43360c990cb867a3f02864c3bb1dc1431e340874f0d7143161dd90c3848e)) (q (ReplayFast.packedGroup 6 0xb84834c28920c7184c82fc50f01514076041828b039e194a04dd01d1b420a3406d809b20b204f46eb816f01de00fc04b86290c863fbc09b8e0d20bb3dc41ab810a8137368406d828d055a026c6eb816f007e3fdc04b8629202e41740388d14a0bb36846eb803f01b605bc04b86291fde190c07781370216416e70683551ee1026e6d080db051a0ab409e8d15006e01c430d862120161a7404d859905c941661278d14a0770f841ef85f2a0670ee40e382e105120292817c0711f7e3dc280ec1431a2a093c0a18d150182406480e902d827e375a80ece9101c200e403881830c421a7402a81a3055a029414482e10772072280cc0e1055a00ec14581cf1f9309c43468ef3a02e01c239fc5b11db5192e156828b093f011414cc1cf065209c40fa86770d190306060864b093e0a647798e471dc236bc0e8873f1ce605b406c8691852a1a4239fcef303a2191c6ee82b706d20cdc13b868d2036085c09e90c28c8f05bc7ff4299893e192c06083370e7e191c7718da91cda39140b681951f9205b41df824301b60abc00282989f930abc7e4473f8c96090c060864b0c8e391424f8351026e3b8c6d483511a42432439f816f0262376a39fc03701b60abc14cc2991fed191e32582af093e030419b81d10c8e3614146873f04e1191e0e882af0c8e1cfe346901b0486085a340d01b1ee5191e13b827106d20a346d9449f8c96191c24f8ef30d02391a24fc6470c96030419b849f1c8a3b8c69090191cda0efc39f8fb79f6e438470950199dc60654157833706a204c48648ddb20863ff630c86b507291936144820489670ba42cd82e0893f192c157864701820cdc04181d10c9a3ff46998e491cf209140c5849f1ee6377c33f8fbb200a1884138805309653ff60e882af066e3ff41228cf919da0efc1b48fd704ee401435b4ffd83a20abc19b8f730cfe1a0c80286bb04ee0da471c83bf031e0e52326c1d1055e0cdc3268d33048a3dcc33f8fbb200a188413882891fc2410c6ef464d866e430c0e882af1ee619fc7dd90050c4209dc1388369051233b47f090431b8d191e32580c1066e19343238ef31c8e3b8415b8369032a074413b868f0d7643041c746478c9a192c06083370c8e3ff47368ee304860394722818b077e04cc6ed816b037619b435283609ffb0abc0e88ffd1c9238e41df818f01ca090c8678f729ffb090c7fe4fff81de1d527fec1d1055e3dcc33f900504ee09c41b482891cf2184c0c581691f911936060813706a1192e06083371c823b2475c8ec306d20adc3258da1051a09cc34786bb07763f5a325ce411d92065475c82b706d23b0c0608337010e192c68a80e10c9a383403490191cca0efc1c78fff0d721adc6eb86a5200a014c07a827704e6072c0e7828900663a447fe8325049e0d7280cce410c9a38340708195056e0da40988dd70776093c01c838f00e2405c35c4fe58d1e1aec1c7464b9c823b2475c8ec30c963f9409b8e648967017c259463580d618d2806c48320b13ffe0c590629f9303947e4460b832e182a329c2ad0ca51a4615b86909ffb007c8544ff780fe3fda7dcc0631f713fa60318fe89eb701b47ad4f4b80b63d2a7eec0df212d3cfe041902e8c0f01943034759831a3f723abc1171e7d1d5615b903a84df020c13747538562416a3a8c08520e51d3e15d90868e9b019480e474b88f63ff23a4c18d216d01ee036807a8e8f01b48524743831a41d239fc18d20b91ce6239907e8e6f01fc8404735856a3ffa03ac05f00e901c602f807080ef017c03b407380be01ca03cc05f00f105460408150842f018c10b409b80fe026a04ec07f013909d6041827484e3020c13841538102054a0abc08102ad106e032841a812f01fc04b4439810a10e220cc0650831107e032841e883b019420e41558102055210dc0630435087e031821e8433018c10c421d80c60872093c061024d048e0308122824b0184092412180c2048221dc0850875026603f809884ef020c13b443d810a10f2139c08304e51cbe3a887468dff1d4437f46618eae1982306c74f0c191a963a786a48cef1d3c33b46438e9e190a38fc75320d118163a986048dbb1d4c39746c98ea61b72079c6c901e51b1e36486c68d671b24359469f8d921a7a333c6c90ccd1c7638f871c8e171c7c38547038e3e1c0a37bc71f0ded199638f866487b31cfc1ec472d8e7e1cb236dc73f0db51c9639f87248c231d6430847298eb21ca2360c6c10e711c5636087148ddb1b0437647138e261cda354c7130d5119ee389867a8e231cd438846a78e6a1a9a337c7350cdd18263aa86088ceb1d5433a45eb8e9a17aa365c74b0bd518f63a485ea8c231d0c2f543d98d960f62079c63d01e5005630880148c1b183400a46098c120052302c6050029189e06f805f0c4d3f5e1b48195056e0e3a7dbc05f03160384122803902d6189a7bac2cb0b720e7c1434f7380c642527b8c0f100c23f5a33ec18b0cf93d4e24390329e8301ac8164f2f81163dd2795c08b1ee13ca60458f729e4b01747a046ab80da3cba224c08d089102a604380a8846301ac118444b811a112a227c08d089d08e60358238846b01ac11a423380d608ca11bc06b046d0a1e04582868503022c140428381160a0a142c08b05091a2e0458f2a825f01a409740a7810e029a052c087014902ae04380aa8d13022479441618112) (ReplayFast.packedGroup 6 0x184c6d44215813600541218e45055e085407086531a41085604d80151c8a406410a90331b51410e1ed8420a067090c690803700e2186c80582af219a384c0988ddb1ddf05bc774c0990b42025a10ac01501360abc7228243203234848668e1300d203040d180871dca40cc05e81971dde3d3c77881311bb600e482186190c363f4c36e8215043a15142a58ee90926435c01783e707ca04bc88bc3450be5085672280ef01020abc2da80630a8a08542a586091dd20f44879c49321ad0f661ec863c9e9f0b4c7a750eb8926109a772c08100c600d4029805500ae01c46ed8e9d1dca186c07781cd0652190433a8609021e0fd40fc5033810e0abc12190cd1c2601a40d1808100c604c46ed80ef2086186431090bb0e3e1a74237903301aa0b4c77884831dde43ac7a65019813600541218e45055e194e32990190326036a80cc13d1bb603bc80c8217039a43c67fc8e9ca0331a0c7ae812101b5194e19e80db826e384a00ac09b03a20abc80c828d04e21a3480d901701b6023c04180150486194c7b983c1067a38e46f8813121e604dc6765019813600546c290f1203141c683884aea1e3090c0e880e501060f043298289203a38f402a90f0a033026c00a82431b0a07441578e3920323f84144813104e237c4868c68d067a1a0280cc0151b0a38e404d8243222e33b480c8e3d00aa07441578dc72086186480f90d0a22f0a3c121804b03a20abc19e8f730cfe4014868d0d104e10a3e09b8df0802b026c00a8243078203940e88083051e194a88ace25210238a2889c053030a0292871d0e31ee544467f7910f867a3dc2839c29120e540de01b80d7206d4436185836ca1db17542b9441783a2018c03886191fbe3f4c38f86050e863f8c23783d1082e43b2885c45b0131026e720809b1d714426018820a9e770ad40e88063006a00f477b846701520a2413887350d1a40142a290170c663cec03c84111df5441e01c818b010242541dc9106a207440c239806d1df5441e07182b500c601c430c90f90e3e032c88150eba1d60722834c18520d141d61449074a20711d488181b11e0144162708126a20711bc23b910181aa0b4c781507b8e3e41ea87fc6b30bd5413628c8517024641340a942df85be0eda00ac09b0486005287ecff91b3543ee14480a8a1f307447e9901f21ef085c13b90f5866e0d941db50f381c2410c03880371ac943b62a290d71b7143ae275816902a50056875809b002a42a409a8df88cb3054432c8276802b43ac00a809b03a20ab46e790ed208543c682f80a4a1d70054875809aa1df405c03a50eb827e074415690a921d643b630c901f051e09c2875d04302723702873c6810d190b7e16985fc802b026c00a80db05be363c65f90d9826e438234bc3d308350b8e0988d6485bf005404d82df19f20b8c325cff91cb90b8e854864b1bf204cc6e742df81364364873805521a2030404d90d921ce068c05980af03a20ab4138868d0d1e1a4c802901b1fb61b0434b8217066e42a466f8131199a03bc16f82e3077207240b4815106ca0edc16990e98b62352a16fc0e91a8e068c05785d505be43a40b481c702a20d941db80d305a612f4051858914e943a602a9068a1cf439c7928ccca1cf192c68350d981d2026c0c18137008e012c834c469014d011e8548e2c802b026c0e882ad008e00546c78cf9051a09c4825862d20d2363c86a900f1b9d00560e88063055a020c86c8cbf051a1cd413885450d1a412c7f7862d21ce04c466f819301e2048c31c841708de350486b83d107b600540218d38a1cf32fc872900f1999436609e90d8a1c71a0c353835ca1b304dc870828d21b143868548d76a1b307441568271209618b48548dc11aee41ae01f816f012d403e01f8096808f026c023900f19f241a609990cea01f04f4792c1312152337a023c09b03a203048358cf90096011c83485ab855a403c13840478096418c6e7864b1cba0744077804b00c60ab404182890e6a09c4329868d2096190c80d821721b216ac053816906aa042c0238f251cf916ae0778067010e16ac31c819703263a1c6fc850b08d63d8c73e8e81008e0f4c30645ab88de16ac06a82d31d1143660d690cfa15237e2835c09b018241ac666864b1a0e015486790d18512060c05250cf83a2020c32983b9030643260d181c8a0d741ac860c2890306184a85bcdc121530cf4852cf731f863dc2835c0c101360744156808304e2194c34686432036085c835833d06aa425c077864b0216011c09b8e051e4a389284bc1371b8141ae0e880830ca60ee40d1905982d2072204dc09b20d64162381c7030d9541fe7ef8f70a0d708ec1248e911fef013c79a4fcb812e00141384ef381e2062c31486250c563fbc85d866f024205440dd833706ca0ee41db409b81363994072906b1a2a3fdc072818b0782407474880551de60a24852803d1d9e425c1e0805f01ca0ab47e581bb08de19b4338869d05d2175483f901700f141fe02a908720fd4296313909782d20292779c2ad01060b843298699000a3bca84ac18b02d600e4313508d88ce02a2843c42f1da642061ed8404a0ff434476b5075a09609c27e4c1cf00763f22835c09b1cca03948358ff79b4205b41e0828d055a020c7fb80050ca541ce02081cf206f025c81b8270a0d7050473283c1009603940c582ad1bae05ac0dd86710d3a))) (q (q (ReplayFast.packedGroup 6 0x3ae431582151b4209cc1f8470f878a390468a86b7058a035c01b8dd701de09cc05d82b91db61c3c739c0710476177418242739c82345435b80d7006e09cc39bc61b20160a5404b42738d6e035c0d183c5058a00dc038823b05fe0a2404b86290c4a3fbc80f827306ca0edc19b8f7102723832387c6190c3642ec805815104d2025a35bc16d02de40b473243f18c56345410a8da101ae00dc75c8e41002a3b2415b83690d6e41cc1f886771d22189430c823b012e0264039828908a61c3c6eb87371dae3b3c7328e7307720bfc06984b89d9f18ac68a8eb91d920adc10a8da101ae1adc8398e91006e39041f8861900e619dc11d86250132025c144870f1bae1cdc76b8453032a017c04080150972034c23782ff0c6e1aec79f473780b210c48438ece8e1f0fc431f80ef0c8e042c08681cb064a0fdc102805d1d9d1ade7208ec9032a3ae41b482b70c56345410a8da101ae00dc02f8081002a401c038807304760934748870f0d6e0bfc1448273200a412c319862d08de1cdc229849b20af12e476b46b79c8236840b78dd700b208ec0b68e651d723b241b482b71e7e1adc802827704e6072c842500782da39940b78dd71d920da415b8619203e1ad413b8273039e0a24748870f1e7e3fd612f82fe9e7f0ee47eb8131217d1c3e16385fe842b18ac68a8015042a09347488275a062015479d4215802a021c3158d151c823ae410a8e6501be09d433b8ec9058a1c3c01d80391d22375c0c290308e1f037c0c5805f0102189c03883b90c32187c80b8fdf217619bc0de870f1c1a03c43a18f7102a2054c28a833706ca3b646d7c1b1076d1c3e03481ad01aa11bc80182b91db618747a78ff51dad19de1f8861900e2000c002875487e30da415b90bb203e36bc007827684eb037c0c5816902d640c46eb8e9100a6073c01d80a5014e01c414486191f92407c38780bf056e0ae413a8ec91db6052c2fd84691db241dc76b4215802a18ac68a8eb91c8219dc1f88ec9058a0f140d183f51d2200ec10a80b101c63b5c0e481811bae0a6414485e106050fd60c19030842b01c430d864107ea06046eb80ef04290fc668a83f10302375c07780390eaa36bc0e581cf0cae3a443218055053e042c192825f040936be1b4819502a119de00a862b1d7239040b483f11d9219161e290c887eb00ec0e7805f00e240b430d86750c82186404080ef065218140fa81f9021e0a241fa864487e334548188e9100760adc1b490070d1a405c038807701c63b5c1f88dd70c9b014c83443f1a00e1a3433b803b039e03bc19482991e7e07e414483f10c8b029402b8ece8c57005475c864520be3684720864d1cca062c0b680d90e7e3b241628daf01b208ec020829120e6025c15c862b1db619bc2ee905703751cfe15b8369077a39ca326cda104763ae409e8dd7007e05bc3268ec9058a0f1417f83050512175409b8e0d20ba18a43988097016202cc06e8ed70bbe1cfa82ec0ef0c863fbc82e464d82de00fc07782b706d2065432381510396073c32b865b1d22190c825804f021609cc192864ca0bf191411d905b80963cd21cec39d01a93b862c585ef03b20cc410546459c823ae40a18e651dc2368400a86451b5d40e6014875d022a082a322c0d902da062c0e78041052241cc04b86450c5218ac6eb8fef0cee19bc09981f520b606ea770c0151c823ae40a18ee11cc93c0e1628efb8362428a770d0331d223bec7818ee10c8b073c0778045065212cc31f8645217619ec33e826903e940ce0258fb7a0623cee14f905e9e073b8477fc04505260a6277dc16b1dc305046eb4ec383623d3a750c5370b1539ce0c590389c3300fc7db4ddd8b7603526d7cf431d2134a612e903481831b043434015802a391c0408ee11d860ad403180c1206634a486190a91c323a84739818b01be37746d7803702da01c430c861b0c3e1c7c805866f08de02640de8453093a12e477f4ddd810e037c0c581ad00d2020415a80631bba3bec87d871f0c3201c403c8f3b085e3bfa6eec08701be062c04082b500c6377477f8f3b0c3a01c4781861922321c7a6eec0df031606b404082b500c6441c8818ddd0c7203d47dd8f73066e04ba88dc0f5025d3a8677090a91c320ad475080b301c6035c77f8daf010e1874781911b1df644762a587351fc61a1c360859b0b5d446e043861d1e063b8415a84871dee15147f186870d8216bc780c5d5097d3bde24384269d43074404082b500c63c046d7803700e2186430d901f20161904138829102623a846ee80ef02de1814086809907a2114c1f98ef7220301742004f01835a01a40e882b500c6021c88d854522023c047a790eb1e06152c77d5101810e02040cb911d08de120c880511d8c661c7c802861904e201c414480391fc2377288dc2b50e6a3f8c1448fbb1fc218846ee803900e1446615a80bd09063cec780807121d618642a28fd31fc518760d680690c3940ce00a8ec3206600547708ec31c8e42a409d8e18a1f711bc2409100a06708ec11f8ff71d413ede14882988967011410ac3290215026e81d8404802b026c00a8e45042a39b42598fb71a41406601b816d0c4d3ede157824301ca0f048668fb68ca7119c87d44b39cda391415782430782194c8878e13031603940998ddb02d606ec338869d0965194e0c580e50c9e3f7c34e866905c206ec144816902da) (ReplayFast.packedGroup 6 0x3fe4702460b9e8603c415a80831cba3acc887860b209a3f7c7e64fd98c4a0ad4769907320ae08ec0338fd92047006479a4fd99fca0b1415a81d10106018c06a846f0e3e18cc334900504e20a2481182ff1fb237e282bcf43206d40e63ae9039030d40de8548e049da7023c0b690d51bf201347694625826e0f1416282b503a2189411d813d05fe0a24138868d20963fbc316906b201f443c6e0462583460f1416282b521f2189471490731ec6381412e813d05fe3704144900e9c5305bc09e90b6893f127c09d8e289c6316e42c44e299c52438411f8f431b3538a67f28e291c6240dc8198e2ea06f40dc0438067058a0ad404190230362415c30580f1209a06f4888866ca0af08fc8198eb2a06f40cc816c23f1cb9408e15a808300c603542379111200538c615a81d102d2126c818828904e21a347f7910f1c5f08fc7024e29810e3f9403382c5056a07440418063204642a46fc8fc5036238bc71486390c6e412c389866f04e206ec0de82890772149418180470baa177c2d88e309c5306c4717848308fe11d47188e29008e177c79b4fc5856a020c03180d508de3f2c1dc8fc4a047012c7f282c5056a0744041806302d2126c0538e0d051206c413890050c6642a47178475200f11a40234fe58316064c6fc449f826e127a7e5c2b503a2020c03190030c72406c82590f6893f068c1e282c5056a127c0b48f631aee06041fa8dc11c0a03bc11f84b321f218fa7b1c1a3078a0b1415a81d1032603c432c8365076e0cdc8528f631ee1127e0d183c5058a0ad409e8fcb1aee370481886131c0a0a2411f849e9f970ad40e8806303263834870910f1ec708ec32482ff200a390614482709c1b019c04180870c2603543a4c28908de408a0aac00f056a00540aa8e4919da390471c818f1c1a36143a48df11ec60ef419c81bb0ce21af41ca4f6382e23cee0998dc68cf31a9c33c47499c1a36147208e39056a018c1a081411b8e05c43a486492016401414a8fca9db3437c7b94e65856a074414882710d1a406c7678f729c1b390471c818f056a074402583f1077a431480d8e0d1e7638f2706c3391c19390673281831c813b5e34186a706bd39961f88e419b0a0a3c1a081990d231a446ebc13d1b8d1a4615a81d10106018c01f80ed024219243278f5d0c123eec31b83d1043e11bc20a854521ae393a1f8c2b503a240c43098e3d051208fc138833921cd055600781d1002a05541f88d491bae1a446994dd7856a41cc6eb8f431d45375e0e88647209e39940998ed69a93023c15a81d102da435467c8e7906d209dc3468fef200204cc6fc43f183a219541f88d330c8e413c72043f1856a41cc1f88ea3009e3b6239fc2c71bad0fc60e88647209e0fc232ac08f056a07440b785171a6643941b482770d1a3fbc800813119bd145e28b813d1bbd145e15a81d106d209dc3468fef20020fc609b813d1b81085685f8f7282ab003c15a81d10106018c00a83f1042a18ac39f8d33197e33e41b4904f010e195413b8cdf037a1a3c80280691fb618cc0aa846f09d6145c6a481af1ec603546a082c70902352a39fcfe51b661cfc6c74fe5802a3cfe0258edb84c63cd276bc73f1b9d399639f8df8842b0fc400781d1042a34cc3aa904f01de390666f8131199908561f8800f042a36cc8278e64842b0fc400782b503a2005410a8e4103021adc75c868d04e20a2476b808700ce0ad40418063032642a4801823b08de0bfc0e280d4842b012c1f8800f042a060435b8ed99da63b5e09b8e1e9da742a4767c23b1e693ae67f781370e6d1ade0e88755209e03bc84b43f1801e0ad40e883f10c561adc6998cf906d209dc34786bb20dd1ade15a81d10d6e05a415a81d10c260a24138868d1fde3ae473c816b1bbe3b2609987369d7305a4309828900963cd40e882b504e21a3480d823b1ce70ce47b943f187e205a400782b503a2020c0318e411a6632fc1b48195010e09dc34690051fde18cc800846f19be01a48594e41801e0ad40e880151c8236cc1b482770d1a3fbc8008e65826e35da720c2b503a240c4309828904e21a347f7901b026e1cdc80090bf1c0a383611f8f728e6f443c70f43f182d2003c00a82c7042a0fc46998cbf06d240c424d8d0705d60e042c4823f13bd0fc615a81d107e21ade6d990d506d209dc3468fef200204cc6bb43f182d20fc2315c195031639e224dc1690c26029467c805302d6333210ac015042a3d121f8c61300960bac79a4215856a07441dc82ed042a36cc139c369032a0ce47f28276842b40c43098d071a6608fc841400f802a390475c862b1a2a08546d083f1058a1adc1398e650936003c15c8edb01ae00dc39b8e72801f3ae400a8e410c56345410a8da107e21adc06b82731cca062c01b805f0102003c30c861b0c3e1c7c805866f08de02640de8453093a415a007c49b03161adc16280d7006e017c04080711ce608ec76d82ff051240dc04b800f0c4a42ec38f8153090612042758ed91da606c47b18ef31c19126e0c586b7058a035c01b805f01020ee431381bb047619b4335866f202e402c039809701320a2424d863705723b6c6ebc5dd0601126e229846f09363b5c387c5e1097509ce00a8e411d7218ac68a82151b420fc435b82c501ae00dc1e2870f04e602ec15c8edb1ce6186430d90bb2016025c134815101e204c47064273802a)) (q (ReplayFast.packedGroup 6 0x11bc19e860b1be1052612383d9032e062c15a81d10106018c0a482e31b1e3a1c01b80710c323f4c80f8fe304ee15140a686050bf60f44744854b21e63a02171c2e302930f640c9819703120b1415a8087029210441e290f90c3201c403c8035007a1054034849d1e0610a420b449d87ea3aca214c087058a10bc88a860b07ea3acc2498eaa882f0fd47584411810e065c0c580bd03120b1415a8fe51d0e01a43058f4f1e06124c7448e851d02152c21786071fc505260c58189058a0ad40e890650c32186c7e9901f21f219047b98277078a0cdc0a4814d1fca12cc88d8dce87b3091c1ec849d058a074415a841104e2105c14a8d8f085204d46b24417856a0a24870862b082e406481b83b91fe9191e104849f8062101224ec3d905c70b1415a83c5034643e430c8071006e00e417190e0882f0ad4041803b052235dc6c780f1082d0f661ec8247058a021c15a80630106127430c871f08de182c0e8901f04e20a2413b83650c3e19bc7e98fdf1ee60cdc315849f0852403a24fc2c500a602940b481bb0772127c1db462ba19a37e2305c069035a035224fc1851f5d12761239065058a01c401a8fb7010e0ad40e8808300c640dc72e8069035a03547e2846f02d218e483a80a487b30b1415a83c50346127430c90f904820f6224ec1a3078a021c162906507b23f2c23780d500d210561fa903687b30ad40e8808300c608ec81a82ff060a0a242f085dd04e23ac47208eb4837b05540de8015001e0f6472482471b0a00dc03886191fa639ca1ecce4907b2091c0c78e39082a186483280711c7a00e481881811b8d105615a81d11fa6407c7b9838d04ed0f6672483d91c72091c15a81d1077a0ce47b9867f0d063eec802866f0c4209c40dd8071051205a401a80a487b3392415a81d1048e0ce47b9867f1f764014310827100e20a2401c90bc837b0554007824703790dae6bb86471b8106f60aa800f056a07440418063002a182c0de81950c560dac6d9803700e2186430d901f2016190413b8271029205341488131013218147518ddf08a60f4408683f322023c1a1b5c1950c560ad40e8849f1fc2377c077803900e2186430d901f0c8209dc0a484b307ea3a8a0dec015001e055430582b503a2020c0318415082209dc1b4836b1b6600dc03886190c36187c7e9871f201619043378f731fc611bc2fb83d91bbe04c473c816d013206f4229849d0e1e3c3a1ecd0bb07b1104615a808300c61a348029017203618cc03880791fc611bc01e8037082215146da8f391b71105600a800f02aa182c15a866b093e105473c84292226377a214c0ef212a00e40b580710c32186c7e986411ee60d54085441580d20ad40e8808300c63f846ef80ef007201c430c8fd30e3e18147f1846f07a210542148f0a8cd70ad40e8808300c60da433b827702d21a348029031202e406c319906500e201e47f1846f007a10442a28ea71e723aaa1ecc0ef02de18140a98099021a14d420a84cb07e60f62305c2b503a219ac70f83690cee09dc0b4868d202e41940388e05006e182a335c2b52199182e8188d76893f0a2414f8fc91d450556007801502aa127c676866b0c1637c40d68067058a0ad40e88749017a1d74131813305fe0c1414485d504e21a34349901b0d823dcc19b81370b621a442e18e569c1b172c2fe475d817a06b403382c5056a0f1471c81911caa098c099875d01aa3d3c2498e571c9e152c39a8fe305121a1c7e683008e9306b403382c5056a38347e5846f01aa021c6c287491c7a097409b81330eb938360d68067058a0ad40e88063078a38e473281331b8e1d747e2816902e238346c2475d9b8e38e40438d85030e05c43ae4e65878a38e40d68067058a0ad40e8808300c6097471e8e6501aa3f1423781690c6638348028d85052209c2732c0871b0a1d2670c8f3a8c1719ac30546919b8e38e406a83b7010e0e0c6c281870bde05c42c5877e8d030cf4090466b847e3d0c71e460b856a074430580bd031a066c71c8e55078a19ac162867f0d0e4014360827105120c0c2fd85d50b62395a305c067058a0ad40e8808300c6182c34086911c720cf47b9867f0d063eec8028f5d0cde18e41388125037a0a2428c82ff1caa09740d88e3d1f8a0a440438d848d231a0403382c503463f2c23780d5010e361419e86908d030ee41e28e3903760cf4340866c8c170b1415a81d102d21d246c28ed31cca068c71c81711b8e01343054e659da605a43a48d8500ce0b1415a81d11f9611bc06a80190c170cf47b98e650cfe38f4802825d0c153b4e1dc833d1db11d2615a81d10c260a2486882708cd70cf47b9449f858a0ad40e8808300c6127c7698cdf00d206b48268cf903161d2411d823f1a0e3f1c65f816d0cd606ec1dc82ff060a0a242ee85e104e2352c6a38e41a00a11dc319466b810619ac33490051c821c7a7e3c087206a40c406a83b902d23f1a3a4c49f209a33e40c582b51da6337c0d68069058a1d2465f816d20e63f14683801904be40e23a4c18b056a07440418063010e3f1406a87490935413624f8ed31fb304e466f4fcd8d8217542d74ed3858a0ad40e8808300c6064c88790a90c923d7411d90050c6e39061388289060217742f08d4b08ee351a305ce4105fd127e24f813b0c15189612e804f0266061c770891a8c17189415a8fe51da641cc7ec81b10c16) (ReplayFast.packedGroup 6 0xfe07a800f002a042c162803f008e027465f80dd01b2351c67c83c506d600fc023809d197e03647928cf8813b027409e810c813b04f4099809c808f00fc1628047036a09cc11f8d471a0e039c1fa8cf8836b014c8548cdf026233e407390691a8d011e0298ecf0266050c02990cf01ce41a4023403f858a074405780b1036a00fc66690e5197e03bc06e80d90cb2351c67c8365078a068c1db8337042a406c7b9836b8476419a01fc0b1007e4354320810d013a18941b580d91dfe366a1b5cd8f1c323972086c10d01b208fc87e410d847e192a04ed0e101b2433a01fc137078a0b140e880ad0162018c1b5823b05fe0a24138868d2096190c7f7862d201e03bc24d816f007e3d8c086860d013a0fcc7d48e248937443c6bb436b816243847148f631b8238647a18e04836b0b1405980b1010e3cfc0da8cf901ce351c13990a919be06b430e87471a9644746a04273847608fc82a8d06842b02cc058868d0e6209c414483030baa177c87441b587ea341c11f90a91fb10536397870909dd05260259062821703d4007810b0292053410a8677036a32fc06c8cf8842b05340a4810b001e074407a80b1042a34cc67c836904ee1adc347421580a606d476790a90266387a0dac1d101620da482782770d1e1aec0998df9217e0ef47eb414d8216003c07a80b1027a04c40a641498216041c00781d101ea02c400a836b1a9205246c78db3036a09ca0a4c015001e03d4058810b02d240c40a48d07047e12720a4c1d10162041c1b5849b051209c43468fef1d920744138868d2036041c1b58d4902d204cc0a4821486d705a432a8517197e0534314849c8217003c0e880f5015a02c400a810b0c560dac348870f1bbe39e407780e71e1e3d0c751823f009607440318045053212cc144863f01523f4c30284671fc60f4478385451e660f4c785470f83a20da43aa827701de1a3c6e786b78d760ef419c8fd68d23190407787550cef36cc06c8e788c83373c06c8d6486d7003c0e8801501ea02c4085862b0c8204dc1b5466b83a210a21b5c36b1c3e42a411f8ff91d4519060e886b71d721a3486082708c5734cc7ff8ccc86d70744827836a821705a4085862b21aa40c4320816b2059190611f8dd48c57042c0b48655029218a409b8cbe8c5340c409b823f1a0d05260e8814d029207448188613051209c43468fef0e6e400471741499b6605246bb414d83a234cc66f814986d240048158276821705a424e81490caa042c81890d882930744214814c821712740b48655021604dc0a4449d83a234cc214c3690672439c13b4149a06e052487080450c2609d61448298829b377c0b58e78829334cc66f83412149042e28b8ccc81eb003c00a8149029a042c123827501ea36a401b80710c36402c77442058b8617f207ac2051bb6061407a4275840a376c1238e4502d203d46d4803702da01c473686191fbe04c431540f5840a376c1238e451dca40c40528e9d0512073401d90650c32186c7ef8675221e07d4709832501ea0462102c2471c8a00e4038861b2016081413a8ee91b5109d67228247007201c430d8641040a06f474e86191fbe443c7099017058a02040318087053e0fd43058e6d08de062c84a900307720af418185c31de10816123803900e2186c33a816902de36a47729031014a3a7414481cd2049042e0a681491c8a003c00a8ee3057606541238339219a05547098e9d04be10a415d82470672055474e803900e2186430d8fd32016085c0e58275048e00e4038861b0c8203bc772829f206208140b48325021510a66ed84291b5200dc038861b20163ba40b681311cd910a615d82470672055474e829f20623f840b48e6d077a189c0dd80050cda406c10b42759dde36a20aac1cd20ca3ef410b414d8292003c00a8d21029a05541628d2104ea098c21482ff054e05040278e451b5212741448ddb1dc200fc48d8097030e18a409b8fef0c57443c709449d82de05b46ed813d1cd910a67228da907720f14736818b02da06ec33686431fde443c70981330c4a376c0de8e9c8823125486b427584ea416c69042e386220cba13ac2631a41053600a81491a42003c0a68155847e0a520a6c1491dc600546908e45001e0ce40aa8da9029a3a7412e827505c60f66027825d026e04f41a88ee113a109d600a8149001e3914771814d1d3a09746d48339077209d4736816d207a1894709414d86720aec0e682170d063d748008e13029a0ef409b8e6c85c739b40b683bd207a242486d8e1284eb071c09b813d06a2376c0b7890682ab34847718e4502aa09d41718d291d390b8e0438339032a0aec033808100c607340a68217077a1a0c7dd8e6d1eba18e4800846f2166384a13acd2104ea0a567a18e9c84eb348402583390576073410b867f0d0619047ae90011c263cd409b813305d6376c24d81bd81de12ca0aacee31c8a0ee40a682751d39053619c82bb039a085c3418f5d0d4e40041ae8e13065204cc6ed4149801e00540aa81bd029205346c28247006e0ad40e880710c32407c14a8270829b091c0a4814d05c6186483280711c7a00e481881851b8d0b8e0c48087058a0ad47e990f91ee63f8c1e2833d1c7237c40c8860b1caa125c2498e570a96393a0a6c087058a053430c866920ca38f41fa90311c7205a40dd83b904be40d20a6c2b50106018c7e9871f1ee6)))) (q (q (q (ReplayFast.packedGroup 6 0x167c41c48dd91ba1dfa714c59f1115387e34f86f89c3300dc0384e138aae17ca702c59b11c137e63af859f0ef537c6043808b05f60a9246ec14b11b9377e046808b1c611ed66ef87b49bdb37b42cb8591120537b6479858f11f1379e0ff82a69bc71acc1b74ddf8b3e208a6edc1c70795375e0b8816b1b0d37562dc85e29b9f009c061812e9b8f0b240ed82329b8309448574dbf8586074c12882329b7b286450383f913f136e60f081e30be536d604182ad0c7136ce0e982550465181603181cd0c0936c623e83d70a96107a6cdc0f110ad363e042847b0e3d352e15d819d200507d612081cd03e9352608b83349a8306a41bc815e9a67068c06a4d29834a0352690c495084d33e6160829b03aa0a02676c1a3058a0f141db4cdf80ba026a666c8d901aa02241c14889999a216c1fd8888999b0ff41fb886e9237115c22a8d60836b06d420c48ff892a17f214ac473085e0a5420e48fb8d821a4a477c2c5076d025e822809691d315e42d848d981160b2c06a48b181da03c46a9488d82023e9a42bc0611fd520ee02e80328efb14e42f9475d856e07441a0821f0eab431c1ca4749855a0b84788903e8e6f0ab40e7828b04e11cd6069870f84661ade00e8f348d23175c174467d834e03ec0974407891a101a33bc18d1fe20492339c1a906f20b2c1db466b87320c641be4661822a0cc232cc0f702bd19563308718880f0f8c86b43ff87fe007c203465386260e0a326c6f309a5192e18883328c8b09fc1c146438de61aba320c7190a4d18fe040808507ea131c7ca87088c5b0bf41e7462b83fe0b8a314c2ef01a9132e26588e88c4b171406a4609821205da2d5c2fb079d132e4778081010a16742c88597111a23ec47f850b0a1e16e446c877d116217fc1fa870d0cce1acc20a84cb10ad15461b9853fa022197a28bc27f0b0d132e0408083070e0dc41cf883a896709fc1be449d84fe126e189837c88cf0bec2f1442986160dca20bc2f707911056040807f081b06e40ba43f5898e13ca1f9c0630daa1b447dd9003001608621f8c08508fa1c7a1f3c08701a90f962a883d98e5a18f21cbc369072d0dae07180d701c236c214cc41b052b427403a428f834a428a13ac06109c21d2c7af812684e70ac41df838e842b14dc2c241bd807a10b420d81b5a13a01ca0c0cdbf0a9636e20a8c5030d11052612f905282670cec090410f8bba0c0a086c1010626057a07ac0511db503760cc83410241036e1038209062a0cc203bc28b039e16aa025c61900e9011e02d8404808b14fc86e403f87ce0f942f9401581060adc1b49020801f005400780f5016202bc01f80451a42037c07180d71cda3bb46d4864d1c8a01dc6ed8241008e0b141e281a320b20432023c241039a376c771832906723b5c10b4045807e03d405680af0162003c00a80471cda01140738eed01b236a40259068808b39b472280631bb63d0c077816b1d3a073402281bd0c7e42ec7e986050cfa054c265823f039a085c10c8535061a0ce419f90ff06d9011e09e800f01ea00fc0238da901ba391405780b1002a376c0b780db058a0f140d18295021b03bc0e681bd0c7e42ec7e9815121ea085a06ec23f21e1036e01f8e4501ea02c4007801501b63b8c1a090010c9e3eec10b81cd07b23a72023c13d002a003c01f80dd1c8a376c8198e9d008a0ca40238169037a18fc7ef910f01b5011e0e681370c26384c1448047221d037611f807787ea3a72023c1f50cf6193a01fc0f5015e02c40078015007e037c07180d7008e38e47298d8500ee19346e34077848e021c01c80dd058a0f140d1874721f2393c30c8077085a392c2f084670981037672480dd027237c206ec34101da3dcc7e18120808f03d401f80d701c6037c058800f002a011c6c780dd1b79042e1238f7281bb03746d982c5078a0dac09c90e081bb091c335404781ea00fc07180df001e011c029824701ba41a474240dd80a606040989007014d011e07a803f001e00540238247058a021c07180df03a202b4058806301ba373c74280ef0072433c0d6861d0e8e3a24740854b1fc61cd433f82890c120f4c73e805721190376162808701c6074405883c5034643e430c863f0ce6037401c80770216043420a80690c3a3c0c2fe410d858a068c05883c521f203bc31f864502d212ca085c0ef082e06f4194829902d2043c0fc828907f6029402b8f1681bb068c16280871bd60fd43a390a91baa379c6e0803b0c3a01dc6f6842d0a96378c39a80570ca5011e07a803f01c6037c00781d1015a02bc0588063002a011c73c8dcf1d0a0da4077803904ee19643468169202e406c306903107a2397412080771fc610342a2809d1d01011e01f800f048e03d401f80e30162003c00a804701ba00e4335810d00aa3a8c14c82890306042a086c0b1030640c405282751d45042e23480aa81bb07442148dde813b121c86b404783a210a4787403f81ea02bc0078015007e33b40238e49058a042c6c280dd01b2394c71c83c506d6375c04e833d051d042e025810b028638e407390691ca5042e0258ecf206638f46e3804501620a641448148808f011c0858d8501b204f471c410b808e06141f84047815e371c0238d8501b238e419c809d047e3fe471e409d9ee61a0c7ae81371be203b409040479b8e011c71c8f431c7a0ce41de8329047e438a023c18307e1) (ReplayFast.packedGroup 6 0x3240358067002e3464674852302de32d428580a68e8b218440585f900da01ac0348067067a0ce467184e510de336437e85fb0e8a15a42978872901f38240348067004a005c407840519b5203e7048547019a03240338025002e35d44078523080a34f2407c06b00ce009400b880f067a3444725c50b0801203e40e84a50a16203a704c54700da01ac034806708563374689833d1aea3822665c06d1996378621784311bc1332e03680671993332c2158cc8919723342b8856b11951eb62b7856b0f59390e25588289c67009400b84048f5b1e4425587ac837b0f4c0de47db8fb607bc4274e2f900e0b7441448cb8f36206410988ca9c43207447382130f3d049e10f8fc3024d0d4e0358069075a0c641a94e1d9efa134a70ac06b00d2383e188834e9c13204c1fd88208a8f01b40338025002e151c2fe840b1a9a3c747048571080a3c642168e049c1301ac76e80671a9a091c0368f1d004a005c3c8842d080a3c622a3c0cd0192148c2a3850b097136de2098d9f87f63b326cec06b1b3a093c1268e8c9b3b01ac0338d0f049233f26bdcd11049e3afa3aec06d00ce090c1238d268a8f0334064852300da01ac0348025002e1d742ff8d9d1af60e941a783070bde0c442b48d9f1b6e15c420285471c0b21dc6fec59710dd151e6f985471bf323f42cb88ec9be723342cb88c68a8f01b42098f1f1e26151c38184c511520fe4285887a8e0717d43818f9c9b6f369c6db879f0f361e5c3d28de3898a3e742938dcf8df61c5a6dbc067002e008c11f8247041634226d3c79110820d6c3ef4d9d9b3a367e03580671a2e01b476a8025002e1014768842d10be142c4444d9d80da01a40338025002e0cf46708e2b1c66091c2a584051c4e10b43c8856f10e535ee0338025002e202c40c88131b3a35ec20988250ade1e2c4108405048e0fec69d4d7b9026202c0368025002e20842028d9e8ebb01b40358069004a005c2fd83511af6202c40c88131b3a1d742b78825104210146d2c4131b3f0fec789475d9af6032c036806900ce1e2c121823f048e350c6708d351a56342420981990e7e177414d83051a460ee43ae4d9d901635f6036806b00ce009400b8ed51a2e10b42028ed09af701ac6bd833b067a3b2a6bdc06b00d2383c19c8e20881703342054d7580d601a41d283509adb007411848dd8c3e1b4c217841911a3001c0394273831e09ca462c2af1f7122fe303821883cb17b42f881e4914f0a1c18c837e9147073444ec2bd0431224687786ea91073d5c86b487f8ac236ca431c3dd089103be077816f02a51f462818fa68f9f077c11847cd89da055a3e4c19301e2049a3e2c2b5043d1efe3ca85f28f6f164c2c88c588f6b316c2ce8ca48f2b12442be83eb08951de60358233005203523bac30d02963e023b9c70502e91d7e1d28600897b068c46c440f811a022c750426d812237c42b94269810e022c17b81ff054102460488e2f0f6d02562f8832e81273b4419e8e268123024404987c90a1e1f42049cdf90126024413487b51b9e025406380c3011222fc291826c812b09a46e78087005600643e4889d10c6142c43f809507ee10046ba833d1b39024e04880c7010e00ac00c80930a1a1f244628775113a142c20084b910fe218c04a83f7094a36da049c0910f6a373c04984bd117e09a404680890116003c27680871ada144c01580190f921dd404a887f080a17f4207846c897b16543e4426b838e0f3a049c50f01221f443e440918f6a0244049851302d209a41dc8dcf018e031404680870056009c00c808b005202240e381870a1e0f3c08a850d064613442fe85f30bba1cfc2ab8141097a08ec86b85d3080215d4007847b0ebe1934270826b1b4e367c8548d6c8c9b19346bc84551ae91d7e44385151105193622b84591c4d09ae03e808b00c2047c270826b01ae00dc03886270c3239ac73182b50e3d09ae19e8d12812702440b482690f6a0ee46e780c7018a030c043802b0032022c0448ddb0a1a148c13580930bfa071c0c3850f079e103c0a084010e7e08ec326811f0ebe036477990191a7a3534021910a8ebf39bc8548e688c9b37f4671818b2031024613480c701861efc29187b51b9e02240488773114e228c28a826d8296024e6f9833d1c8502466e787b50f7e024c13480c70186148c186808d010e131413680910ef223440a587d10c0217f41c3840f06de11b435783ef0c99024606380c30a4614542fe8e05081e0234043802b00321754202846d0121103e063840b8bb612fa136c5f9061a373c062808701160224135840b067a390c75d826d051a0a4446e8ec71d2a377c12f830088171314046808b011213946f98e150dfa09b414682910e8a237470e8e090a5a163412f873e84d735ec19e8da484d3031401482310ade08e2049c0c70186148c18680890f9e1d7c3e287cd0296131c28a84f11be60cec6f1870c812300ac00c8401011600a4048889710ba15c4448888b04121e541368d7c8123031c043807d0056006404580290112108425c840101221db443c80950ae221c4104879307fa07b46cb409187ee12947268e271dce3c4c6db819301e20184134826b0816103c04980911f9d1efe28587bf0a161f426bec3fb03da3a62448cddf112135b66b6833d1af939063658e3d8dee134a714c6f70d951f462d08e288f7f1efc2ce87d09c5f)) (q (ReplayFast.packedGroup 6 0x344225801f014e3eba206c6670d8e06e41c1837d028e0e1c20683c3011e0b5415247bf890a3c2a27dc50b0c0217f41ba84fb0f7d3f161d686009f830ff47b74fab964616745794f7d8a163df4046845f0c020ec41028faa9f7f131c2628c7c9f6f0df40d481609f5f0a9415382f904153eae31480d505a6178a29fc6090a7e10a231fc1090c7d3cee0848f3a9f2f1c1c3204f95803e082a7bec0251ef93e1617b82a89f03070406a4f7d819a11427b1c6f70e4d3d3e24882cd050e00c42284f3f869a069c07d81609e773c8c7c28f889e670e7c3004f2f9e5e0d6c1aa89d29e5f27d41ab8b449e5707141e54f2585763b4a78fc4c707ea3e142694f1d80ba101278cc35516c93c5e1aa8b689e2b164459f47179f061c5a788c4511e1f0fac1f485f29e1712442f14f0797fe0d6c5214eff8826153a779c3fb1edd3bc621085689ca704240dc8e531f113bbe1aa8b849ddb0d545c4467780c219da4c2c9810b2e2612774cb190b2e2c7a772c2fb07913b8e0ed82c9050d3b760cf81c89db7163c2c8898a98d731a42c88c6a9db316444c04551861615440bb4b2b96562c8c2c78b249657165c2c88b2a9daf06bc0974015832a005246ec0e311b93b4e12390ca8d2303a43484d4b80c6352a14ac0e305293b2e0728fd484eb066c13a4397856e0e5a764c2af1f811f360cb87cc83eb00ec0fa4133833204ca137c2b704dd1d4e07287528ea311e43a8474d85721d323a5c0650e953a1e02e8e869c8706ac72147d183561f42732c55b1cc905460d581509d8f15fc797468b85921a2a75dc54b117d10a6040808308513ae624b82cd01a93ad618c834a9d630e942ff40ed805a006c10540af83a608d201cc33d048e03b401c8eb1024202ec0578eb3843a3ef40384eb18072091c3278f5d1f76187c10e80b100e13aae7df80729d4f17c41a74ea384a23eaa750c28b21313a7624882cd0b02174a45fc76b117d31760e6823f042d1f160e887c48f6f1edc62e85990b2e315a62ec7b7194e167462e47b78b1e1eda74ccae3183a04244ae4e9587fa0fec4fb4097806e025a3e8c1030fa13a260e682bb042d3a1e12f829b1d0b07541044e818a7600ca73ec55d082139e60ed8f2a9cdf0aec19c8fe8812f035c04b80708a0f040c2838fa69cdb037c0384e6b8a7a11042c24e69807203840384e658bda09640ef8e5d858608ca72bc01f084122762a5889c9bfb01a46fe842d085e389a6a6c42b1a99395626384d29ca71bc438c852a918b07344624e4f89d6148a721c50502c1387681f904b1b6938267af841e9c0b13442f94cfb833633de270812299eb33d467d842b19ed37f6034806719b6366e2158ce09b07038412282af0e3e215c30c800300e1338e0e88fb8998b0ad47f1415584820552462c23d118922a66a38459198121ee444887b07f222a2661ce7b085e39fa658c6d30da23d748018009024523f636f867e91ef0aec8444893912638dc0b78d8c912705c40b58d828f8f152c2d945478326366a26bc4d7198a32ac0b68cc289af135c658816f19c9135e0b8816b195d04363e38547021a15bc2b884d70ff221dc2558cca90ef009400b840500da01ac03488b511ee23f446683fb0826388c19e8ecc8ff3390c40e44d7821a15bc3e3806b00d20d3c3fc830709ae229446088e311ce21362628cd889af151c3e3810d0ae215bc25588b511ee23f446684d719c60fec29787270fb70ca42a1410d8f8e04342a3806d004a005c011889310ee37f442688071086211c2558e1510b215ac202884f04161f6c42a83fb08263a926fec8930f8e151c036806b00ce009400b835b0ff220744098819095620a42b588251042101420983fb1b4f203c69b47f98f8e151c03580691c2a0d3c3f887e50fd20c1c25584c5100215ac3fa87f919b314bc38148938f8e04342a3806d00d6009400b887706b2213442184ab10b2211c2b58855080a213c20982131b3d21de3e385470f3e1e5c3d687a10f361e943e9c3fb098a38747ce47c7821a1f1c40588410f820d643c847c79c2a04346d387c18ae238123ddcf8d09b11dae00980050531135e03480670dee1c747c48529020e06cc0a2410d821a041c2a3876b09ae009400b8405019a032403680670f7615ac43b88b511ee12941fd88930a16148c69e842f1e291eee08681070f7621bc47688c719b222a23ddc10d027e1dac3e088770b56167c3dd47c1821a04fc08385470ed6009400b840500da019c01187c7115e226445a84130ae216ac3cb82090f8207b475284311a091f1e67183fb09b21bbc37d85ab0fa6167c3e38d19898a3e723e9c59f0fa5135e43588a511c623ac1fd856b1182239c2628f9d1efa135a3b5c5470ed6332e2cb88e28ed712ac6fe410d821a151c01280170ed610146654ce391fa233466cc4c51f3a3df47c4476b821a01a4033886b10be051443081b31f2d04361dc8547093201ac0348067002e008c08680e3007205140e38cd919c601cc3b5861f0fbe1a9c19a83630476093c43782090b2e21dc17d83c91d8e17ec2f14ce38a8e01b4035842f086238cc7664cd98072038c0368069004a005c12380710c3e1a9c1b18361067a10143b5842f0862388a3b5c85f02121daa407c2471d991d1621884051d990436064806900ce203c42f814510c2071c262876b02121f7c70a8331060e17bc0868745019a) (ReplayFast.packedGroup 6 0x43428985fd08161e5c300863d108e0d6c3d2c79b0ae237ca31ec06b00d20d3c183840b021a01b4033863d06b638cc3d28cdb09c2369a3d2c3fb109d18f608684dd081618f471987a50fca0fec3d047a5898a1eb43d087a507f6200629787f58bea390231ec10d09ba146428a851b08160e1c06680cb019201b40348067004a005c2b8856f0ba610142ba87e919b63dbc3f284e10dde12ac256863d202220f47e5910c8fd30fec43d850b11a51f96036806900ce336c2708f128f2f01b444c885f0a2a227c3f488131aea210c1ad8e330f2e15c42b788b50fca22ba3f4c85f113201b4012801706ae1e5c2b78571115e21dc20287e5882612ac285887b1e251f7e10985548f0f1fa44008787021a144c2fe840b0fbe1f9471987f5101e3dbc36cc6f10db1203e036806b00d2019c3fa8cdb09c2203c21a47f587f61fd2400c5711002165c3fa481d8a6e145a3f8c58108951e7e0a590408e8b042426c460586161842025c03b0c0a012a26ec8eb1182137408684e1114a21ac036806b004a005c47184051b3d18f6036806700d6344c0668025002e15c425f87451da9137608685130fe21e7c035806911d62fdc40e834f0ade0c1c47388e310d614bc46085f50826137431e872d0a9e168c2fe4bf7867a23ae3f8879f019a01b40348067004a005c2b888eb10d612fc7158cdd0862101471148eb8fe21e7c2b880cd097e21ac0128017080a37f23f8c7f1118223ac435823b00da01ac01280170ad6229420288e71c4236dc47147f1821a08ec0368069004a005c0118e150fe2082c47181ef10d62304452840507f62fda665c50d014d23ae66588ea89f7145c13f84fa914f0b346dc88a6a2173e6c10548dd88e62372348c2b30d210e5e0ca83969d930cf47644f4f8b023d3a806c2bf20193f9e0308fe6821f0b1c0874ee185363b82658c0611961441e19c8e88a20710c401e80728e871a0c30f8071000a08620dac8dd085e3d743a18011000606d287ec0810a8d0bb617680d4a1f717f41698600a1f307fc19750f78ba217fa312c5c30c4943d687485ff0c020f2c878c3c921df0b1c69450e987520e9c06a50e7837214a27e6cfcd030d439624284b88b8316dc2e08286a1c3068c0c3477d86221df286fc5b70b0d431e04690c6a1bb06c41bf50db818a0bfa86cc2c10509435606982fea1a30b0414050cf819e0bfa866c2c505fd432e0d48fa6a18f0f7401946bf8d821afa862c4b70bc543061658286a17f15e413850bd87d21122846c5f10bde423285dc2cf04653bf627085469a5734ac77c842d1df90c6e18d85f2a16f0c5418b803286370c6c18e8032a167122425c4e0b9d821384705509d85a208ca6c1c0631b05425e252852a98f7134c72a84c518f542560a08186936b045419a439d86b226d21cdc39b0739336e7138cdb085e388a846c3ed1f5d42261ed8424a10f131c2628c7e944313145105085875a3e9283bd05f065d2f7e26384c517bd3bfe2d28efea0eb0d545b547418e822c12839c72d0e0141be1d7906b8b8a17fa834c5f31d0314e4740506397ce00ca2f4c5e909e1417e0fd8201006513be21b84ee9c3b0ab470e505d81d2175c15990089527167c2c88a9294eb167c7ec8a74a0b317e418486caa0af0ff41fd8c149fe33fc464d505586b628da79dcf3b0c012a6e54d858f0b2a164454e50538a1e2a12827c35516f141361fd8e54a08b17fc81ec4970c0140e624785229e2312447885037806213425b6cb6d203140d61aa89eca067034425c502d8b46144c2fe444d891e1132815c1071f353e3e1fb84a51f1e39525b6c7090de639523a0cb6d06ae288238ec71d0e8140961aa8b5496c32d845e95021891e112a80cc4c709e1403e7d7837c895312a42558ad89f2f410428a8f96a00f11347f1c48f092217f27e6c67d02893f1e044808b07013ebe18f832100653e7e1cf83ca9efb0b342ff4f3b8a46125c2ff4f1781a6148a763c37d1d8e17ca73cc3ad0699381e1ee844a96c30d545b04bef86322fba701c319075a0dfa653c319075a0df2643cbf7190e10c42158d04990f381c2708eac97ef3a942708e02954304fc1e544e389c61bfc3844a9b9542166c2cb8a9a9543329c2cf8aa097df3f341be4be78a7617ca029c053014926f6252852689f717bc1be43eba00e26f47d78b0109f63df41f58e790ae22da45edc35714390fae5ed8f9f08a20fa41f58f17063217ca4decfaf1e663f1427d8437040a11347be850f137a321c7f18bf717de2f9c79d8952990f324c64d8c871e7626224decab3137a2b5271ece3d0e4d3c7e1fb8f1e9f5f3f148038f7d1e663f1c7d7500b83e607bc4ca4fc78b2216547e3500789f608142264fff82fe0a9a7fac3fb09a53fc62ca8a949fb316447ec4e79863219ac1cc8e7906953fae00e8f409fc7167c7f14fe5861217dc30849bd8ae20d644de4fe386aa298a0bcc08f02f113ee28584fa9fc30d6c4d14f799ef20f3a7ecc59514e129567d78a550b3e2c8a7eac2cd06f93f3673c8eb49f5f16447d74fc986aa2d3a7e3ca5f06aa29c27d7c59514a113ee27d8a848d3f1a7c1954a859f5e2a1262bc31907320dfa542cc570b3e16745424c579536168462b4f9f81a63e7c3df4faf8b2616442ca8a829e17015405344fb811a142c28684fb09fe0e0c18f8f0b040a112c012801f0c520a8c2b8820a9e17))) (q (q (ReplayFast.packedGroup 6 0x23ee15c827111f616ba2e0c12b069916b66e38bf700d60b041a485ad1a8235422d6c64f0e262fdc6e3854503b60b241d581b1060a3b8c6b485d50b8215d46b584830b59350619b8507060a35040d48f559ee2354a6a0d09322220812283c33707460f141cc8d550a0e063445881208ce73ea46b0425d99c6356c0458d4119560ee41e08d5d058a19cc6a980811fd23ee419e81cd1aa2355c305825d05364352339c2c519c6356c03380890352035433983371fd202146b2848f040a098c1824ce38106338a6a0c06322de3504893808301020ee419b8d5b0ce6354a281c05d031206440c7818d031635a46af8d511aa61224034808901f6148c33e8503068a3d548ae4d418e8619bc76981bb1aa205a489383391abe45bc04180811ab6354c07d8d40a2df1c7c7dc8619000a39b28b6c083010a356c6b2848511b1449e10e8fe91fa60004893423d847a09148b48d56a2d73b248b4cff919553b2607482bd048a381e2178eba90c71174703480f88f211cc6b28d67011a1eb2398c19d032a35a42828d528dcf3b246a840c188e6218c39886dd0da21b9c20d880f07a2004c1e9845301823582431c2b30bae11cc2d940c1891e023415985d708e6218c81085050aea354c88081950326355c6af8d5122d235642a5823d0b5e030410c516980d2062416780d4a0f7003415985d701d211cc032863b20f61b042c985b0a2cf094c85751659aba458e15980e9047610bc75d8d590bae11cc12a8d57007601d431086230d3a1bb417285a1101d458615985d7047603a412d82611ab2355c2a588a320361a640a182e907823552725ce4b22bf04ec6554e4b835a10b42178d611ace122476b8523003600bc725515da07600ca8adcf4322b308fc6ab51578a960f4c240841e9c03035431282050912178a6b9ce0105220a2c6b94e019ade0a34700515581c2038c70d4deba2aa37ac22c8d66a2ab116c22a8d649123038c44884b08eff1dfc45981090ffd454e241871e8dd3115425885790dd21b7c21c5151848e01e2258c4550961453e6e38dbf054d1d662418758a29b0f7420248e9857223a28a5c8571962004420c437d870606a41be51498202057a805c9ad201627ba53cc59d14f1127e00e849ea28f06e47d142f99c6e0be465b4de7810e022c6f35145881e37b271bc08701160a9a17cc01900520be41054cb9829638da134c65304d2024265bc08701160a92525c0870032022c014820b0541224e4498a4a996732dc8a28cb3051632e28a2c28d052234028a1c39f05ee024268dc0c5018602441db4d0d9a1a15e468d51419f8e44aa89fcfc7082e024289ed0111ec9194e04580890ca532de65b8cff052e347289dc031005e0c8a89cc1ff136944de2b486850b0944d65b8859716e944ce644859f151d44c62928191037d44be2cb8aaea25b10fc2c2512b9be20242894c1cd0482086a884c05d22121012893c61900e1312e2cb8599189536de0748db6a1e314dc2c34ec7873e411430090f10bfd0dee1bd81511d8d43c68788f9ea24b14dc2e38586a2471a142b451218ad2447c1a185f2a23f0b3c3e7511d874a105a88cc5c71d6144561d2875f1d620f2c1e490ef892e43ba889c5c70bf9444624b848f042943760d590dc9d6f064c0c58cd29d5f3adc75784771d593ade23984811d6d3bee711824b1df5441641e83a50c4a17fa86fc5fd1e0617fa7bfcf6f098a3dfa850c53721bd426e2ee8e9c8b6f16dc10a507986720aec10e5061859e08c275dc4811d7540f60c780e70c7538d681e85d29b170b341434d81a1d218020b8c17102de05ac6c541719b0205c471a4a4b9496358a6e2cdc302da372a525cdcd02da37120f6c1ed155e07ac52f41ed83de07b452548758af221d2711c03b1c4501ce01d8072a08336e41404863891e218a80ec55f04653f2e34e82e09f6736e47944efba0c20b8273dcfef026539de2ad85f29c47092c0384e218b36165c53e4e07890a381a6fac30d06dd37ce04180811afd36de1598fb30d211d260e7828b0e91367e6ae8d57203a356a6bac031005e0c8c81d4d37831a426c0904c8781060ab41458fb4813305b40208098959f0d641ab8ace97ef076c164823091d70b0c18248e7840e42bc471c31100b20cc2460c00d00263ee245ac4830b6922be1688236914b145429444b188e212c2439c05d041921ae85b803302220cc2098c3111f360e941a6813107951efe247844887b30f642a745bb8f7e16ec2c2483d838a0e8c1e3480f81d242823f4c05f20f11f960ef82348f83158479c410b867a042a3d6c0671df51e9604582c901a90a1623c83d70831078e142828103c616123cbc19b22091e2e73b8e7109c237d23c3c4ab0f8118f62dc858685f30be410643538f0e0d4c31e881906ae1e9231ec4dd0f0e043428985fd08161e5c1a9863d0c021e2c1ab823b00da01a40338025002e008c202820b104207bc643478b821a137428a840b004a005c20287ad0f1615bc2b887e90fca12ac43b87f88f171e2c1aa878c8f83104c715833d1da91eb628a8025002e10143f4851b00da01ac034806719b61f9427085251d9a34dc73d8ec9078a3bd231ec80b06ae1f043c8435389ba1e1c08685130bfa102c3cb806b00d235d41a7830706a621844208515098a0d6c43287910ade21cc437850b0bea14bc4448e4086a70d4c6ba84dd0f0e) (ReplayFast.packedGroup 6 0xef48c88337207a158434d842b1ac540f612b82c3214e08ca34dc5450ac2157c6b18d6b08e60f4c15f841b0d361b4a74ecdbf11d709346ab439181c644c21b5c23b0932096c12c82550abe32ac6ae836b1aae00ec4758d63085e458430c861f0c42407c35a86cd1fbe19bc34e839122de125c6aa8d690322390e1e08525037d0e46655836b1aba0b442e985750e6e356c3188e9d066e35941428e431aa20d246af83bb05620e44170836505121a2a721c06b09c23dc46b48d5303561e92475c03b0abe126424a8f3911d635842ba843122c2186480f86c90e6e356c74e8d651bd611c41ea84389c1309646ae48eb85a212542e945478eaa357c239825d1ab20b3c2a2825b0e1d09760a18d5501ce019c12e85450a9635ac1738d65092202341698ec301aa35a40d484e11aa6020485285471ab60abc84d8d5c84bb07340a18d5501ce0634033821b0d063d7472181250242097427088b1057a35a40448ec31ad51f1e40787551abe050c6aa818d00ce23ac6ac8e090d061a1c7ae86c1024a048427088b11ad206ac2fd84891e9235ac6db85d50f8d38260e68067113a31747b98d6b05560abc6ad848b1aba236413183a920cd23ae12d87ad859e050c6aa818d20463ea479a87ad1ac200746b483d3046613842a288ea901f1d546af81431aaa063411d823f0492408c6ac8d5d01ea0b3c6a08f351ac2203c19b801d07a608cc2a285071ace1eb46b484e111d7382409245079cca0d0c2f980f51ac20f4c19b82cf101e050c6aa9023031a019c173842b1aca106c3698f5d024a048428384e1116223ac17f8d690356123c3144755828635540c6806506761d546b3847301ce467c6ac90b1047609246ae80f505863cd46b0801d07a610ac11985450abe106c6b586d30dae0afc7ae900b207942c603281431aaa063423980e7233e356419d83bd1c8642c432786a98d520d82858c1431aaa063403281250242138400488b11ad218dc04481ab05620afc6ae90b11ad5390e0a18d5501ce06347ae866f024a04840dd84e101d622c40b48d691c8646861738d64a33f0cec0e6823f0576085c84cc68320363d74801900b801204823aac33b028635541de818d135a35640e6823f05761d5410b469b8d760e522a8c0e505620cec1de81e7031a0a24150909904ce1a6434a869b1fde1a9435a866f1ee20d741c7855103753fb61b086a70d3526b619d81431aaa0ef41c381e7031a467c325825b215a35741e382b11aba09244d6878f03ce019480589ef03e60a847f68dc70902157c6b5519f828635046ae83c70492096c4e0519d867635428cdcc5d1aad46662038d64a32f00fc86b519587760e523e4c7130b65049e004800b024d087e10f8fc30f91265e150828b0496265a8c9c5d50bae12fc6b35191831a063c8c7cd51231b0d246af4219839e0ad412082189f7b3ef403a518b89c2458a09bc19b032235446aa813722de32aa8c4c1251aa1461e2ba8286a2b308ec7fb9158a30b158439a90d6a2f3019c06a5167866e0d247b88d509d67020c15b90029cbb04ec65580b3017e11bc19b8e5d1ace11cc23884771ac635946b59043080e35842a285672206356430c82471fa6087272ec13b195602cc05f846f025601a47598d6308f212046b28d6b1cba02346ac8fdd85a20352759c33720863bdc2108d610a8a00fc01e83471ab2091c7594e5d817a02fc19b883b1abe04e46aa83bd072a1ae480b901b1fb936de15782b51aba424c6ad483b88fe12048c18d688dd7390c6a945a9a07620ea257c06b1c4601c46ab803503a600f4019903b1ac10b9e0328471010a039c257842b1ac2014407a8d5d230212c438f86690d2a45ec25583c105d20b9c1218249051235648b38d56895f039c0328471010a12bc6ae91811b6e12c480144af895e12c60c69174895f12bc6b480f51236358413180e703660f5c0328471010a397420d86cf0da21b7c3759003087212c415585d50b520c146b585fb0795397624c843701ea11b448d82630a8a3fe479a89f71aae007411f8e5d1ab112be07a891b01ce11c429284af0dd61b448bc4db78da20a146db9177a2ee35a26dbc47107ae1b4420d8db7031e06340c58d5f1aa2354c33e83491ab2152c8c1c5fb1ad536de6db8feb9ff2355a6dbc065010a11c416a901b03663fac1e082491b6e278c6b585fb078d3fae11d825b1fd635646b591070bf6357a8bfc0850856358407a8d5d230245746aa80e708e601940c8871f22fd460615582ad055e0acc6ad8d591ad6076c12d901ca2ff45746aa8525032210ac6b080f51aba039c8be40e9855e11cc03280e9092e12446b48d65010a050c6aa81910a4a1c7c8bec66922f70f040df5179850a45de2709175827635428b7d15d00ca3574074824b007601d430c8fd322de356415781cd1d92085c6b58337092e12446b48d651b1e066c0cb8d510cfa354a8b7d15d1aba03a4125803b00ea188c37686210d3a1864366916f0a8a45c46b58497092235a46b2828509c245ce09c8d50a2e3357412580e9056645942eb8dc705ca0a2c6ad516f88de03a483e8d65092235ac2eb80c1818212d28b1c12f1aa1203e23f880f1ad145860718074a2bb10bc83dc14319553fae8b091631955030621784810e7241f420e907b1aca146c0608d688d2715e439b86930d8223a26b6cd6d1e69350612b8feb1e69)) (q (ReplayFast.packedGroup 6 0x6bc300414981c2359c239806f1ab206240a48d5501ce067c2708d69036206ac6af8d5311620aec1a091a8833f03846b381491aaa039c239819f1abe06a46a990fd00de35641578d5d033e357c0708d670292355423980e7036a32ac0378d591e86355c11f833d04b9067e0708d670292355423980e7036a32ac7fc87551aad05260708d6708e601bc6ac8143033e06940d18cab1aa635a46af80e309c21d3a070c0e11956050c6aa806f1ab209446ae82af01ca0522128c0d1071d05260378d5908f635a41288361010200246a981a7035235446af81490682107223dc47b035e354223dc1ab1aa606c46af806f1ab20d04800841d9f861072128c47f04a2358a20ec06f1ab203846558ff923350d860708cab1ff2355c0378d5900c6062431b86391eba3eec20e83611aa110760378d59035a357c19c8c5c86c303846558ff91aae01bc6ac80630312052445881a9233e357a0a4c06f1ab2062434040e180de35640708d5f035a06a46a88d5302923d74887414981c2357c0d88d690352068c6aa80df0292358c1288d53010201bc6ac80630312187c8328d5706c218da128c48308f635ac1288d6486c301bc6ac80cf056a0abc1b0414981c2357c0d48d530102068c6aa80df036235a40d68d51116201bc6ac8189019e11fc2708cfb1b063bf47ae8d5d056a187c6ad90650292355a070c0d101c235741c7c5e1097d09461f18e7c81c303846a881a11aaa037c0d38d53010206bc6b4806f1ab2034412284bf00de356415d8063031217542ed87531ad6454c34a40e180de35641a082bb031203841288d5501be3b4a070c06f1ab2193c7dd824700de35641a08189019e23dc7448f7301c2355c1b0cd5b1aba052614d814885b3177c25f41259b720a1a037c12500de3822149c0d1097d01be037812d81ca0384038d07b1aa901be03783c1077635540d18d5e80df04940378699202e0a4c7fe406f80e20494037812d1ac609546ab85610c62356c156906c825b0b641b08fdf024a01bc1c78d5f05620b8412a8289056232ac1b086dd0d6a01c40c480cf1aae04b4145833b1ab635440ed8631050606bc2a2855f0aea35a445a8d6a871f06240d681a9036235444588cf71ad10d8630c829319560b6612d81248527049412c82551aba355c0708e2280e3049412a81251aae01c470442518342067c149407184a232ac01d833700de062407080710c321ad47ef82d9025a357a16cc1ad03520a4e7aa8d50825b03841dd82b11df60e3c144828b025909460928229066e050c12b8253025635546ab8d5104a235ac149864f1ee2354c0d48d211abe1d546b142939aba355c19b806f0d7a1a741da8d5f0aa209cc750812d9ab60d943454125852604b4655812b024904b609682930342355406f805f035e35a40d38d53035a357c0378189019e01c430c861f0c42405c80f86a70d3a0b641188bf70396074c6ad8d571d423acc1378d5d090611d414483011ad6177c6b342d9852606846aa81ad1abe01bc19b83bd06c104b614980cf0192030c01d803d1aae35840e98231068e04b42d442938526049420e8d6b1aa2033c2d68d6305b2151438745ad819e1adc2b08232883b407400e8f3505273544655829323463542149cd550346357c0d28d69033e354c0678293046608c480e8545066e35ac7b88483057e193c89886bd0e2603843ac42939aaa068c6af819f1162354c0e581d303b6355c6ad829304de39ec34643a381a2395c79a4125819e35b2037c23b024a354409d806e824b08ec1d1812500dd0e8e11d80cf0462007479a806e824b04942a2823b0abe15846b58d6305b312047d48d61066e050c6aa82d91ace3fe46ab87ad135a357a16cc48107a6039c21591ab0836357c36981a903623d7445887971ad1049611d80cf0e1d01be0678cab00de36cc475406f9956017c0c480cf0a8a157c2b08d6b1ac612040378d51035a069c0d08d5f1aa6355415f808101be06f431986391ac2401438985b30baa04941188bf70396356c137828905b20c046ae41258192030c116824d068e04b42d48d5680df157c6b585611ac612042ad8cab074601bc6b481a502490e8e65580cf0462074c4754125a3463552037cd6309c235ac2a2818901a20cdc09286511eba1b5c46e874b083a107c6b38d6500de10b41e8800d00223f9c6b082bf05660ae422e8d5f1aba356c22583a30b5a448280ec0cf20394036240847d1ac61a146b24759a01a357220ec4e10839094611d825103461d646aa4ffd84b632aa128c25b1abe08ec65582510002002405680710c323f7c09942519956357c15f8ffd1aaa067c0d28d531ad2120c858803b1aae094489880e11ab942c60d28d6909060afc11d806103123ec40708e089ffb32ac6af82bf0312037c12c82551aba355c1df8e2306763ff23acc1a91aa6020412d8cab235a42c43ac91a4a16306c46b484830352354c04088b1031203440678cab01be46b477e90b11ac546b61598e08a357062415f84810cee13846b481ab1aa622c48d4c0811fcd19de6588677010600346ad841f0a8a371a8d3c29b060146960e98d56a34706cc08d8144a26303c4040818906763f9a858c0810c6a00f4821d0431ac11d660d181b11aaa1d646b450ad9e6a32aa853c5fb1ad140f60d6812e8d370d240a1869b215a359a34dc0f51ac2050c6aa83491abe) (q (ReplayFast.packedGroup 6 0xaac01685a30566357403982150177096411940738566357405b82ab005a183415b82b91ab6160c1598d5d057e357c1b08d63016e02fc05d80b1055603ac0168337063a0d242f98d51099e040c6a982570a8a08a40398cab0b5a141c6b34073837a04846b08f5d1e623a1c30f8d671aae10bc0394257846636fc11d82571aae32ac01d902e86c30d846b2848d0acf00bc2104361856e02dc21b83611ad60acc6ae8e650b090d86017856708210ade05b82ab005a0adc6b582b31aba0d84306c25904610d8605b82b71ad60ae46ad8ee3057e0eb46af42b7816e0aac075802d06c2122c24a84970922359c6b18d691aca183411c83370cba0adc6a884e10f2e3d7c14242b7805a02dc155860d047203ec07f83491abe229c15b465d885e45fc655460d8abe02da2b1c2751aa10d8615582838042009c00080d48173158c2f940b78002009c15580b70042035205bcd59057a35ac2488d65092a358c1eb84971ad2008434d8d67056a356c1578d5d0576357c05f80bb017202dc15580eb005a172c141828705360d941bc8d571aa6073427687cd0cae1974306871500761474655852506c11a6e15e8d6b0002122c6db46958afe17ca346c0310849087e15e84e10a96087a345c477090211f46b38d631aca02343a342b7856e356a340c477057e400a0c7c06300e2091c19c8f7320363acc0c7819908f5183e6ad8d5f0c323f4c1238e728bbf0c04258c29b11d501ee24a8001058e45e400c807a802335640e68d63113a1a0c3438fbb1eba1b5c00891771ab2358c0e6889d0d063d7480d8481057a018c0a18d5501ba359c038813b09623544801833d2015004624082bd0a96018c0a18d55083e003400885df1ad203746b38071096218e22efccfb22e916b6131800100ce408c2d68d6b01ea35847fc8d570bc2177c6ac81cd0c1e3cdc6b1460f81ba35a48ac889d0d0e04ec36b8d5109c2455a2efc00100ce098c81185ad1ad603746b484831e6a007c7fc8d571a82461419b869b1ac61f1c6a845ad858e409a20ec41d0aa3066c0c8847b9aa2109e09c8d54883b10bc038848100ca0ae4041871f0c32109c20e854b1ab236fc6ab803b1d3a01d220ec0830572120403280710c761b5c38f8619085e1072213c06500e218ec36b871f0c3210bc2a2841d91a21ce21f1c3b900e20f146aa81910c1e0e421d1c2c304b20c04239848f002a359483e86d50e260e8c6ad82b90af216d21d1c48f1aca41f436b8623085e01c414d80731aad09c66ad81cb04370ae485f401580e200042a2821b195610bc00a8d59058609646df8dc70ef208cc1808d571ab6125c24781cb051200ec6b58d65057215e4138868d202e093403a4015843632ac2a2847300e20194000854b1ad6125c16385d30bf615d46af825d212603546ad808903a200546a9425d857601a46a881991da5086e000814304c6355481182e71aca123c84791791ab20b1c10d4149828635541738d65091e023400081491aba423c2ee8d590437152c6b54149829206267fc82491aad05260a18d5509623fac0a18d5505ce3594033848f011a11cc0388065000203540a48d590a9635ac76182cd1abe356c1df8c86829300043d282d11ab635ac041828b20b903760378d630286355424484b1097e3fe42f08d571aba09240a18d550bc2357407285db1ad60acc2408ff91aae17540328067000203746ac87a51ab6020c145900881bb17846ae85db1ad60acc7fc8d57028635541e081cd01ca227480d869923260ba2037c00100de0374070c01f00f635741f18d65010a359c23891810286355407290eb096215742b08d6b1ab2175c031871f0782090c80940dd892642cc285852280df124c2104001831201bc6ac80e11ace01c4000825d1956050c6aa81491ad206bc0d881ab1aa2357c6a988b105760d040408fe7094203720a4c0e11ace097465581431aaa149423a807100de35640318189029235440d681a71abe354c15d80810c6e19bc20e414981c2359c23a825d195605246b180d1043606a46af84270745086e0378d5904ba32ac23d82af1aba3d0c6ab81cd1aa605246b180d1067a443c11f864f1f76086c213c545084d11ee6a98081116203846b3847500e201bc6ac8189067a3f9a12ec00101c2359c0a48d6301a210c4821400181c2359c00084711aca05240d0c6851ac503761de8d36800303846b3807104ba06846aa8001195603746af81ad1aa206c46b48525035222c46a9806f1ab20cf48878d370c9e0f047dd8d5d1e86355c0e6823f043503760708d6700e209740008cab01ba06846aa806f1ab2018c0c482bb0c6e19bc1d18d51035e35a4292841d877a06fa1d1c06f1ab203846b3807101ba062415d81491ac60d047f4823b074503760a48d6301a202146b283e3084100060708d6700e201bc6ac841d010200040048d53034e06a46a88d5f1d56037220ec1a11aaa03846b380710292358c0378d5901a210746b5855d1e72358423d82bb056a0abc6af8d5b1aba06c484d8d69220637ac292907088f703846b3807104ba01bc6ac8189212110760708d6700e205246b1806f1ab2018c0c480d1057a400c80b9103208506860708d6700e201bc6ac8189028606840d18cab1aa23c946af407181c6039c03843618286355212ec5450292358c068842684a3091c45f4149829235440dac1ad033f) (ReplayFast.packedGroup 6 0x14746b3847301d60cdc7f3451d889e0b3c230808101fe358c0098d5100e6008401380011e0603546b4846f1df911862a280ff1ac6004c6a880eb0042009c016800100e204b406a8d671aba122424282591e8235a46b2833704e9113e009802d089e04b46ae82591e820c741a6444f9abe157c6b580b1084f03fc6b184810847004c6a8808103260e1607580731fcd094e009833d1aa103fe07f80131aa2094c0ca4283858a0b2c6ae8d5b025a091467142538ac2094a137c0131aa20084013800104dd094e017825321ad09be7818d5f211e0d046ac425381fe0cdc0098d51005a034c11c8195867a356207fc567092635a40098d5108de066c2438d6700e203ac039848d1aca02147f340bf80ea001410b40b39f861f12058c0132339018e32d86bd2096195c80d81d1068209bc10b82d71fad004e01780b31ad603fc00984111ac5004e00980b31ad60b1c6ae82d11ab2090c1698d5f059a356c7398013016635ac1688d5900c603ec6a982d31abe0b346ad836903a20b1c6ae812d0162034c040807301d600bc33f901b200a3f44801827702ae11e42ba80be81ff02cc6b580ff01fa384a059c0130166357416282c10586357c6ad8d59032a19fc129854506721f12129c1950cfe004c0598d5d058635641628d5f0582356c1298d6306721d32129c01301a6108a0cac0fb1aa6004c0598d5d058a357c1608d5b06d20b0c6ac81d10162034c03980eb005e40147e8827702ae15d42bc80bf89d611446b240b38026034c07f80fd005e02cc6ac81951ac602fc86b419581f6354c00980b31ab20b3c6af82c91ab60da4058812d010201cc0ca8cab00be120431b86bb07760e4a0cac0fb1aa6004c0598d59059e357c1648d5b06d203f41c2801b1d9e357c0a18d55077e04b416a87491aae094c1e389d48167006c059823b048a42b20a9c12d0a9623147f540e5800a3ec2059c02f0aca018c09680b1002603ec6a9808101fe03f4039802f0c723eec0598d5f016203ec6a980810026034c01784211ac6152c73740b381a60b2c6ad81d1113a3d6c6b140b181f6354c0c5842680270a0c0588d59016e02c46ac80e50026356c237806301f6354c04080730166358c249848d092a35a46b28d6b032e13b42bc863b0dca054a059c0b31ace02c46ac80e50026356c237806301f6354c0408073032a35ac24b84911ad235940cb84ed07ae18ec3728577087906560e8846f01f6354c039889d0a961a1c67186d7032e06546b483d7072f123c6b240b381ca004c6ad846f0166357c0588d5901f6354c0398027090e18742448d631ad635a42a5819719c503960728cab01be109a072c0711ace050c6aa80e5025316b46ae40b7847a3574123915b1955004e23780b11ab203ec6a980730026065c0c58d691aaa125c2498489028635ac6b18d671956152c8ae8250802711bc0598d5f0162356403180fb1aa6020403986370c72400c31d8fdb1f761c4c36886e5016e35ac094848d091e12146b18d691ace152c0ca801307a622746b0823b047a35741cb85750b5e175407a830507c632aa1cbc0eb005e00b4143836502ae13ac230844e832b1ce48af412981f6354c040807308de02c46ac80630c6e3f6c31d86e5016e35ac80186d10166357c075802d1aca065414383650f9a35a42498d630a960f5c20d81291c9506566b28d6b08de020403980630c761b9480186d10c721c4c2ba815309da35a424984891ac6359c2a583d70b5e106c253843882a711bc017801b087a10ec1ea84530806358205bc46f01d600b424a84970922358c6b48d6509da1f341eb80b6816702c46ac806301f6354c04080fd00e603ac0168387032a02cc0db83971fb60a0c2378495092e124431d8d631ad2359437284ed0f9a0f5c1b4815308790e5e05980fb1aa6065404080730162356403181b70c6e0d860138021000211bc06a42b78afa17ca0dbc021004e000403880d50916359a059c0fb1aa606541c380b11ab203f403980eb0042009c01680011ad60adc03880d51ace121c24484851ac635a46b2854b09da02cc39986e3116a1d440a9c57506c2356a059c0711ace12246b484851aca13b40598fdb0e22054c28e81b7084d0ade6b5839701f6354c0408073032a02c46ac80630c0618e4389802f0c1a35a415b854b084a358a15bc073116a15d415b460d8162356403180fb1aa6020403981950c0618e47dd802f21e6358c2a583391cde317411e82471aae35747a18caa8c07120423e91991ac50ade07d8d53070e02c46ac80fd005a0d846ad8339056d0e5e6b580fb1aa606541c380b11ab2018c04080ff01fa01cc075802f005a17cc29b83611ab607441b4839704ee15e46b2860d0c6e3f6c0ab84eb1ea2180a306c02f0acb11dc2408d670d56358a1cbc08100e603ac34790051fb618cc0ab848108fa13ac6b18f671ac90d861bf8286856f1f1434186bb072d02c609480b084af096c655822984b2459205fc5650be502de21e8365230d02c607f80fd005a39dc11c4073855601cc6b5802d016e02c42af8238816301cc6b580b70abe0c7419b80731ad60d846b182b70aea02dc05f80b1055600bc00d802d046608ec12c8d5d055a0ac46ad8d5f0afe16041a485f31aca354408183d71aa608a465582531aae459c32486df0f8e101421c891b1acd08a6817803b1b66355a039c2b7016e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149404081690dd635a2074cd63028635540748d5922d6152c6ab88a320361a640ae40e9828635541738d65011a175c159806708e60194038800104b603a434e813b1aa206341e086390f5e3de43c740e9828606da05fcd631ab202fc6ab81cd01d235ac764889d1956406c0a18699036f35540aec3c10d2102fe157806500e211bc009800122d635ac24884971aca35a404283d70cba154431c871f20063eec30c86d10832462c19b80bf22d103a615782d50922359424b8d690cba0214038846f01d232ac01d916f0fd206446aa413785aa35ac2488d65092e35a432e83d7010a072c032807108de004c000821103a6076c6ab8d5b055a0a2c09b86392006387482586d10e6e106420d857b2316137c26d84e107ca35441b3918c82b7066c0ce918e82af01c416782c905a2357c6ad8d6b0332020c34041539aba022c11182250782093c19b81531abe0ac40ab828105123fb47654157866e04b40098365063209cc35c9017095d054e1e0824f23220cdc09683491aa21aa47fd412785a2157c3bc40ff8dce32aa075c5db091612fa05cc33701663564123821c81670cdc2f0825906920c148458d5e81630964346823280e73e9c6a940638586178412c8231060a0cdc8454013805e03fc6b180631aa60404081801308de120423f84791ad635a46b28505056e1142009c0b31ab202c46b480ff1ac600040098071025a02e46b38d5d01a609bc16382c10a4635ac6ad854b0f8a23f4093401381fe358c0098d51016635640588d6900c6354c0398021004e03ac0c681991aaa357c0a185fb195635ac0a9828f1ace45741238eba82a7034c7a683a702b63b72075c0131aa202cc6ac833d01d6357c0588d6902ba460a075c0131aa202cc6ac807301d60d040ab815d1ad6054c7f3415d8026354403980eb1fce03fc6b180b31ab2152c2d180b11ad2018c6a9802f010602142658d5b1aca123c28284510b0615a20abc0b31ab202c46b480631aa603fc6b1802f01a6055c04180851ab63594166850508a235ac2c1854b0ad2132a0abc013070a3542093c0631aa603fc6b184eb0a0a1d446b240b381660b3c05dc2d10bfd02ce0598cab00c6354c081802f00360084013802d04b608c4119855b063502ce07f8d630026354405980b11ad202e403980eb005a049c05d81991abe17ec6b580b300c6354c081810101fe358c01685f30ab608a41194127816235a40318d53000202146b2848f020b141429140bb80c23f9c31d8635066e1b5c00382390a8a1ce2059c0b11ad200840138001016502e60108027000201c4059c0d50912359a058c0631aa6144c05880bb066e00b40598d59059e08e40818101017217f205dc0b31ab202c416780131aa2066c07f8d6309c2018c6a98103020201cc07580bb202a020c0428d5b1aca0de477185830be502ee016812d04ae02ec6ae40b1816635640168d5f016204140968d5d0586095c05dc545017504166af80ff1ac603ac0098d5101621e5c32886d71fde02cc6ac819b09c2018c6a9810100c201cc01690151d6600346ad841f059215141a682388167094c0828d5d01fe358c0ab8d6b0a9602cc0098d510336138403980eb04ae049c80a40b381fe358c0098d5101d60b041628d5b1abe0d04059879682af04146ae80131aa2066c07f8d6309c201cc07582c7036e215c0a9c0631aa600bc0168083010a356c0ab8d64820b004c6a8819b01fe358c270807301d604b40a98cab028635540828d6b10ae00b404180851ab635940ae85811b15041609680131aa2066c07f8d6309c201cc2a5823d020905760318d5301fe358c0098d5101d60d941bc8d5f06821e5c869827282a704b40a9415789221604143815d08a1054e0098d5100e6066c769410587e6230420f406380c6054c6b581051ab2004c6a8819300e6009c00082c7036e055c8bc8ed31955055e0a98d6b002635440c9808101fe358c030807308de124424b848b0c7635946b48d670dae0f5c270865d0831018e0098d51020a356419e8d5d00c604b41b0842280c704b40a98d6b020a35640098d51032603fc6b1807301d600bc06982d3059a357c6ad834106d2018c211815708f213ac6b285cd08a1054e0828d59002635440c9808101fe358c039854b09020c7410f8d5d025a054c2138cab06820a0c6af421f863a034c07f8d63020a35640098d51032603ac00082c1058a356c6af81d106d20d0410f874d1ad219fc7e88e4f02ad0c7607f8d63020a35642a580131aa20c7419e8256863b004c6a881051ab20cf42134275a0fa359212bc0ff1ac6004c6a880eb0042009c000807101aa359c24484851ad209d46b24105805a113c082812d1aba0b0c05d410588c2004c6a88105059e357c19d8422820b14746b58081002635440c9807300c2051c22784610c6e3d7407f8d6301d600b4000823904660cdc18e82570f2e04146b38d69099e159624485228a3b02040098d51032601cc030844f08c218dc7ae80ff1ac603ac01682d104720cdc18e87971ad217ec1a6446181fe358c0108027000211bc2408fdd1ad5113e07f8d63005a113c16784610a3a08c419b883b0845147628e8d5d089e0b3c23080131aa2064c04080ff1ac60184039855f1ad6096c240825519561c7c6ab86191c451476016851d04b23d0228ec081002635440c98073089e0b3c23080ff1ac6) (ReplayFast.packedGroup 6 0x32ac1d18d69083a12c46ad40038abe35ac05b82fb0512004402580091956000c6b383a30bf9000e23780d3019a031c00090a3090a35a46b28003016502de008804b08de034c0048cab0e7e0c046b585d50bc2359c038842f016e181c3b5889d1ab203a46ab803b052a01bc30c86230d9a1bb483e84b51aca123c6b4852509c211ea05bc009195602dc6ac88eb01d3239c75140e191f635a42bc839681bb19bc1c840b381ba186480f86b50d9a03843a580b31aa103761eb80dd083e1b3c36990051eba1aec070833702b602cc8c440e19e822fdc13840b382b602cc1a482bf1abd03760048cab09c2354409c8e6d1aa9012e06980cd018e002465580010476097c12c8d571ab200ec0258d6b11461a1c7e986d70c3239b46aa806f1ace428c2428d691aca1d2c8b9406f885e4582025c009195600ec009800101d6125c6b38d6900e20a54217918b066e019200ac499086237ac44883d522c2169430c86c908710046074825f1aae08ec0378d590a8a000402582f101ba359c0088d6300f601c40048cab00be11bc249848d092a35a46b28d6b010a0af41f18d5f1a96406c883401180de356407482f101ba359c17e83b9001232ac12f8d57007608ec217801522c235a430c861f1fa619bc88383910022357a025c009195603a412f8d57007608ec0378d59021e034c23780dd1ace01c40918303051204a46b1854b0a9a152421780151ad645840708d690922186430d8d650d9a1b2433a808507ae0a140fa804b09b6138419385eb01e61644276843c8253359c0388009195600ec24a8d6b057a12346b28085092635a423780091956017c094412380e211bc0048cab04be355c01d823b0a8a017c2ee8d6b057a152c6b18407092635946b480850251043e074806f1ab21514000810f0bba0bcc6b5807b0a96358a087c38f1ace002465580e904be355c01d823b00de35642a28001021e358c0368f3921263584153843106064584162860e821f0e3c6b38009195603a412f8d57007608ec0378d590a8a00042a5842f002a35ac8b08d69021e186415386cd2126426c0348d651aa2138414240e980de356407480f51ad6152c6b181231ace178479b412381d203d46b5806f1ab2152c6b18545080e359423e808500da0af40048cab00be000403881230582424c17f8493053635a46ab8241007604a62a88fb0824701c407480f51ad601bc6ac854b1ac615142038d65001232ac6ad810521123582082c47d08620f5487686e881eb1774163830481d301bc6ac854501d217542ee85e105ea0bec6b58d67057a152c6b1807100021a2c1dc80091956017c03d8407092635946b4808507c6357c0ce86370c761aec36083930b6223a41b2857521b2356a074c5450ae5038612081cd007645840fb867b0c4101ee036807b01a903762a2800101d635ac2a58d63090e1d1c03dc02b21ad01be2a2825900de427c6b3406f8a8a09646e38d5b000201ec6b582c30ef201bc6b1800919563994217841d1ad2123c2c58d650af200246558dbf1aae09641268a0480f709648a7873e80df0b0c0584065a25200ec7de406183be08ca001c0091956004c001803d007635846ab8ea303a616a419b83470ac500461e28d54801b0a2c17240098286355409d8d5100c2063406e8d6700e2003411d826304b609846ae8d591aae46041e0833d18ba1a0c80d8fbb1eba19bc34c812102ba0ba400484a30c71003606e8d6700e2050c6aa813b1aa2063403080111aba46040328d6b001a358c2ae8e7d080e03846b28d691b1e14948be400d80ca35ac06e8d67028635541738d65092204ec6a88001001a13846b4806f010204146a9406f802235748c0813b1aa201840a18d55031a03746b3807108e6400c7f7800d09c235a40328d6b05ce359424880010a4614142fd88b10266357a006c1431aaa04ec6a880dd1ace01c40088d5d230211cc0c6800d229610ac339400d802235748c0813b1aa203746b38473028635540c68071196201946b582e71aca12440418009001a356c091841f059a16047f785450ba619b40a48e431ad101960088d5d00de358c06e8d6700ca356411e80bf01d101be06e8d6708ee00446ae918100e2050c6aa813b1aa2063403083c100de35a4292815d0ce219a434e871f0d22020c00482431ab634dc6ac833717ed00460a18d55204603746b38071027635440c6806100f635ac23b8f431e6a355c00f80111ac646146ac833d057a426462e401181ba359c09d8d5108120194407801080f703746b381431aaa000403d80f52342358a06ec12901d635ac09d8d510286355406e8d6909063fe46ab818d00c2019c000812d2302055c0c4825b1ab20cf462e919f2036357c8b6900283133cd400f86aa82af460409680eb1ad604ec6a881431aaa03746b48483031a358c0ab84e1003a01446588d6122ae0f4c6ac841f04b6151433b833704690576096917a82af03ac6b58ff91aae3cd411d825b002103d624882c722f1019612d84090276354403286d101ea35747d48d6102ae151439a818901d1055e239842b0d2d03d623980f51e8635046b08d57066e10ac1e9880f0a8e106a032c13b1aa2096c0a18d5505ce359404680650002055c0ae8d5d22f23d0c6a087351aae15143aa85071abd057633681431aaa04ec6a8818d08e60194038801305660f048bd90030376)) (q (ReplayFast.packedGroup 6 0x24655842f0006001c6ac82af048a04b400682171fa6004630c8078801b001c19c8d58800f000c0048cab00220aac1688d6b006a359c0318d63001a15141278006801b00246558003025a004415582d11ad60b246ad82cf1abe00d46b380631ac610bc0068d5705aa45940388d61007a093c004804b1955018e01a8d6700220b3c6af82c91ab60b446b582ab01a6000c096800919561f042b08d61080e00f42188d6500ca0412025c06f0c420eec34e8690800f0b540048cab22ca175c0318006801b020c02f803b04960a2c0e780750c32188480f869d0e6e40fc00682e10716169c38f4035806a3d4c6b1403580220b246ad8083059e357c1688d6b0556000c09680091956017c240804b006a359443183dd08ba3cc42ba84030e62017431c8d5720961cda01ac011059e357c1648d5b05a235ac001812d05aa15e401a823b04aa0eec6cf403580220b246ad82d11ad6012c01a848101a6000c0388d571e021a4a038c1d300ba442c057404b80220b3c6af82c91ab60aac00180091956358401e842d009601960968009195608ec12a80751aae18841dd828b1f95012e0048cab1ac210b401a80110592356c00182d5009602bc4cb8d56809700246558d61085a004416882cf1abe000c12783bb1d62278a01ac01105a235ac24082c9059e357c15580d3018a01ac001812d001232ac2a2855b044e08bc115804b1aca01946b0803d07a610b401a829880cb01948508862809735ac2408d5b01060b540048cab086e15e42c6803513a228142168d610096355c150828b134d012e09680091956017c009805d0b52082c10483130512277c1dd838d1f6900d6004824f195500460358003001232ac00080111ace3fcc6b2804b1ac6093c01a404b8022359c0358001090e03540158561013900d60088d6700d6000c0008437006a35a424487a501aa356c0758d6b0af23d240758d5b025a175403b85891aae09543d540358022359c00180eb1ad6154415983d708f2021409680091956017c0098001200618e436886bd006a1d2c20f8d5123160d2419b91951abd00d6159812d001232ac02f83f10c3215146d98e231aad004600182d5001232ac0088d63009615142af8d6b22ca0acc2eb8063049e001e0968009195601bc01a800700761ce46ab86d503a61a74104828905c9018e2eb8473001232ac217812d0c32188c36686ed0181012e0088d6300060b540048cab000236cc6ab803b049601bc310869d22e2012c11981370ef1012e0088d6300060b546d98d57001232ac125803b00de188434e91711ad604b41b585d5001a356c0258630801b0ab4006404b80d6000c16a8009195600043d2815322de3552008c003025a0024655805f0ac221fc8758d571ad200ec1258475002235ac34682b30472056c2038d65010a3ec2008c5610002125403d40039aba000c0088d59058615840584011801232ac123804b1ace3574001806d00220024655800100e2355c0318d5b198a19fc80280b70166359404680d5058e0b146b58d5f08ee063a059c0711aae018c6ad8d5d0022331433f9005016e02cc0258d67000601b40048cab000210dc238818f1abe0b1406a87a70ab215742c68d6b0af21eaa05bc1d1056a020c059804b1ace357400180091956017c069846f0926123424a818f1ad235946b58d5f04360f8c82840638166012c6b38d5d000601b40048cab0002424c0318e87091a17546b08d65007a10c444840718096359c6ae800300da00440048cab000201c2059c04b1ace3574001806d0022002465580010476097c12c8d571ab201c603886191fa608644518d5b1ad612548494071801232ac0389064809735742f08f370007000c1c7804a80cb117425d404b8006358c00880011ace012c6b280651ab6022c8478d59001232ac83e86d70c4610bc038915080cb099c0258d651ac600246558d67085e000c00080651ab209647328127211e163443a8d6a80cb00440048cab20fa1b547dd82471989012e6b18d6708e60024655842f00e2000c0088001011a423c6ac804b016e01940598d5a80cb00440048cab00020b048498303060a01a414d823b1aa2355c19e8064816f000c000808d211e35646b180710022002465580f31ad60b1c06a8023016e356c2c08287073e09746af40b788e60024655842f00e202ce15a825080c70b048d3404b80060004046908f1ab2359c6b180091956177406f8d6a8007358c00880d3009602dc00180f520ce0c146b58d670baa018c6ac856b229d018e144846f001232ac15e80b30482355c14d8d5b083a074407040038022002465583b9000635640748d550172359c0798d6b092e018c6b480dd0da503ce0048cab01bf0af412380b28173002465580e91aaa037c23780d3019a031c02f8013000203ac85184850d3635ac6b48d650322021480186390da2406c35e8db10e96462c05c8d5081d30ee406980cd018e00246558001078a357c12382bb067241e434186870d761b5c0318d6b0166359c8518d69033a0e52059c009195601c47034063801232ac075849104ea359a001c0b705f60044025846f01a603340638009195600048a7855f1ad6000c0598d67214612146b48d6501e6056c11680e91aaa177c1e28d5b1abe0ae42bc85b50d7e018a079cbf71d460a9a074c0091956037c0de8d6108ca1302059c0b70012) (ReplayFast.packedGroup 6 0xac64a6894b1292251c15889510ad6255425582b31ede1bc438c85270a26253c889859112a50ac64a58949128e17d420982b712aa15c4484894f05620fec120c52f0dea1c9436d872d0a8610d41208552856f25344a58949128e104c255826305670fec4a742b19292251c779894a855f00242488516855b002413f864506fa13fc34485f2831b3adc672818d19a10a6613f82a4852f07fc19a429589221fc2145c08b1d710a160d4837722910a0e1e48007079d09de29781ef0a8509d60d688ee84e717fc877860084e3068c1e282c51c1e0eda0b3c167030d09be0c3850d2195059e286816684c73dbc36c843284bb03cc2b4425b8992145438142578c2a1762129c357166d094670f8f8a849716e42fe42458a26439a11ed0190e2e439a11bcedb131d08d6017801f023108be5d2859d176508ae0a584c7045340a46fa422780260b3c7534225954624bc0848b2e81af035c70c4223871237d210fd1491eee057a10dc59715e9086650685971421085e58c892703722b42108cbab128a0424562420d970a16445c441f797fe07d62c88c0483b7387c19541258be2049207ec0fd20790596080816483a33f1c7bd41cfa28644fa04cc0d90131072e17d82a2834f01fc6f94167834e059a01ac505006906f602c86c281ef0164106404b835603dc0be804a83770b3c11b41939f56143c5958193164506de00f80be832724ac5868b1d03262b54573856b164e06dc28981bb21cd06de20985f50bfa168c0c881b70e5506ee38c81b78de23bcc580419d8bf2104c29782130aa5064e5958b2303261ff43ff8ec6832715ac59381930bea2c320c9cb270326067455941a19d621774882419d95ce2c041fd8b0d08263dfc289875e83272c34561830d164e14bc0ce892b163a0684308872f0dde1c243cf8b150a16064c57941a1898a2c020cec50f1f55066e28f8204833306cc2d541978bf2104c3ef41959c060c641d68f3e83273f0458041918a5e153a0b9c10902e5063e24582d880df01bc43541898a4217f20bdc15b01a905760ad80d50a4236020adc51f1c19055e2e3821482ab14dc29d8286811f023c6b98d7082a738a47c4414f869a0d3c16780608293099409dc2cf047104de7d18655114904ce2c88a7e80cb0e9403240ff81fe1802096cf9b05c6045c8574129933a15c454740e781ce3f9a093d05718460fe46244123831a189a087c52f0bea17aa085c55f115d04162e785fc81ff0f2c1e490ef0bfd03ee35687070bd20dba07acd3b08ae34e206fc64d1c49030606080df1419023e0478d731bfe0a5c7084043806e01040218d0281e700fc21040e9859e36ba072cae301c32b641fe8ada81bf36f406083f71401037602d809a81833a546de40bf8a16114423640bd85be180205cce591b120a4472f40b781860722059c3110efa418a058c0f702c102be1c48f270c2e0f0a04ec4431c6101ee016801b041101e613f82a680ef0e7c82240758b7217fa039c0fb069901c62de8ddc80df238c171406586220b8c7cd83c9069601646e04063811a123c6944035835640e200ac1ab1f4d004e2f8834c801b104c2aa400b85ee0f3a004c27f0b15001e1698d32800706a48704001801a358c0058001092615446b44001801a358c0048cab000e356400580031aa206646af800100da23646ad80650c3200167e9810a8007018c6b38035001a358c0368003000e35641578009195609140098001025e0cdc03286191fa63dcc10b821d1ab600142a2808b080e3ce406a8d651ac20b3400a8d6a80cb018c6b3800d1ac600246558003000e356412280652085002e0318d67006a00346b1806d0006001c6ac82af001232ac122812d000201c46ad806f1ac200f421880650fd21864042800b1fa6359410b848d11b20ce46af406f801a358c1ed800d1ac610840068d63091a359404284250a8a01ba038c0631ace00d40068d630006001c6ac82af001232ac122812d00be020c6718db520061514389901700ca35841ed8407082235946b585790bae16c2032c03d08624582031c0eb001a358c03880631aca35ac0068d63090e0004036807500ca23646ad8579000e35640e8803500060abc0048cab048a004c662867f0d0e401436f86c104ee16bc1b285d50976114c21d84eb029e01ca03ac0631aca0214037800d1ac601c62a28ef680df00d400180071ab20abc0048cab048a04b402f80e51f7101966af819d1ad243ac7d28f4880c700340d04035a01a35ac0068d6300231574690400d8026000400680bd00223974097400d80260004006833722c600340038194801b001c6ac800d1ace00d40048cab00060914157821d0d0e1b04031812d01d635ac45f842d1ac205546ab85031aaa04e46a8819b1ad23d242ea85b280c7001c6ac800d1ace00d400182af001232ac122812d00260004008812f066e449a01ac54b01d635aa008c003000e356400480fe801b102400180071ab20abc0048cab048a04b40008ec9017e10bc2398d6b001a356c04582cd01aa01a46a880630eb60042006c0071ab200246558003048a3b246b58409017e00346af82d3006a018c6a8860b0112354c0cb90a680c7004c0008193033606346a98d691aaa05ec025c4f902c100d60038d59010611cc0048cab085e000c1578245025a004602f8010801b001c6ac81d10019004638f8010801b))) (q (q (ReplayFast.packedGroup 6 0x102628a89fa87b7102400b876d05c607f42c8896100df16e4735806e80d315c42b583db00d22ef21edc4c707460f6c5e18b3513c6251c1f2c52f061a17dc1098775205a0f921edc3db16a20d6450143db898e14bc20e814b083e2d341ed823c883f0c342fb90ff04451076485835912610e465cf8b9b17162e744a084c707222cb41c586f10e3216448738ba10837144c12543918ae20e4220cc50f023510461ad89fe88170d6c50044098b3e247a203c59f14b5100e874807487fb005c6f882fb1dca0ea4874862521890fce2cf8a7a87e308f428a8adc87af0a1c6c582cb0bfd04ce2cf8132829b0e340a6811b07ae30cc5d1801710f2143c4b18c3b185a03fc28a8387074a08ac5aa43e38e5e1abc6fa43d7823605341eb850f0b2e0e4a1edc51516910e4e00b8c2f10e2257461a84c7069603fc0a58b4f070e0e4c11443d78b2e2e7a12bc2f7052e04fc1e7414d871a046c12b814c87ab165c2cf8a8084af095c28783a30b2e2f1c4b18c3b029608f428a8c2c87472f044ae8c35029608f41c9c515184d05360a68b9e87230d644eb438d871a308a1c7c59118410e362cb8c1c86df165c5e3414d8b2e2e8a08dc10d023605341b78c130b22303a1c2c4c9182d0dbe086811b029a16741b3414d8b72377c03a85fd00ce0b3c233848906a5046e086811b180e303c1b58c0b098e16e41b780750bfa30440d880670a5e0b2c1db801710ba16e42fe80750362019c1658513070e0dbc6088b97181630242fa814d1c020c2c67c82e315b10b3e16581e3059e3eca08dc11b0b3a307208dc10d0b3a046c1b7836682370d9c61e8c2f0b7217f42b8806704ce371c08d85f5184d046e2dc85fd0a2601d40d88387173e131c1c2811b029a0db429686b10b0a1c2c277411b8a26131c183830b15c60d3c08d8c2709ca1bf4378838ba0561352033ce3100ce18f21c2c387173e2d3c1db830d05960534296863c86df3e942df85370b6e3cf4167856d22410dae2c88c12829b1cbc0a686af086e0db41338e3086cf164c61f4353802e43d21a5c01722290d260169036859f42f41678e0c852b06b405e410d81ea043212bcc2f0b2e30ca086cc150b2e303a07ac5990b3a3102022c017008903be08880ca819b171c40e40cb802e41da064c01703f6417c29e82ba80d7012c1c1406993fa0d645a540678a7a1efa012c3a51bb5008e1bc8162804303d465d4017821a144c26e8021019601ac01283531c2a0cd403383cf0bfa0b5400b83910b46102c2b780470696008c6fc83930a160dbc19e838500d221da033c353004204fc19a401780ce043428985fd0e7e043428985fd0b46032c16a835305f6005c011c021066a041c26e80c91176237c44f84ab00463e22064c021021a0cd408384dd0a2a22644668f8b0956008e12b86f4802f142c010832f0be2009400b85fd00460e3a033c35300420cbc08685130be2137401280170f2221841b385150bfa219439f838f0a16008e14a8ccb054d00861a98e150042206406480cd10c22264065806b00ce005c0118e330ae2231c104879b07f60bec6bd40cd8baa385446540c990c2137406688cd097e12ac6be833d1c660e4a036c42d1da101a62558ed0804313741c5810d0a260334036806b00ce009428a86010bfa102c719834b07261384064802106d60d240349031017e0e146d3406980da01ac03480670eba382c1278d128193032c00b80230ae216e47ba85dd04120a94053850b11a6164446d4021821a032c71985130bfa102c1c584dd072e0d2c1c984e1019200840af85150a36385419283b900da005c2b9823b071a097c1b183a3014a0f3c35184ab027e3f446dd8de901de39421e9c5331dfd048e01d8122874721dc414439380da01a40338dfd19b60e4c71543979f2204fc7cf436786ce091c6ce4395885a3a0a1c5c0cb00d2019c0e3838a871b032c035806705ee0e321c9c43119b90dae2b7834906d50e4631680ca871f032c06480210a121434799815e871b07fc132438b822a05121a6cfa3029644f432f40cb869a032a1b4c33d1d79032e06585710ade0da4412836f90162084066806d004a005c40c8405102612fc3fc8da486d3032c2b78571069621dc06585710ade0d2c066806d00d601a42cb88ed118e137425f8786869721bc43084dd021a14542ce88650a16216a065c025002e0d2c20280cb0ad60c141a480cd097e0da41b5434b869615cc08685130bfa16e41b7836a870b222443d885e86df0d644108591104d0dae3d085910f510da61a5806d00ce0d6440587f91c5e34aa1b3c0671b3a08fc1b0c2431a010d2e427834b0b2e21621a5c841004a005c2b58571109e21543c68843080a0fec1a58807069b38541a9434b80da01ac1098ecd0826211a1a4c06d00d60d1e29b83418b8e15a218ec39f1f8e3b1a18dca9d0b423162181c14b1f2d0bd671f833d1bdd09c67a1827102890bce2c2858b059a4102092c2cb02490ba62cf8a6685cf371c75a416f836217f20b5c16b02de05b46e8416b800205ac6c840e581ca2bf41fb8aee85cb2fc45fc851517d10b7e3a2810903b50b666dd8f1b08b23c4a169c07f010a3612168c5f3059f140424790bc85930c441a642c389922f4a160c3bd0782385a15fc08d056601ba15dc5f3056f133c266803285670fa43be40df8c9a037c6bb845b1c59043e0f7869f021d) (ReplayFast.packedGroup 6 0x11ce23981ca88a30c4c2288f908913122452f859114c512262ca859f1705116e53a845a805f00bc201411b85f6046a243c4730545121618582de89070fdc62c447f819e3c5a23ec3b50b8111ee48489d5029627aa0a7c5ef029d0ece1d9906a88f3042458344778372425a23ad02107d511ce78582a488e312dc06a446581a20722230c031003e0822009c01300c1078e0f1858888bb04e41a7412b82560d4221ec2a3087a0a92137c01b013e09ba22dcfd917f911663af84971d6106562e885cf01a903261d680c90329115e2cd8a9883b7131408481db09a911561888f9b08a30d9c197444f888e0022114c4c9045110f602a820a88770c640d5837e884f148c05e442386b62b8a1bdc39f0ebe3ac41bd866a859f1dcc279406780ea17f41678066883f0bc406a43cd9c6a17fa064c0c917dd0dae1c8836b0bfd0e460d88f17076d0dae2fd8e35019e3cea175c2eb01a90ab600b85fe851711b47f1835284bb0f141394021804222a422a845b197d08f61d28d1b080d070e18282a080df17f487d806f0179000e05e80030c01068689d80f2829b17b42f8825c80df03442e9406580ca0c74037411b873e3f1c1e681c3021f0fcc2ff406f821e2ee460e806f00ca15c44fc823d0a1e142c0ca8359168d043e0878bc100de019408d8591178a142c2b8814c8237043c08d413387620352087c06500de043c09985710722142c2b8850f029a1644615819312c230e4618810903720ab47c4414da0de16e46ef803500ea17f41d8814c821f01bc09985710722043c2ce836a829b107c291413380de15c4032814d0a160dbc79d83ad0342194c837828b083e148c2fe85b90265107e86a8410851715c4032850b06de3cec1d681a1006a16445a98359140906865008359169d053603780650516068401a814c851701bc0328c0f0b42164c53e8035187d005e00b828a8577005c15d42b7802e0ada18ec01706390afe00b82be8507005c14141bd802e06f2139c01704e5107600b8ec682bb005c0ae40ff802e03fa031c01700c5106e00b8e808833005c83440b3802e02ca038c01700e1001e00b80068823005c700440d802e3602205c01721bd102600b900e85db005c1764407802e43a2201c01710d50fce00b862487e3005c7c043e7802e42321f2c017218d0e6e00b839a87c7005c85b43db802e3eba1d1c01709790e4e00b88d8871f005c666438d802e18a21c5c01707cd0a3e00b828e870b005c7614367802e1d5a06ac01701a900ce00b8032828f16e40a340358b72145c13f85ef1c620e0c01a85fc855b3e344524173837222920a3c27f00ce17f2087c59d15b101be037838c81eb0c4c73c406f86ce019408780f518822ba41ea806f04fe329c81240f58b2e03d40878065186a25745718e9903720ab43318173028e380c7e442ad8de63e24613410f81ea01941898653021e31047c88111022e16446218045055a0f52087c597021d0dbe18983b121ba1802087c0f512ba30d40328313184e3e440838f890df238842c7840d04fe30fa07ac50f01ea043a1b5c35b13ed043e287810e86cf0dbc5e0411b82362f020c4c0450a2d04362cb8c2c80df16442cb8c4280cb0624032850b021a01bc0a680170336377c2014189802e01bc0868065033621c487a406f80de30740868065071e027411e406f80ca04340c4806f0a16053400b850b033616e46ef80750bfa144c29084f509ee0d9c7188fb3059618a41db85e309320dac08d84c50a4e167438c89570de2394c1c58ad886d7167460443678b3a3032037cc2700ca142c6078367021a15ac61e85f500ca01bc0c48c35098a25745e085b900ea17f4289852109ee439c71885850e320b2c29686f1076e0e2c2628ae31d320c2c0a941898a1a01920bdc30b098a200204ec0170b72377c04e82e9031209ec0bd42e98b72110c04e81e3059601d211ec59d180d06862cf8a78829b16741b5410d821a142c03240f58b2e03d208dc59d176d03d607a8c14821f03d4607406f973e01942ce850b172d01a618880f280cb046c0a680690ae2143c11e856b00de019460c8c1d13f225645a38c1f070a0f92032c06f02360534034823d00ca0684087423d874a3ac42ee83c8834315c42b581a115be2d2c1ab89fc8343143c174823d098e06841f2835715c908f6263857113fe242c2b58a030a5e17dc204877483430d5c490410f802e15c44388ae314020d5c0d08b4e80cb143c1c9810f074a3b94032410f802e15ac2b8826d01fe0e1c087859f07fa29ea087c56b0a1e043c61b8b5112be106c115410f898e14bc11e814b021e0ba61fe8406847b143c2cf83fd123d043e18685f707c501be0a6806902362e7c1fe82e880d3046c0a6806918322e645dc806f0a1e25642b889f906b22d1c60d81b91f36041c09b8c1680df2b6c2b8835b13f101a60a6841900d201bc2b8810f177a2b7c1ad89fc821f15c4263823d17822b1c4a389e30ad604241858bc3021e2eea11ec57107460f6c0a583f106b608f21edc41115c10e8e2b8892106b6242a1c8c40b15c501be5c58ab70ae20d6c4eb40698832046c0a6839100d20e8c61783f3002e21a417181fd0b2201bc61843a3898e0e8c1ed8bbf128e2eec3cf87090de60e2a20dc51518510f6e1ed814b098e0e2c7cd86ef0df2041c7c186670b2213c48a3841b187108f60a589ff047a)) (q (ReplayFast.packedGroup 6 0x3c406b800f0a4a0cf46704059800a001c246825f079e095422e8269019614f40ff83c90ade07ec09f83311f2217c428e8f2900b245342c54059800a14f41f6844708821442003c0bf000a0364003832f066a3d642f78315027e0f3c2d585dd21a2161a003c059038a04fc7cd83311f2244ac2f780710b0a161c0038cf90bc501661e780430b56177402c811101f33a1402240d98ae6036419785ef000a03e4342855d0b0903e606c833515420cbc18a82e320c217bc1a0800481b30e5c06c40f19a7a35346a240e3895e2d6a06dc2cd050101162c38589011a011206cc0d901c600142b98537079204fc7cd83310be2169c06d83a30406121c65b80e78b1611041f140e3800a33e40e2813f1f360cc475185ef01c61cfc2c691230ae5038e1018ee10b0e15cc04685c905d903661e78cf9000a0f2c0218573058a0cb429b85f3060214dc207836707d2162a04cc2fd0ada159a021c0e30795001e22f90e4800b001c0028ff9066a013409e862d1e69001600385710009003e0c686a10d4a3f7c33680d90a8d001600383b9064a15ac07c82e3065e3d6419a85f1062e0c548958107022e04fc55081350fca00cc2d583cf024a0a142ee85e1014a14740028065034e0f441dc804307de0ffc1ee84530a16003c04c84f509b21bbc37d81fd047e091c6738cff19aa34246788eaf031a03c415a833d01cd07f65148a3b148a28cc26281f98a2a3e7204cc3b9047a11bc21c86e10dca1a94317836303f233cc65a8cfd013233a20fcc24d0555010e01f84f5007a1604021803707f608fc2ba89a6800b14740328591000903e600380f9079e0f2409f8f9b1f2244ac0e281cd874e1042098c46d150903e6003856b026203e47c881cd225607e403d821d04e60f2a07cc0070ad604c402c832d1542082401881d9047a17cc0cd80f88263001c17d8df10b5607f41018ee5027e100c19885f10bde049423985ad054a11a4231846700db34841f6405b8ac602fa01fc06d007d001e12b805b066a0cbc09f85ef0be2001c2b983cb0b4e0aec1a9405b8262016c8408573080a14e4015809b062207e42588568826304c454d41cd9f360c444738135069d04c600381fd040615cc09884f103f20aec20181cd01fe14e419883a7075217c42d380d4839b080c0fe832d022204fc1e790310836073215dc8f30b2e240a10ed03d04e107e67518fad0791073615d851108da1a14788856881af0d7487186a119ae41fc675400784ae001c05fcff70ab5001e12b80070ae50106127824d048e3a32002c00500860f742bb80bf039a08fc1b186a30d4219d47ef81f90082154205fcd071a1615e467f40438b0200fc0218037039a08fc0fc867906c500de6828d090856340a002c03d07ba087406b8363006e00ec3508d6f1b2a00146c9403d8b06035c01b803b007900fe05f8d16800f00fc00342ab9d1e10bc749403f9bda12c2003c007066a095c01f8aa0843b09341238e971d1615e4748403f865e17bc2f882e3223e169c778802b080d001e003803f1e5617fc16390451bda035201fc03f00c902fe688842b1a2500fe2d28007078a038c1968107058a40c416a82570602080c01f8557031e168c04d85f30986173c258802b043a02fc170873b05561762170c6f10b221354456403f800e095c1e280e3022216941968131007d0aae25384ab110d08762c888f8812b163c27f403f858a0c0410181fd1f5a00fc07985691bda106a01fc0c71eae106c01f809481c70cc407e8144800f169412b83cf079204fc198812500ca0f3c09f833107923e447cd85f10bde036c2d685a704060a247d684f1027207142a283b9064a0a9404380a70716001c15584630a92038c12782470afa3b12071c3630d421a943538fd30d32187c10e854d0862038c1708ebe843b1d0c10e833d22a915367628e691bb115262a485770a9a16bc12190c31a5a15e468e45af89fe12ac51b83fb142d16b61ff85a988d60a922d3c0c70b4d036e7d680db0122007c2d380071de1169e25885fd092644822d2c2570ae5160e123806d80da10c42178ecc80db01b476a4581997633042158cbc8afb10c475f445d862211722bdcd250856349a2bbcd0d1a2915d668f82911a05152668f8d3f0af234e20dfc431085a38aa06bc3630d4e187c73680d70a91036606c81be8acf05241e4405b80b6017419a456384c2156e0a08334807b00f46cb4551995a32d48878cae8a9b353c6a385791a4515266c8842f1b19151e6698cf3221e339229dc5ef07d914768758d210bf9145e39486ee812b15a48908ea30129141e6508c83082630ea282c41307b1140e6308bab0f3e319a27fc591148513d65b48a1d042631d2278cf4901d617f212bc257153513be37885150c8113b625384de89c30fdc13144df87ee1376209826289b716442c98b5a899f362c09285fe899b16542c78a56897b165c5ee42c397be0b0a058c38306fa02c225dca410b2e292225ac4a515e9126e7a883ea88773eb45fb849a875712ac62840ef862603ba1a2c3ab087508f61cf823c804706a401142d381020b4a092c375024903f61a280fc80bf017c7d844099f8e10221e9c5f507a512c62e78352895f0fec5ab44a3897e11b21c7c3b1075e0e3a161c2c317a1032e1f18403005a032a14fc29f015103be0778f90891b08046a4448b86122cca1dfc3bf1ec1) (ReplayFast.packedGroup 6 0x9fc03c80a1056a021c1ed840906fa0e3c168843f0b1110e62978fe48737165c2cf8a56855f12cc157839a881f16440c943f18616122a1ecc59f149d0bc610d82f0879b167c2ce8a4c85e32c942cc8aee839f0bc40e780d4878b0c2c0ed41e183c2133a1ccc00708750ad629e82b484e33e44138439785f611ca1bdc37b18ad0d9e2ce8af4845f165c117421b8b3a086a004c009055e1122134c3991dc9096612c826886c70d9c1b14395a2763c3a1b6c3ad0bfe3f541e642e7875a0b9c653414f8bda053a1b5cb05029624921b4c38722190d9e2ce859f13310d8e4d185a114190d761a781351f3502ce15b80b286a70d240ef41c38116021c06281c28603148c17f80c708210bf62dc83951c610bce889850102ad0b9629b913685b7044408b803285a317342e580d4853f015414f42cd878a166462842bb874e43da155c5990b2e2f2a0b2c16513990a5e2e3839502ad088e2e38157222617fc24783a90a4508762cd8597134508662988533147d08062638a2083ff404411141f98b2e2daa0cfc19f03f107f62cb8a1e83f3290c2cc8a0c833f167410c417383360d4a0b8c9ef0b3a27920b2c59d138503e64d0899f133a1e7c4c940f180f603e2003c56f000d03be29b911305a2055a039c30106d101b605783c10635001e003806d1f4201ca036c007062643e42b8806d153501be2c88ca280db001c7c8836f22363d6412f80650a3a15c408381e7062643e4329806d000a143c2858f3b01de04fc29e8e6b0be617ec261834100de135437a86ef0de21c9437d871901e20fec2a1852f071503c6078859b192a262c6448173193903c65488a8d153207e454a406f80de036e2cb80c98b3e2a2a037c97118d2317c6398a8903720b6c3c5400780da143c00383111f3604d41cb4007800e01b400285710a160dac037400780da001c3158571019102be69580f10af5001e03680050ae2147403280db03fe43e46f3850b052e0c1c18a831702ca041c08b8141026a02ec00380e700660994166826705aa0fbc0b880af0586165c5f482e519b2300a057c3910b4601940cf859703fa02bc26c86ef0df24044363836d078606e44a240af92e62dac5d581b9015d07f66508b7f18da141c29785f7210e0f620cfc3870c02144c2cb840f05fa439c38c86f10e0e136428141718722168c0b88bff17ae2fcc5f18bfb095613720b8c171070e07f4362873b07860fb41b686af0de60aac26c85d9095631a20b8c6010a2605c40fe87190e760d8c1b686af0de60aac26c85d9095608720b8c171033e07ee25585270e3a17620cfc35d176505c61b38bae81b715c403680c981b607ea039c2e3040218ac18983ad1c0601cc06440b184fe02c2054c12f207a067a036c171015201b417981ff21f20a5c18a84cf05750bce05485711535098687d85d2815301b489c806d1f4201b433085ef0be2123408a89b5000a098428682f3072202347f180a90b9a0fc47e6440f97622fe41c48b7e8757129c1d54171862605c211cc2950c0101b61f482390222045c09d90f9062a379c01983ff00d90f262dc83c900e9100e3218f2687db2e4c5d781b912850e5e1cb834e872317f41c885fe87d315c43db42398ae20a5c1424171a1f204ee2b88284800305c46e28000817708e409d80ba841f3cb410785fe87c70b2c2c385890a7a11221eec16307a306a40d58600879336bc2fe43c5993a167462943a3a07638121cbc25505c50e5627b85fc81933d64329831101910e2e2cb859f153d0e161c285970b3e29aa1c2ca690b362eca1b4cc9d0b362a521b3c38916f50d8e5d7894321ce2e4a033c5b900cd0d761c48b8486830d042cd859f17fd0d0653b859714e10c6e67a8cc308620e52180c59f0b2e2a5a17ec98d131625cc426897a85eb119425f42ed825e0512160c2c107820da2170cdf7067a3982166c5f10a750aee0c282a68133026401f421d843a2e9a036d0f90bde17c4288844700da16120fec6ad0de20db426c8ba883f70cd419781170be217bc15d40db840207ec00380db0bde14f419880dd03fa100a06dc58b01b6161215dc00705e5039e2f780e6856b11042c542ab98e63e2c64a4285850a166c2cc859715050a1618d859d0b3e2a1a140c4ab16b900e66f28ed11c4e00e469d4273890631ca134cc6907ee314212cc3f907f6311212bcc6d0b2e31a210ecb6318c625bc0a582f48413165c5bd41fd810e023406384a2812b025425d41bf837e09341238e92838b165c4e641bf9a1208fc68b418d8ca611420b6c42d1d5904f602e8646819704f4065842d08623c3209ecf091a5e10bc78240d79126135c21681710002035c0b68dc2824b37846f2842d1bd103c6218842f1de903666648cce81af372c2168dcc8087010c25284ab1421010e51e84a71415001606b8043000a0cd47a1826a81af04540024043800a071c08a8042819734c42158d3481330cf4038ccdb037e366c66e4059818a0c0201ec03f0486160c6938d2b08563492007c583006d001602d8004800f023422080ca800b001c02c82e3065e0c5404c800700b20b8c1978315000a15bc2b3400580b20cd409a813f000e096417b848d014a3d64197831521a20b8c13483e3062e17bc11d800507720c94278856f07960a1428e803d070a01c4007806480e30f942c5403d8b1a11141a9400f807e00f41b1858119ea)))) (q (q (q (ReplayFast.packedGroup 6 0x262a096c571004a15bc0398457026204b407a41318b362a32096c0650956104c13183f71bc61454096859b0a162a0a096c59b152103d62cd8a888163163c5fe409d848e08fc1268cf2811708fc01f406184660d24030406f8a7a113c0584059a10a0b9a022c1b302f10096012806f005200640628045062202742b58233069e04d48858332808b01bc0628019005200941058045011601642b58f350466010471b90da811701bc012879d00de00943cc80590ad61e4c09487a680b30114012806f0416070c1cd4045804a01bc10580c5011a021c01580270032022c0148f35080a03d402c8df10ad608cc02085dd0bc20114098405980de009421f806f011a0064012857301ea3cd4105802700b209ac02081190abe085418c82b50b221dfa07ac59f087e1e12077c55f1d6102760378025228a15ca037c12d004a02747cd82e303fa03d47cd82e303fa11541888135069e03bc2cb817b00dd07f62b5814e82f7157c22040f5825a0274171845500623e6c08b8111020e3e841888025026a0d3c07780b302f6165c07a908709aa1bc438c82bf0abe055c2fe8245046d03d64b98c6118ce06e407a8137175505ee01282e301de00142cb8591057e055c602414f826a03be188843b05910276096802501de15ac04e814f03fa05ec1208ae106b62efa120c3fb04d22c1c58d8ef3082617d4120426987f60d6c5fa8be104ee3d8c779417b9472288c4db89ff0a5e17d42628ef307f605ea0fec37b142d053e2b5826905f63b942d5883d04d60e8409c80d5029e16ec1938c6b03fa2b840f7835e83fb0fec19b86f50e4a164464f82770325027603282e9069607f4077856b004a0fec17382b105862aec2c8859d03262bb42dc850f0bfa02742898b0506d62db2161c56b1de6164409486f103262b4c38c85b90bfa16742898af121ce143c49442b18ad6009417383fb03de0d6c1a18be5171e09dc185872705be1bdc1588ff50a1a0b0a1a1c3fb0ad604a45ca859d06162f3416f850f05610ba61a581fd01de15ac012836908860b9c28e82e915fe2b24209859d15d6143c49181b9081e248c55c8075013a0ed41ee8af9039232e2174c56b004a0b9c1ad8bd9171a14bc2ce830b1792096c2858bd283fb0194077856b069607f401282e906860e2c4d943438b220fec01284450e320d0c51485b90b3a17f450485130a1e439c48843438b2215ac0948a450b7216742fe8a0f0a26143c873891885d327c409489e883fb00944d889f91426286c2ce852f140e0b9c4ec830b04b6142c50a41258b222872077c12d004a04941a580ef06da165c1e640ef83fa0ba42cb845907aa3bcc2c886f10e32117c56b81932226171c17285130bfe0d0c87380ef0a1e24b222fcef30dea1c941fd81ef06b6150c2ce85e7179e076c287895488b32fa41ad8b0e85d307f42cb82e888872b6c1ad8bb886d32bdc1ad8bd083fb00940fe80650b2e26fc5158ef30b221bbc52490110b8e449422385ff04ce0da44f041fd804a07f21e6cbf906b62c7a1bdcafb06b62f52174cb0306b62f7204ec09d0886055c2b9412d825a0ba21aec41306030904779412d862204b41ae42e9804a0d2c1cd856b07660dec22c835b0b22064c2dc80750bfa0eb41da830105d20f3222cc34b073615ac032859f14da29cc0948a6e86f701942cf837a873700941cd830e87ab2ba41ad8bc687370d041ad839a878b279c1fd89e2871704a44dd437b933a2694094899a86db165c51e43619eca42a4886435f92b630945708b9d078a306a19bc3fb1de6136423c897686330c6418743278b2228ea18cc1ef07350c3e2cb859f1351004e0098350856b374c1278cc680830ad402042479cb2091c678404180820d8467e42b5849208fc1268d0e824b00942b940d9824a0362117c4590a461d7a10dc5f50a0906462ce83fb15d504a61fd812881b715b48a240c983e6076a012c5710192447406480070ade036c2cb838b004a0dec03283fb02522c3c5478bad12f607cc24240c98ae20322094c4130bea3dbc7bf86f50a261cb40c885fc8193165c06441218632111c1b640c982420324093c3fb00c9032609380c90ade086a064c1210b2e03241fd83d48243165c117856f000e04846418ca108de2c7a090c007045e049c2b7812904760cdc2c8845f0a5e019428782b506be2cac58786a1088e13142fa84131ede11cc7ef8ac51efe1bbc187851b0df6048427342b58a5e164415a85430e4e1bdc7b7874512f50ad60f38329064e136437c866708e62fa4646897b056a06e45d68fa30a1631fa239c4c50fe9117e645845f19521bbc7c184470a1e2ed44c6879f0a16325a094c597000e08ec2cf839b071604a4237c52f098a17d47b7817b8dea1bdc392817a845f049c2b780db0b2e086e0038c7718462c0c636852f0b2231e42238bab18c20c2c12d850b18cd05ee2a183270d95049e093813b000e165c2ce821b0f6e3124223856f045e31340bd87b488bf322c7b78c7688bb3a94754842f006d11467688e4d214a3b9a223c319075a12ca096c0070259111639186f109a613642f287da8323168c0c841278b2e049a220c2b3042910fe1058e3688771cf41a7420b8052006410543f987f60fe45e444098b72375403a85fd036211c2095c3b502550f6e1d68eb4820b147c082438f80623e521bec2d12259073e0e783c6856b) (ReplayFast.packedGroup 6 0x144fa8065001a274c3d883350662287c0cf8a4307f60c3c04a82030a16039c51a826708063952130c50f033d09660068b60846708cc23a4257834a0722127c3df080909360068f2e829f06a40a74249877a0b02123c247163e09243f9856b163615c44db8ae106962ab458c85f7049903362e39125019a09ec0f2424984923ba2126c20b07f60d7458342498ae2055a123c5971631090e094820a82af055c00689cb206a26da0abc00d159e2cf41ad8aac80c7018c0ab42418212082a11fc23f04822af400682428483001c4ed8005001a0902121cb3106aa2e42120cb9106b22cc211fc23f0ae2090211fc00d047d09065d88597175d08fe4ed8005157a0d5c598418985a20622119c50b093508b624988fe81fb180407e85f2844f02bc09a806d00e2088600690b883db07b44d5899103e6273210dc5fb06fd085e2528280842b165c5b8418d970e165c5c040f1831203c2037c18d00de0252105c2570ae2082c0068b628417285c10a820b000a2f5210ac35715f5082e0068b6306aa0d6457d8007142d07f61bc90c083d7125c06a41e58bfa36bc2ff41d9a22644942e391110bfe05bc1c941c3844202ea0bcc1e5056d05ae0c78572821b04340b58adc821b309c0bc89fb0ae204320d0c27f05f6072c21e81d9063e0aba0c7d0f117ee0b920bcc00d06ae2d220b5c00d000e27ec0028bbb06b22d22074c10b01d1054e0d08420829f0ddc446413b834606943004137819e0c12098c2c5060903ce06980f281d317fc07485fc81b7034c18240d79e1e1122059c3c513dd02c614985650179023616285fe811306ec45785fe80d3135c07d842f112500960c7840a8027125c855400d811a004c7d0800d0ca60c4400380c70032009479a8069016e031c04380190112214c46488e5013620e43bd88710372035c18d8107097204dc28588d6811b0014009c013001a031c06280c30056006401287a3041610144388f35084202342b59144811b1de42b980410bc2003a009c01301b60032009c00d018e0234043802b004e006401480250ae2239447888711106232420288f9097e12ac209846d05b2222a006c0130ad60d2c009800d0622001c0128131022e044423e8419028204d409f806501ba0d3c113822d0abe158416d80b30bfa0acc2b28157060a01b40588bfe82633e6c0064013801a001c7cd814f05c500360988013001a00941a5856b03fa143c123413180260034012834b00ca070c0bc850f0262143409d851502a617d42098f7f07ee0304072835b1795054e51f824d164104b613085fc80030004449842b01f705ac07d8e3a825712ac6f140fb82d6375c6e4408b93e2279c26e89e880b342ec84e85fe801f022c0074013801a04b40128241069615ac10a817901f60ecc02c851d0336004c095838d0bba08fa095c131098a070c09581eb0436085c1f6835b06162fec4a78bfd0bea042429981528437086c59084131ce209241218e5b1b66398a10dc35b17f6253c5c98413061639c412481da83d716e46ea85fd0932144c6f18232825713144f789b9122e394c24c8dd50bc6168c0954013801a0ecc2b581390026068c06a412b937227745208a3f0616086410d40fb804a00341a5824102f204c410a856b038604ec28a83b300b201840958f3b070e07ac127821707da0d6c5fd894f1a32052c07d86fc849f104416a85290e361c8437f86c71a320f0c5fd41eb93de26e448b81eb13b909361ad8bfa848f067c155835b05e109060068025069615cc120824702ae14dc2e382f30d0a44842ff4241804a0904123c1fd0b1e0254595835b17f909060ab91130b8e3f8c291823f876a17fa09dca2f17d60d6c588413182762862006c571001a00940988c9d1912310462c827318e63dbc37a86db0ade3c846524131826200346258025059a15bc0128065075616642868c55188e313c28a8de2826300340968025026232746448c41164a262c62c8c73094a394c88e8bfe826300342608025069601942b7851d18960eac0988c9918d2096426e413187fe08cc2098f1301ca166415589691ca6311a006c50f004a0d2c11d856f001a32746448c73188232945ff81310a163252006c02500ca00346408be318be2c244bc84ab0372042429587190de213542858fbe801b0094096823f163226046348c99021213142fa841309aa1bd4377872d20221bec1e98d1909ce326c28984470bfa18045d785a3070e0d84006423f895608cc2c7823f18e226245fe8e53032508fe223823e846731bc1198bfa847f142c11f8de30a2a25f45f58e53162108fe4b88ba9046f0c0c6324233930e394c59041eb82123e2c7c3914682f704247c5412d825a019209dcafd06b62f5a096c233027604b41a581eb004a081c0fe817915a205ec2b583b305ae1474590841305fe3a7c126823f1a4e3b0482d8dc71b5a0a4476f41eb86b6009410381fd02f229c42b583b303d614745fd8413046e0bfc74f42378486093c7478d051b8e416c74d828d1b3108ce096813b069600940fe83b305fe268c2ca83630812290210aca0108462f020fecf071649070e58c905517e505ee7f08a50827700941a5812d027505e65848be306b6289209dc5d5068208742cd8f98825b0d2c01285710ade01940968c9d19122ffc6398ca502623254285813a826314547c78d1918b21bfc38d90e70a1e)) (q (ReplayFast.packedGroup 6 0x1ec0218003000a00542fe8011011a04d408b8111000e003c3008131017a0a4c0d4809d020e001400385f1062a0cb40208065016202641f783e50a1202cc25580b903722444487891309de3e2205cc9e908f63e5c4f540b3841608fc63d8915145a27b4377814b03fd02c60e489ca813b003c00280bd0526001c3008131011a17f40088015008606cc197809d017e019204ec0f907fd02363008043036600147c882950289000e02181b31f42198408a80030119010e0218fa11f2604540018065013a143c03583ff0195027600780070ae6010c7d086610bde001400a8f93038202f4009850d1e99010e032800f001a02e402d80b11eb20cd409f80cb0086004424b84bf0635010e00680b900b602c47ac8335027e032c0028015013a003c00385ff03ca06c40698f49084e142c02180c11cfd02c602d80b9000a003400a800f000e15cc0598117027e044419680b106de194c20d841901b606542fe40db8026054410d814c8163001400780cb01b617fc008831b0982142c05840db83623d241db80f30635032e002800f0bfa02f40088293063502ce00780070ae600340028f91016605140358238816700140068015001e001c7a290c9016604e47a382f500e202bc01f80cb0776088205cc0071f5202e4002800d002a003c003812501b604dc09e809d07fe337c2858313084d04f600680fc824b0014006801507fe03e402080fc81f3001c09e8cdf011e0c4c07c40fd801e001c0478094817300140cf40b38aba079203dc00d00f5023e00780070ae6171c0b5407b801e0014003807b0ae62ffc0ec81f480f7003c003857303b201ec073408d828a01ac2f885ef01f901ee1ac820c80d70cc40a283171dad000e3308317022a3e4c00280070286416c0014059858e023200ac00701d20e647ac4003830e000c2868014805f17fc1f181e4801f001c0078ff70ab6003e2b58007001e016404481d305c5003e006808f0a1e0ffc01784990ad60194002851d00d6003c7c980f1036e01b40d7807a811f15ac00380b30172022405981bf000a03c401784991baa02cc0478007035a01040928a18816715ac28e80b320de15ac7ac8db307b60dbc7c8808f005e126403280072236026400789c48167023c00280b3001a03c40dbc02f09320194003856b001a022401e806b138a01b40d7c139013102ce2b5851c811f15ac28e856b000a001c05981bf017203c40d680890082023a0d6c02f093200140df80b901e237541ff8007027a337c07cc1e10b5102e618880dd19be192a047c0b3037e00bc24c856b00ca001400680f11baa178c2e1800d07fe0fbc003807b0116023c28586010a26001c1008f3b1e9a134c0d786f104921c641708529071208fa047c0070116003403d90b507fe0fbc864903d028a041c06e84d9060e0cb40f0850b0dde1bdc15182011f0611ac04780f9196602e421783c11d8103e607c8904811f0cfc19e86cb011e08644d340f18bba17fc16281e4816700bc24c856b00ca0014003800d011200fc035800f00f6026419c81350272032c7c8827500d9003e003856b005e1264032800d01120014007407b800e27344e78129138d01ae003856b005e1264032800d01120014045800f807a003c2ee85ff0bfa01ec0d888ef05360c4c0358f9080f7001c86a90cf21b601ec2308523207a09c44778117065a06f407884fd1ed1022e13089e8805f00bc2ed85ff0bfa06c42b2850b2165012e28583fe805f001c2b58065011602cc875800d0112144c02d804b035a06bc097802d004e006c01741ad807e00342ea809900e20a342c1803d1a8633bc2ee910f1a9e193c24082bd0a961f22025c05b000e15ac032808b016643ac00680890a2619f404c828d007a003c2ee85ff009609c20d1c937126624d426f893c816700342fe85dd040a022c2b58065000a001c04480b306263e448cb8141027e02fe113803e81670014032856b011617f42ee8007011202f409d851d016602fc01e40b38ad614742fe85dd0b7208140458065000a001c05981a300da030482d81b71e69022e00282570c0206fc00680bd035a022a0dfc31319be3d62045c0070ad6003404482570bfa17743008065000a0ffc2878fa9011643240a2408b87fe00341f78007008e04fc7a5850b037e022c13d8281067a272c4e389c90a2a0a32140ce6707823b1213dcdfb0782386a12bc00d216a3b5c1ff850f0502001c2b5800d01120fbc032800504f6022c12b800d000a3d6414885dd0bfe06c44774291800e01942b58513001a0a3404480050bc617ec124819f05c20eec73a428d938a272c4e38de3139d0a060038fa884f706fc12bcf1d1e96095c0a241a3801a001430085fd0bba3be41e08e7f034602f409f8f90816702cc0454273a1f60bbc2e290b30bc509ae2ce850f16b109a61aa800d16ed099e7f1844a84c70fdc0324253801a094a130c06513ce27bc09489f0839327040dc8906833f04ec0e4418f819a15ca037c06f049a26fa073c0e713ea098427f8a491456287c03789bf123a04247c486ef0df601940c785c7148e04a4521418f945601942fe8eb10a2634640c78a4681cf01bc4df83b9049901be13080e713c20c4c7c88a4300de0c3a073c0e7020e067c50f420388ee0fdc3dd419f80ca28f400289f504c224740dc8a4307f613640cf86f90cce142c7d18a3481cf) (ReplayFast.packedGroup 6 0x51c6ea800d01e1020602580198ad615c400c806480df012c17d8df104e61042025c0030096165c58b800d209d012e0018597162e23845f8834b16f20d5c0018b1711c20d2c5bc830900ca319c1fd80e70ade325c29785f7210e3902015d1190ae5009e1cf8011801a18042ff80111f4a01942ee80750b8a00648a080b3078d0066001808a802317fc2d186010a26000c006801102ae019400c806f012a063c10e4019801a02040514011a08a18040088f2b0a450046008801901fd004606b800d0c0217fc09c814301d6144c2d1810b0022020c03280751f4a02d402580988033035c00680270056030c063812f0842006428680b68033006479a80c5001a00a411880c70056009c06b8003038e450408c84bf00ca142c200809901b21d943eb8109102d041615d810501a9035e00183cb0c0217fc28985a30106019403a8fa5011702d4045819301ae0d645658ad115a6045e0948ac881af16444dc408b86ae0d5404540b5801a021405689cd0b222742056c00d06b63c545a1408580062aa45578aa702522ac2041c00302ae00340328083010a028e051824d1569028e0fd859705ba2cfa042c1c500dd020e001808100de166404183550a162792041c0030a1626ba040c35700ff0d64083407d806e02640f640798a1a121a007c5151e4613242fa841309c5002600180790012045c040808500fe003c3f787dd0ec2091c05184c703720b3a007c00d001e01e408b807d0c7e020c425407d9142082c422813d0e0a1052007c0790012045c04080850ed21ddc3b883f50e1a1acc2148767001e01f2041c355103501e60418079022e000c3ec87dd0a1602b43f187d50b32200c1ac85710f11020e08b808100fe020c05a88450c12042433186f31f12212205ac35500f202d411f80ad103d02d603c81310106045c28580ad1012204440a810904062032041c07900121d9c0418763015b380c27c8fc48107045c00483550ed101f61aa876280f3002403c807d00061d841aa812480fb01f4040807f0006091c29f820a80fb01e40408083082a197c8088371070e01f2051c0030fcd01f620a86670e42091430040798012045c040807f0ed2000c3ee84290d6219943048844805f143c0a34009822e0034001850d005e0024287807900fa1f2c2d0888080fb0204042815100fa16843e18f1f0f7901f61aa881080f3020404288cf041621b478f8884805f00243dc859f10a10026042807f0106028c2868009005e01e46d482d30c0217f487d90cb029e00b40818695050d01e67f1802f0a1a028c03c81a70a1e18040a780d680f300bc004850d1e9e17f2017c0090a1a028c040807f010600bc0d581b105a635fc7a785fe805f143400480a30a1e40e4042807f010636a41698fa7111a1f4401685f300f20f5c2bf800d005d01e603f8085010636a406984970926055405684ca8013143c051807f010a00240418da904fa09fc16981fd02b2143479d40099f261434004827f00f900267c9850d0146069c03c800900fb11341f5813680f3053c7f180d6801301f403c829904fe13ec24e81a70f2a12440ac800905d60e3a056c181029a3682051c50d015a000c05180b502da05ac2ce888082d70204042816b07e905b62ce887c82d705ac2ce87e282d71c3435984290b3a20ba05ac0ad00060204042883711aa1fdc21486b10e160fd445540ad80fa05fc04f80b5015a028c3db40b58c8a09fc190838107620622056c36501460a2405680b500fa020404280830baa14341398147200e060c7228e39053a391c20883b1077e39220a6c00d0c6104de09b85990b26240209bc8950b1e223a08bc117026e001403e814d0fde22f443388a1098a107441a84290d5e1bcc7fa88d4829b054403e813d0e1a1acc214841d0299054609e87090de61fac3f087e709923fd43fb414d827a1c243798831105a131c7fa8836827b020404283f51e46226a09bc117119e230c264807d0102021400284f3048e1c343598429083a08fa08bc00300fa045c2868761026e1ecc1a5850b0faa1f8c09e831d0fb104f6040807f01060c341b986b10cca16640ba8199100504de00185a10a161f8a098c00d100904960068762822f01f428681170a161dbc0b985990f01045e040807f024a05dc08b8662824b01f4084850b02e621f42cc88b6822f1bcc040807f02ee197c8088429063a20c47c48832802f0bec2f18017072d045620989bd1b9e13a2088c5971371041e56b859715a103f65928b0915fa13b457740f9938a15bc5b340f396b6142c5bb40db87520bec0e640cb801a09942b3801d049e077a05fd047055100de22e8037086205b205cc4cd032502ce0d281ea8163075c0ea8fb71ed5027659485971641023e1208982811b2c0c2cb8afc80f72c3c035c5971611016e1ab80e6808704242878907127a24dc020893108260fec1804041955e042449d40158e4a09da007ce03075a329c7e281ab0559001e1f980d50bfe0b142f1400380b60034007808f0006142c3db4003800a0054001800f000e15cc0218117022201ec02080fd00ca148c7a4806a80f7031c20d801280d7001400a800f000e033c1b7813703ca004401e404181fa010c00780070ae6000c002801501ba0ffc2f78313065a004c2858041026e109a021c003008606cc0354003801e001c2fe800306de194c0ca85728007))) (q (q (ReplayFast.packedGroup 6 0x2c4201bc037009632540028571145d00de0258c7d009600e42b780368073012c64880650072012c632858f0256144c30090fb0752235c6498e0d01a900e60258c8e806f00145174031800a039a015c0ad048d00a601880290ae231ca014c0f500562ea4001802900862bf42ea8005143215bc0908f188063001450c402b84160194014804318be12ac2cc8c470a1e25c40dc852b0e321c1c3cf850b18c900a62cc85970052311c287897080530c7410580650b2e12ac2cc8ba918be311c2858236803300640328029000a165c0738a290ad604a452240298b2e15c42b78ca90252323200cc0190006064c0148b690b2e31e42b88bda805322cc1a540198006064c2cb800d00323bb40fb40278a2a04ac032401786a602ea009c31d004e0fa403280292166004c875813b0006071c0a1813907fe15cc00b800d040e022403e4029802600a43af826d0bfa04ec1f98572805318043af8ced0026000c0a180291aea44040654029802617f407580270ae204b424a814300ca000c0e3813f02720364015808f094a166401b83671649004e09d82bb0ade004c2fe875f0c02173c6768030802715bc15d813b002603bc3e78231005204141a4401380260e9409c8350802715bc008856f057604ec676803100261564032856b098215bc0a18545027e04e41ff8099007a272c10b80388063000c06a8a4b0479009e01391130576018a013c02700ca14742b884c1063a000c015808f094a00c40e38143027e04e41ff80d9006e167407e4037801a000c194803704aa02640d1822500de04245af4031804e15c401580650982023c252802700ca14742b884c1001a08ec0a1813f02720ffc01c81c3017600a4016803103be05742684039801a026401c808101f1023e28e808f18aa165c62d408f80ca000c0e38143027e0ffc06c808f12d22bbc0848c46811f023c2cb81291899023e2cb8c4880571474260808f0056314c2cb8c50811f000c1238065038e050c09f83ff011e0362015c065014e104c01584a704863272053c59d190100ae2ce8c8109c2082a013c027014e16e4015813b014e09b416840a79d6217fc676826d0bfa0e9c1478dd50ae5028e2ed807f880e17fa03bc4871b16007405380be80bf001451385711916165c642404397ae12f4002857113cd01061d3906a8013002402f402380123f3a007c10904a20caa002c0050476003400881bb20c200b401881dd17ce13440208003008601dc1ac810704760044002800d037641840148022800b02cc002807f0146010c006800f073e08ec0ad8153068e15ca059c0050086010405c80b30476001403f80430ae610fc01140b380fe001400740ad80ca12a425a4005800a01fe001807e814708ec008407f8086010403f8076811b0de40b340438006010a042c19d0a2e3bca021c07706b201040218ad10ad6019456981171595020e0c880e080ef01dc032408187ee038a03bc00d00ee01040018ab50ad6021203bc041001a000c897406f8616076c5b5859916ad010611d835706b60c940068041167e208c007802302e615ca020c06506ae0d6c006804104a62ce409480ad0b3e2d040668a5880830c940208043801a08ec008839f225605cc007404184760d5c192800d0ae6003c2cb882b004700441d48104801f008c006800f00822dec123820b169a2dbc0f783fb1de609ac37a89390e4a01da020c00d0086019489a851500de02045b28b8509563e3c2938b5b0e321bc428780411f1502060fc81ef0b2e0fec779859d0dea2d742878725127e01de2a185e703b501be8978ab4808700342b5806f0a2a010c5538ab1154a1f4c557404380ca00342b5806f0476010c40b8b6716ca14bc12d830b165e167c2c88a5d03422da2021c00d0ad601bc28a823b00ee2e042fa84131a323dfc37e83f701c61bc40218f8a80ef00341fd8ef30dea1bc42cf87250e32229413b81b30b562982037c10d16e22dcc5548b5f03de0fec29784c71c7a150a007c02304760d5c037856b001e04345848b0b15ee1fb41fd85910a5e17dc2638e4103260c3455d81a107b1003e2b58357048e01942fc851509920d5c03b80811642084c209800f1f3a10dc380872d032e154c2d1852d0a6616140c940818bf20d5c1fd8f7f0826167c3fd8a5301b63b9203bcafd15fe06748398f9c80df0d5c0468357048e019403d8023047615cc0378b250b22088c0c9406f8bf2145426484ab0b2e3e3c2938aef0e361bfc272833b00220e7c55f822b0a1e249a011c02306ae012c588800500dd008e037800d00462dda037c00d00de2cec1ad8003155501be1ac835700062b32025c003009601bc0068aaa80df000c0258023159a020c1ce404b80ca012c2b8800d000601bc011874102520962037c06f00062c4c0118bed01060d6c51840238096008c09d83a90bfe17741e340238096008c117808100ee034c2e18fe303c62a4a040c23d2282043a037c56b0095008e025806f07fa012c0348023010216e40b78074810715c4025406980060be2011c04b00de143c032856b0106034c25b82051fc641142498465082215c40408e3106fa008c14e85ef08da03747d4806912ea25b4094897e810703541c685c5000e17fc1658469054901be025806f027616ac041406f80de020a045c4b921660812041c04b0106176c2ff85fd03621592041c04b0102) (ReplayFast.packedGroup 6 0x12601c8017003215bc01d8597130e25e42cc8027007a25a200cc001131625ec0008973098a1e0c00481270b223dbc00c86ef0696005449f8439131900ee2cb80288073002418e823f002e082c0008039007604240208072807700044c240398072000400a8572807300e400c8c9a807300e418e823f04160024002803b02120124020c00b082e0e1c0204049801a002418e823f0416272c51184c509aa17e437786050a6228da020c0090366004c1a6803c8077005c76c403980823fc200bc1c70002143c260803b079e143c14f8f4300020034002804901ce00e47e68003026a081c0068ea3000a05a4144829b02fa01bc04b8d871b4635e400b8daa80930f3c12f803b80760004287805f09820f3c71b82f707960b140b480090772013c04f817f030a05143058075045a00140738039009a01dc19480491ba23724667818b0c4d01de68480371d5901d67b6840107c20f7c88b903c809f0f2c02f803b00ea04d4000850f079e0bdc0b4800507fe13041dc804e80eb061c0a2808d1ffd00ee1e7805f05ee0f2c0a08f35007609bc1bc8ffe809f039c0608039009d017e000850f0509013e69d8e7f1c4e048c754404d9bca0ca4754403ba0b64252004c003009a15c403d8003048e00240268571015a15bc01d804f15d601a4578404f8006091c047803b009a15bc2cc8b0300d22ca2026c0050012000c4d7859d137100ee004800301060392004c50f000600242b5801516550026004800300022c9418e8003048e00f401d8009000e0134494805f06062b02026c003048e00f40138b08807700240018afc801300042cb80030b22064c00a8003048e2c0c0938b0f098a134c37a872d0db61c942b98b29047617d401a852f1efe0134027854f0aa6150c28c851b009600ec15e800880c3002c20f823d07a201bc01b80611ca101c60a483c680df348c68b8ce1002e33ba01cc0070072282a008c00d039e0042036ce3701a901a67b786d9006a0132032c1e7001d01867418f0d1daa3bac1de801e80bb26e44e6835513dd013e21a8064809b10cc032404b895a019201fc4a100c900de2168064806b104c032403389d6058a017c51f006d007e0029082802f00148544015852e088a003c4ab00c9000601980650ae200541dc80170ad6000c287850d07fe022c28e800701a608140308513003e00fc006800502ae000401a802f06aa0cfc19e89bb135e04544d9402f89b6274200fc007208a15c400b8f350226007c017814304dd007e00b850d0ae2001c79a801b003e134482d8003009e0a9c822856b000200d41ba804b0be5001e00b850f0116000c17c8571001a004400083b1000d00be00182f9075a3f141a2810e802b005c001803305f2005408d834b0001005601980170a1a00dc28780650ae215ac021804d07f20054017800d00010056001840f209a164437a8c01002a27ca026c571000a27ba019c571002e143c0028362802f001400b850b009a00cc02e859d000615c44dc405d800615c44d7404d802e142c026857102e100ce00680170a1615c41aa8164802f003400b85b9000600cc0268098802f00340008017076217f402e80c70a4501760198571001a000400b83af076201348668410802f180403a801700660034000906f03a1005e2b581ab00ea005a026c00d063a0002019c00d006600d400040338ae20034000906f00d215ac001806d0a1601342ff85fd076211c400b85e300660ec4001851d0a463f8c02e8383053a11b485a809b00960e8a02ec37500ba0a9c05083e6809b000c006800100da01a42b585db0bba00cc154846b0142118c026851d07cd01b6008800d000214440cd906f00d204ca02ec46b22120a9a026c04d21ba0fca026c5fd0c020ec41f940418b22006200bc1610d1204047bb4001808200041c885c3084e06d409d80030ad6013403780170ae20174032851d1e6a176c0368067800601c202ec04101e10136020800100b901062b58571011201048958003009a143c032806700f203447f185c3040a4114249841108ce33b403e846d20b6029403b801b207901f60018fa91aea011c85a82ec80f344ac03f85dd050501c66ba840480cf12dc051404d80e2000417d806720a61442000c50b00f201342ff8d1b0002066c045800680ef081c03e407180260f3a026c5710002066c05385dd010e0a0c05e40018ad6020428580b10a3a019403c80770336000c061813b07a206d42909033081a0ffc28486010ae2433428680e9040e02ac0bc806d009a000404280050b3a245a036c0af00e200fc03682208163000c1ca8266814f01e468d85710021026622d8a5506aa1222043c5fb002101e6285808b014e01dc04380790131029e23385e305de079204cc5dd054901e603b829f00f1021e03b819b039602640438007019e07942ee82a28133072c15082ef0bba0792042c965121a25a44998967010a25aa03bc50b0102083c1eb82790132079428685dd00ed026628580130b55020612585211bbe066c04082fc80bb0f2423f824a80670be428580ed071e02c4119803301420174236404fa0b63d0c0279048811f1294032408181aa0e4c7be406f803a006c00f804b06463812031c06317d2165c5f14063800a15c44f4404b803a007c2a0403d8a1600da01cc4a700c900de0018039006e012c1344037806e012c5f540398096)) (q (ReplayFast.packedGroup 5 0x3e0078005001a000c00080150016039c2b7801706aa2e1c5c2801116e9005e5928b2900222c3a00ac003001e0054006806b06aa085200ac00f0006001400680150ade07141aa8110802b00ec0078003002a165c0068b8106aa2c8200ac00f000600540348027024e098c00b8355007a2bba00bc00d01e50056004800d02ae091c105856f06aa2df45bd8b6f0023049c034400f8012010c031800f002a00445fa8069024e2fca00ac009001e010c03184c5000200340018ad7168a300c18485f917fe14bc0938e4080230024007804300c60044009c0090b2e2fea008c00900d2009c0938263007a2f2a007c009000a00342b789ef0b3e16444ca80cd13e5002e00480010006010c83a8b0280130004278800f002a000400280e70ade0c74005800d0122002400c80170006004485a849f00ce21cc05d805700a2099412e80fb07a2057a008c00f063a002c0068091002e0044309801304ba02940a2801b0151004e00b800b0c260054000800501ce15bc00680a5003a015405d82648023004418e800b001a02441454011801e0054000800501ce15bc0048019063a005c009801f01f60f44008815f0066040c0178e0d043d007e005801701550046009831d0016003404883d100220e9c06a400f802a000400280e70ade0c74005800d0122000c0048017077208d409a813f0282011c212802301ee01c486880bb00b20094029828b001e008406a823d00c210340d58f091da2393400f8ee6804303447f1865901be008416c803701261142011c003003a00b408c4009807200fc025801500020c74005801900122a2c2cf80288013002400683f1004629ac5d680c91765008e899800902120014073856f001a076c2628f890dea1bbc37b872d20221bec0188a9d11ea2e1465281f103d217e482c803509ce14d408f833d06760474011855505724432018c1f3153e10e4532400f8016005400c831d000200245438c49174a0c2c62c80c91899002e00a80010016114c00980488017005400c831d0002002400580c3018a031c45c8897107e00f4036830b00c9002e00a800100120d2c007803d00262d74005805a801f00c400a800900020c741a583f1009a00647c5800f0df2079c333800501ce3e14022800a8063013400a8019063a00045d580410061013600a8009003200e418e8001002e000c108810911723184624834b01fe00f45b58387029614541144049801600c200ac009003200e400a80070092002c0d980130a5600f438c86f10b2e05ec01440498072001c00c831d0002165c2cd8385050a2a34181803c802b00040028573002a025200cc017000a00640248597122d) (q (ReplayFast.packedGroup 3 0x1400485f5006a003c0098011001600f2008c003048e00a4008400b8002000c003851500163dfc0938eef1649004e001802b06aa009c008808f16b9001600480050002004c1aa818c8027000c04e4009804600240028001002a004c00c40158002008400a801d003e001c0074015898a000c29781270b2e3dbc00d8fe50ddd002600b80010b2e0052002c56f0006001400485970002039a004c005001100a61aa8027800e0822008cb7f06aa0042012c02316ea0d54587400980120172011c00900c500860048042803f00245ff401d80122fca00dc00915ad00660048c02802f002459f401580122d12008c00917f1) (ReplayFast.packedGroup 0 0x6800f000a00040048003004a001c00840058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31643 : (runProg 6 (evenMask 217) (s31643,get4 s31643 0) p31643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h72 h76 h94 h100 h114 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3119 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3120 u92 92) u122 122) u123 123) 124) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s31643 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4302,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z904,(R (R Z5132 u100 100) u114 114),Z904,Z904⟩,⟨(R (R Z1760 u100 100) u106 106),Z5643,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7204,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4523,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R Z5255 u100 100),Z1070,Z1070⟩,⟨(R u7 Z1996 7),(R (R (R Z5796 u107 107) u112 112) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3501,Z7468,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z430 65),Z4711,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1231 u72 72),(R Z5378 u106 106),(R Z1231 u72 72),(R Z1231 u72 72)⟩,⟨Z2332,Z6795,Z2332,Z2332⟩,⟨Z3721,Z7720,Z3721,Z3721⟩⟩,⟨⟨Z689,(R (R Z5036 u112 112) u114 114),Z689,Z689⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5494 u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2761,Z6924,Z2761,Z2761⟩,Z4111⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4346 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z944,(R Z5157 u107 107),Z944,Z944⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5668 u100 100) u106 106),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z3357,Z7260,Z3357,Z3357⟩⟩,⟨⟨Z292,(R Z4559 u106 106),Z292,Z292⟩,⟨(R Z1123 u94 94),Z5307,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2035,(R Z5844 u112 112),Z2035,Z2035⟩,⟨Z3581,Z7516,Z3581,Z3581⟩⟩,⟨⟨(R Z514 u12 12),(R Z4940 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1280 121),(R Z5403 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u127 Z2443 127),Z6823,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3764⟩,⟨⟨(R u71 Z736 71),(R Z5066 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1584,(R Z5528 u100 100),Z1584,Z1584⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6965,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4422 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,(R Z5179 u114 114),Z973,Z973⟩,⟨Z1903,(R (R Z5695 u100 100) u114 114),Z1903,Z1903⟩,⟨Z3413,Z7326,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4594 u107 107) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z5335,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u112 112),Z6726,(R (R (R Z2082 u72 72) u100 100) u112 112),(R (R (R Z2082 u72 72) u100 100) u112 112)⟩,⟨Z3613,Z7581,Z3613,Z3613⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4967 u100 100),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1358,Z5438,Z1358,Z1358⟩,⟨(R Z2556 u114 114),Z6863,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3831⟩,⟨⟨(R u76 Z785 76),Z5089,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u28 Z1623 28),(R (R Z5592 u100 100) u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2858,Z7047,Z2858,Z2858⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4478 u100 100) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 Z1012 116),Z5217,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u110 Z1955 110),(R (R Z5758 u106 106) u107 107),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z3452,Z7414,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z340 7),Z4640,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1203,(R (R Z5356 u100 100) u112 112),Z1203,Z1203⟩,⟨Z2207,Z6759,Z2207,Z2207⟩,⟨Z3665,Z7637,Z3665,Z3665⟩⟩,⟨⟨Z647,(R Z4998 u100 100),Z647,Z647⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u60 60),(R Z5465 u106 106),(R (R u28 (R Z1419 u12 12) 28) u60 60),(R (R u28 (R Z1419 u12 12) 28) u60 60)⟩,⟨(R u116 Z2649 116),Z6893,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4059⟩,⟨⟨(R u65 Z854 65),Z5112,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),(R (R Z5618 u107 107) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2923 116),Z7145,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4267 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4319,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z913 u114 114),(R Z5139 u107 107),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1765,(R (R Z5654 u100 100) u107 107),Z1765,Z1765⟩,⟨Z3319,Z7212,Z3319,Z3319⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4530 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R (R Z5271 u106 106) u114 114),Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R (R Z5804 u107 107) u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3517,Z7478,Z3517,Z3517⟩⟩,⟨⟨Z459,Z4908,Z459,Z459⟩,⟨(R u57 Z1239 57),(R (R Z5384 u107 107) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2347 u125 125),Z6801,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3737,Z7771,Z3737,Z3737⟩⟩,⟨⟨Z705,(R Z5043 u114 114),Z705,Z705⟩,⟨Z1554,Z5503,Z1554,Z1554⟩,⟨(R (R Z2769 u118 118) u125 125),Z6933,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4127⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4358,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z952,(R Z5161 u107 107),Z952,Z952⟩,⟨(R Z1817 u107 107),(R (R Z5675 u100 100) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3375,Z7272,Z3375,Z3375⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4566 u106 106) u114 114),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5318 u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2044,Z5863,Z2044,Z2044⟩,⟨Z3586,Z7541,Z3586,Z3586⟩⟩,⟨⟨(R u76 Z522 76),Z4947,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1302 28),Z5409,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6833,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3784⟩,⟨⟨(R u71 Z745 71),Z5070,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1589 127),(R (R Z5545 u106 106) u114 114),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2829,Z6976,Z2829,Z2829⟩,Z4174⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4435 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z981 28),Z5187,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1919,(R Z5714 u106 106),Z1919,Z1919⟩,⟨Z3424,Z7364,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4600 u107 107) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R Z5342 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z6740,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3620,Z7599,Z3620,Z3620⟩⟩,⟨⟨Z602,(R Z4981 u106 106),Z602,Z602⟩,⟨Z1384,(R (R Z5445 u100 100) u107 107),Z1384,Z1384⟩,⟨Z2629,Z6871,Z2629,Z2629⟩,Z3839⟩,⟨⟨(R (R Z808 u72 72) u112 112),Z5094,(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5598 u106 106),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2863,Z7063,Z2863,Z2863⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4484 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,(R Z5229 u114 114),Z1025,Z1025⟩,⟨(R u110 Z1965 110),(R (R (R Z5768 u106 106) u112 112) u114 114),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z3469,Z7420,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z344 7),(R Z4655 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1207,(R Z5360 u100 100),Z1207,Z1207⟩,⟨(R Z2214 u44 44),Z6766,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3690,Z7667,Z3690,Z3690⟩⟩,⟨⟨Z652,(R Z5006 u114 114),Z652,Z652⟩,⟨Z1461,(R Z5469 u106 106),Z1461,Z1461⟩,⟨(R Z2665 u123 123),Z6898,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z4071⟩,⟨⟨Z869,(R Z5118 u107 107),Z869,Z869⟩,⟨(R u65 Z1703 65),(R Z5622 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2947 57),Z7153,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4278 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4327,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,Z5145,Z917,Z917⟩,⟨Z1771,(R Z5658 u100 100),Z1771,Z1771⟩,⟨Z3325,Z7227,Z3325,Z3325⟩⟩,⟨⟨Z263,Z4540,Z263,Z263⟩,⟨Z1082,(R Z5286 u114 114),Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R Z5823 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3524,Z7495,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z469 76),(R Z4912 u107 107),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1265 121),(R Z5391 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R u110 (R Z2396 u106 106) 110) u112 112),Z6810,(R (R u110 (R Z2396 u106 106) 110) u112 112),(R (R u110 (R Z2396 u106 106) 110) u112 112)⟩,⟨Z3754,Z7784,Z3754,Z3754⟩⟩,⟨⟨(R u7 Z714 7),Z5058,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1575 u63 63),(R Z5514 u112 112),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6941,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z4142 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4383 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z964,Z5167,Z964,Z964⟩,⟨Z1831,(R Z5683 u100 100),Z1831,Z1831⟩,⟨Z3382,Z7282,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z305 7),(R Z4571 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),Z5322,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2053,Z6716,Z2053,Z2053⟩,⟨Z3595,Z7552,Z3595,Z3595⟩⟩,⟨⟨(R u76 Z573 76),(R Z4954 u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5424 u112 112),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u57 Z2512 57),Z6849,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3821⟩,⟨⟨(R u71 Z751 71),(R Z5078 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1595 127),(R Z5569 u112 112),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2849 u63 63),Z6987,(R Z2849 u63 63),(R Z2849 u63 63)⟩,Z4180⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4447 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z997,(R Z5202 u114 114),Z997,Z997⟩,⟨Z1923,(R (R Z5732 u112 112) u114 114),Z1923,Z1923⟩,⟨Z3430,Z7378,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z331 71),(R Z4624 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R Z5346 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6748,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3645,Z7607,Z3645,Z3645⟩⟩,⟨⟨Z620,Z4986,Z620,Z620⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z5449 u100 100),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R Z2635 u52 52),Z6884,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3861⟩,⟨⟨(R u1 Z823 1),Z5098,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,(R (R Z5608 u106 106) u107 107),Z1659,Z1659⟩,⟨(R u127 Z2869 127),Z7077,(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4232 u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4492 u100 100) u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1046,(R Z5241 u114 114),Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R (R Z5775 u106 106) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3473,Z7437,Z3473,Z3473⟩⟩,⟨⟨(R u1 Z398 1),(R Z4676 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1213,Z5368,Z1213,Z1213⟩,⟨(R (R Z2318 u46 46) u61 61),Z6779,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3708,Z7677,Z3708,Z3708⟩⟩,⟨⟨Z663,(R (R Z5015 u106 106) u114 114),Z663,Z663⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5475 u107 107) u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u124 (R u116 Z2710 116) 124),Z6905,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,(R Z4083 u106 106)⟩,⟨⟨Z881,Z5122,Z881,Z881⟩,⟨Z1715,Z5629,Z1715,Z1715⟩,⟨(R u121 Z2963 121),Z7182,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4286 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4334 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,(R (R Z5151 u106 106) u114 114),Z940,Z940⟩,⟨Z1787,(R (R Z5664 u100 100) u106 106),Z1787,Z1787⟩,⟨Z3351,Z7242,Z3351,Z3351⟩⟩,⟨⟨Z269,(R (R Z4554 u106 106) u107 107),Z269,Z269⟩,⟨(R u54 Z1092 54),(R Z5298 u114 114),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2030,(R (R Z5838 u112 112) u114 114),Z2030,Z2030⟩,⟨Z3547,Z7504,Z3547,Z3547⟩⟩,⟨⟨(R Z491 u106 106),Z4916,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u121 Z1274 121),(R (R Z5397 u112 112) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2406,Z6815,Z2406,Z2406⟩,⟨Z3759,Z7809,Z3759,Z3759⟩⟩,⟨⟨(R u7 Z722 7),Z5062,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1580,(R (R Z5522 u100 100) u106 106),Z1580,Z1580⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6952,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,(R Z4152 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4400 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,(R Z5173 u112 112),Z969,Z969⟩,⟨Z1894,(R (R Z5689 u100 100) u112 112),Z1894,Z1894⟩,⟨Z3388,Z7301,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z312 7),(R Z4580 u106 106),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),(R Z5330 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u112 112),Z6720,(R (R (R Z2078 u72 72) u100 100) u112 112),(R (R (R Z2078 u72 72) u100 100) u112 112)⟩,⟨Z3609,Z7572,Z3609,Z3609⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4959 u112 112),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u28 Z1346 28),(R Z5434 u107 107),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u121 Z2547 121),Z6857,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3825⟩,⟨⟨Z774,(R Z5082 u114 114),Z774,Z774⟩,⟨Z1606,(R (R Z5588 u100 100) u106 106),Z1606,Z1606⟩,⟨(R u127 Z2853 127),Z7016,(R u127 Z2853 127),(R u127 Z2853 127)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4458,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 Z1003 116),Z5209,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1931,(R Z5740 u114 114),Z1931,Z1931⟩,⟨Z3446,Z7398,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z336 7),Z4631,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1195,(R Z5352 u100 100),Z1195,Z1195⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6755,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3653,Z7620,Z3653,Z3653⟩⟩,⟨⟨Z628,(R (R Z4992 u100 100) u106 106),Z628,Z628⟩,⟨(R u28 Z1399 28),(R Z5457 u112 112),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u116 Z2642 116),Z6888,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3881⟩,⟨⟨(R u65 Z847 65),(R Z5105 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1680,(R Z5612 u106 106),Z1680,Z1680⟩,⟨(R (R Z2903 u52 52) u64 64),Z7102,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,Z4259⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4504 u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1050,(R Z5247 u100 100),Z1050,Z1050⟩,⟨(R u7 Z1990 7),(R Z5783 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3493,Z7455,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z422 65),(R Z4684 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1221,(R Z5374 u106 106),Z1221,Z1221⟩,⟨(R u110 Z2325 110),Z6787,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3715,Z7707,Z3715,Z3715⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5023 u107 107) u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1487,Z5485,Z1487,Z1487⟩,⟨Z2735,Z6912,Z2735,Z2735⟩,(R Z4096 u112 112)⟩,⟨⟨Z888,(R (R Z5128 u100 100) u106 106),Z888,Z888⟩,⟨Z1724,(R Z5635 u112 112),Z1724,Z1724⟩,⟨(R u57 Z3034 57),Z7196,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4303,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,(R Z5133 u100 100),Z907,Z907⟩,⟨(R (R Z1761 u100 100) u114 114),Z5644,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7207,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4524,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,(R Z5262 u114 114),Z1072,Z1072⟩,⟨(R u7 Z1997 7),(R (R Z5799 u107 107) u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3503,Z7469,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z431 65),Z4712,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1232 u72 72),(R Z5379 u106 106),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2334,Z6798,Z2334,Z2334⟩,⟨Z3722,Z7722,Z3722,Z3722⟩⟩,⟨⟨(R u110 Z693 110),(R Z5037 u112 112),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5495 u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2764,Z6925,Z2764,Z2764⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4348 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,(R (R Z5158 u107 107) u112 112),Z945,Z945⟩,⟨(R Z1814 u100 100),(R (R Z5669 u100 100) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z3359,Z7265,Z3359,Z3359⟩⟩,⟨⟨Z293,(R Z4560 u106 106),Z293,Z293⟩,⟨(R (R Z1124 u94 94) u118 118),Z5313,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2038,(R Z5847 u112 112),Z2038,Z2038⟩,⟨Z3582,Z7533,Z3582,Z3582⟩⟩,⟨⟨(R Z515 u12 12),(R Z4942 u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1282,(R Z5404 u114 114),Z1282,Z1282⟩,⟨(R (R Z2449 u107 107) u112 112),Z6824,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3776⟩,⟨⟨(R u71 Z739 71),(R Z5067 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1585,(R Z5529 u100 100),Z1585,Z1585⟩,⟨Z2825,Z6966,Z2825,Z2825⟩,(R Z4168 u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4430 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z975 28),(R Z5180 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1905,(R Z5702 u100 100),Z1905,Z1905⟩,⟨Z3415,Z7329,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4595 u107 107) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),Z5336,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z6732,Z2083,Z2083⟩,⟨Z3614,Z7582,Z3614,Z3614⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4973 u114 114),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1378,Z5439,Z1378,Z1378⟩,⟨(R (R Z2584 u52 52) u58 58),Z6864,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3833⟩,⟨⟨Z787,Z5091,Z787,Z787⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5593 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u127 Z2859 127),Z7060,(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4480 u100 100) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 Z1015 116),Z5218,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u110 Z1959 110),(R (R Z5761 u106 106) u112 112),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z3454,Z7416,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4650 u112 112) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1204,(R (R Z5357 u100 100) u114 114),Z1204,Z1204⟩,⟨(R Z2210 u44 44),Z6761,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3666,Z7654,Z3666,Z3666⟩⟩,⟨⟨Z649,(R Z4999 u100 100),Z649,Z649⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u60 60),(R (R Z5466 u106 106) u112 112),(R (R u28 (R Z1420 u12 12) 28) u60 60),(R (R u28 (R Z1420 u12 12) 28) u60 60)⟩,⟨Z2652,Z6894,Z2652,Z2652⟩,Z4063⟩,⟨⟨(R u65 Z856 65),(R Z5115 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),(R (R Z5619 u107 107) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7146,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,Z4271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4322 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z914 u114 114),(R Z5141 u112 112),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1767,(R Z5655 u100 100),Z1767,Z1767⟩,⟨Z3320,Z7216,Z3320,Z3320⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4532 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z5274 u106 106),Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R Z5808 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3519,Z7489,Z3519,Z3519⟩⟩,⟨⟨(R Z461 u12 12),(R Z4909 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5385 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z6805,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3739,Z7776,Z3739,Z3739⟩⟩,⟨⟨(R u7 Z707 7),(R Z5044 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1556,(R Z5509 u100 100),Z1556,Z1556⟩,⟨(R (R Z2770 u118 118) u125 125),Z6938,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4360,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z956,(R Z5162 u107 107),Z956,Z956⟩,⟨Z1819,(R (R Z5676 u100 100) u107 107),Z1819,Z1819⟩,⟨Z3376,Z7273,Z3376,Z3376⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4567 u106 106) u114 114),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1129,Z5319,Z1129,Z1129⟩,⟨Z2047,Z6713,Z2047,Z2047⟩,⟨Z3589,Z7546,Z3589,Z3589⟩⟩,⟨⟨(R u76 Z525 76),Z4948,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5412,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6834,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3786⟩,⟨⟨(R u71 Z746 71),Z5073,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1591,(R Z5548 u106 106),Z1591,Z1591⟩,⟨Z2831,Z6977,Z2831,Z2831⟩,Z4176⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4439,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,Z5193,Z982,Z982⟩,⟨Z1920,(R (R Z5719 u107 107) u114 114),Z1920,Z1920⟩,⟨Z3425,Z7371,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z328 71),(R Z4602 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z5343 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2100 57),Z6741,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3627,Z7600,Z3627,Z3627⟩⟩,⟨⟨Z609,(R Z4982 u107 107),Z609,Z609⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z5446 u100 100),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2632,Z6873,Z2632,Z2632⟩,Z3840⟩,⟨⟨Z811,(R Z5095 u112 112),Z811,Z811⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5602 u114 114),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u127 Z2865 127),Z7074,(R u127 Z2865 127),(R u127 Z2865 127)⟩,Z4223⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4486 u100 100) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1028,Z5232,Z1028,Z1028⟩,⟨(R u110 Z1968 110),(R (R Z5770 u106 106) u112 112),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3470,Z7427,Z3470,Z3470⟩⟩,⟨⟨Z387,(R Z4662 u112 112),Z387,Z387⟩,⟨Z1209,(R Z5363 u106 106),Z1209,Z1209⟩,⟨Z2295,Z6767,Z2295,Z2295⟩,⟨Z3691,Z7668,Z3691,Z3691⟩⟩,⟨⟨Z653,Z5007,Z653,Z653⟩,⟨Z1464,(R Z5470 u106 106),Z1464,Z1464⟩,⟨(R u124 (R u116 Z2697 116) 124),Z6900,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,(R Z4074 u100 100)⟩,⟨⟨Z875,Z5119,Z875,Z875⟩,⟨(R u65 Z1704 65),(R Z5626 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7158,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4279 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4330 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,(R (R Z5148 u106 106) u107 107),Z926,Z926⟩,⟨Z1773,(R Z5659 u100 100),Z1773,Z1773⟩,⟨Z3326,Z7232,Z3326,Z3326⟩⟩,⟨⟨Z266,Z4542,Z266,Z266⟩,⟨(R u54 Z1083 54),Z5288,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u71 Z2021 71),(R Z5824 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3525,Z7496,Z3525,Z3525⟩⟩,⟨⟨(R u76 Z477 76),Z4913,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1268 121),Z5392,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2401,Z6811,Z2401,Z2401⟩,⟨Z3756,Z7798,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z716 7),Z5059,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1577 u63 63),(R Z5515 u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6946,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R Z4144 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4387 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z966,Z5168,Z966,Z966⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5684 u100 100),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z3384,Z7286,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z306 7),(R Z4576 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z5323,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2054,Z6717,Z2054,Z2054⟩,⟨Z3596,Z7554,Z3596,Z3596⟩⟩,⟨⟨(R u76 Z574 76),Z4955,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5428,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u57 Z2518 57),Z6850,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3822⟩,⟨⟨Z758,(R Z5079 u107 107),Z758,Z758⟩,⟨(R u127 Z1597 127),(R Z5574 u114 114),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2850 u63 63),Z7003,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4448 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,Z5203,Z999,Z999⟩,⟨Z1924,(R Z5735 u112 112),Z1924,Z1924⟩,⟨Z3441,Z7383,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z332 71),(R Z4626 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),Z5347,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6749,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3647,Z7612,Z3647,Z3647⟩⟩,⟨⟨Z621,Z4987,Z621,Z621⟩,⟨(R Z1393 u123 123),(R Z5450 u100 100),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2637 u52 52),Z6885,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3866⟩,⟨⟨(R u65 Z840 65),Z5099,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R Z5609 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2874,Z7084,Z2874,Z2874⟩,Z4234⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4494 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1047,Z5242,Z1047,Z1047⟩,⟨(R u7 Z1984 7),(R (R Z5776 u106 106) u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3488,Z7438,Z3488,Z3488⟩⟩,⟨⟨Z410,(R Z4680 u114 114),Z410,Z410⟩,⟨Z1215,Z5369,Z1215,Z1215⟩,⟨(R (R Z2320 u46 46) u61 61),Z6780,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3710,Z7699,Z3710,Z3710⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5018 u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5476 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u116 (R (R Z2715 u100 100) u114 114) 116),Z6906,(R u116 (R (R Z2715 u100 100) u114 114) 116),(R u116 (R (R Z2715 u100 100) u114 114) 116)⟩,(R Z4084 u106 106)⟩,⟨⟨Z882,Z5123,Z882,Z882⟩,⟨Z1717,(R (R Z5632 u112 112) u114 114),Z1717,Z1717⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7185,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,(R Z4288 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4339,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,(R Z5152 u106 106),Z941,Z941⟩,⟨Z1788,(R (R (R Z5665 u100 100) u106 106) u112 112),Z1788,Z1788⟩,⟨Z3352,Z7243,Z3352,Z3352⟩⟩,⟨⟨Z270,(R (R Z4555 u106 106) u107 107),Z270,Z270⟩,⟨Z1103,(R Z5299 u114 114),Z1103,Z1103⟩,⟨Z2031,(R (R Z5839 u112 112) u114 114),Z2031,Z2031⟩,⟨Z3548,Z7505,Z3548,Z3548⟩⟩,⟨⟨Z493,Z4917,Z493,Z493⟩,⟨(R u121 Z1276 121),(R Z5398 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2408,Z6817,Z2408,Z2408⟩,⟨Z3760,Z7818,Z3760,Z3760⟩⟩,⟨⟨(R u7 Z723 7),(R Z5063 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1581,(R Z5524 u100 100),Z1581,Z1581⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6953,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,(R Z4154 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4403,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z970,(R Z5174 u112 112),Z970,Z970⟩,⟨Z1895,(R (R Z5690 u100 100) u112 112),Z1895,Z1895⟩,⟨Z3390,Z7302,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z314 7),(R Z4590 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R Z5331 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2079 u72 72) u100 100),Z6723,(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,⟨Z3610,Z7575,Z3610,Z3610⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4960 u114 114),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u28 Z1347 28),Z5435,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u121 Z2548 121),Z6858,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3827⟩,⟨⟨(R Z779 u12 12),Z5083,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u28 Z1611 28),(R (R Z5589 u100 100) u107 107),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2854,Z7017,Z2854,Z2854⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4470 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 Z1006 116),(R Z5210 u100 100),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1937,Z5744,Z1937,Z1937⟩,⟨Z3447,Z7404,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z337 7),Z4634,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1197,(R (R Z5353 u100 100) u106 106),Z1197,Z1197⟩,⟨Z2200,Z6756,Z2200,Z2200⟩,⟨Z3656,Z7622,Z3656,Z3656⟩⟩,⟨⟨Z632,(R (R Z4995 u100 100) u112 112),Z632,Z632⟩,⟨(R u28 Z1405 28),(R Z5458 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u116 Z2643 116),Z6889,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z3927 u100 100)⟩,⟨⟨(R u65 Z849 65),(R Z5108 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R Z5613 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2910 116),Z7112,(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4262⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z4514 u106 106),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1053,(R Z5250 u100 100),Z1053,Z1053⟩,⟨(R u7 Z1992 7),(R (R Z5789 u107 107) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3495,Z7461,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z424 65),Z4695,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1223,(R (R Z5375 u106 106) u112 112),Z1223,Z1223⟩,⟨(R u110 Z2326 110),Z6788,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3716,Z7712,Z3716,Z3716⟩⟩,⟨⟨(R u110 Z682 110),(R Z5026 u107 107),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1490,(R (R Z5488 u112 112) u114 114),Z1490,Z1490⟩,⟨Z2738,Z6914,Z2738,Z2738⟩,(R Z4100 u114 114)⟩,⟨⟨Z892,(R (R Z5129 u100 100) u107 107),Z892,Z892⟩,⟨Z1726,(R Z5638 u114 114),Z1726,Z1726⟩,⟨(R u127 Z3257 127),Z7197,(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4315,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z911,(R Z5134 u100 100),Z911,Z911⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z5647,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨Z3317,Z7209,Z3317,Z3317⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4527 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1073,Z5264,Z1073,Z1073⟩,⟨(R u71 Z2007 71),(R (R Z5802 u107 107) u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3505,Z7474,Z3505,Z3505⟩⟩,⟨⟨Z436,Z4904,Z436,Z436⟩,⟨(R Z1233 u72 72),(R Z5382 u107 107),(R Z1233 u72 72),(R Z1233 u72 72)⟩,⟨Z2336,Z6799,Z2336,Z2336⟩,⟨Z3733,Z7769,Z3733,Z3733⟩⟩,⟨⟨(R u110 Z696 110),(R Z5039 u112 112),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R Z1499 u125 125),(R Z5496 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6926,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4350,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z948,(R (R Z5159 u107 107) u114 114),Z948,Z948⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5673 u100 100) u107 107) u112 112),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z3372,Z7266,Z3372,Z3372⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4562 u106 106) u112 112),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5315 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2041,(R Z5854 u114 114),Z2041,Z2041⟩,⟨Z3583,Z7539,Z3583,Z3583⟩⟩,⟨⟨(R Z518 u12 12),(R Z4943 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1288,(R Z5405 u114 114),Z1288,Z1288⟩,⟨Z2463,Z6831,Z2463,Z2463⟩,Z3780⟩,⟨⟨(R u71 Z740 71),Z5068,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 Z1586 127),Z5539,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2826,Z6968,Z2826,Z2826⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4431 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z976,Z5183,Z976,Z976⟩,⟨Z1909,(R (R Z5710 u106 106) u112 112),Z1909,Z1909⟩,⟨Z3418,Z7337,Z3418,Z3418⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4596 u107 107) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),Z5337,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z6733,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3615,Z7583,Z3615,Z3615⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4976,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1379,Z5440,Z1379,Z1379⟩,⟨Z2613,Z6866,Z2613,Z2613⟩,Z3835⟩,⟨⟨(R u76 Z790 76),(R Z5092 u106 106),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1640,(R Z5594 u100 100),Z1640,Z1640⟩,⟨(R u127 Z2860 127),Z7061,(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4482 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1017 u92 92),Z5219,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u110 Z1961 110),(R (R Z5762 u106 106) u114 114),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z3456,Z7417,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4652 u112 112) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1205,(R Z5358 u100 100),Z1205,Z1205⟩,⟨(R Z2212 u44 44),Z6764,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3670,Z7661,Z3670,Z3670⟩⟩,⟨⟨Z650,(R Z5002 u106 106),Z650,Z650⟩,⟨Z1447,(R (R Z5467 u106 106) u114 114),Z1447,Z1447⟩,⟨Z2655,Z6895,Z2655,Z2655⟩,Z4064⟩,⟨⟨Z859,Z5116,Z859,Z859⟩,⟨(R u65 Z1700 65),(R Z5620 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2945 57),Z7147,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4274 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4323 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z915 u114 114),(R Z5142 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1768,(R (R Z5656 u100 100) u112 112),Z1768,Z1768⟩,⟨Z3321,Z7221,Z3321,Z3321⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4535,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R (R Z5279 u107 107) u114 114),Z1079,Z1079⟩,⟨(R u71 Z2016 71),(R Z5811 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3521,Z7490,Z3521,Z3521⟩⟩,⟨⟨(R Z462 u12 12),Z4910,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1248 57),(R Z5386 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6806,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3741,Z7777,Z3741,Z3741⟩⟩,⟨⟨(R u7 Z710 7),Z5048,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1565,(R Z5511 u106 106),Z1565,Z1565⟩,⟨(R Z2771 u125 125),Z6939,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4375 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R Z5165 u112 112),Z958,Z958⟩,⟨Z1822,(R (R Z5677 u100 100) u107 107),Z1822,Z1822⟩,⟨Z3378,Z7278,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4568 u106 106) u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),(R Z5320 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2048,Z6714,Z2048,Z2048⟩,⟨Z3591,Z7547,Z3591,Z3591⟩⟩,⟨⟨Z531,Z4949,Z531,Z531⟩,⟨Z1322,(R Z5419 u100 100),Z1322,Z1322⟩,⟨Z2507,Z6838,Z2507,Z2507⟩,Z3789⟩,⟨⟨(R u71 Z748 71),Z5075,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1592 127),(R Z5556 u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2846 u63 63),Z6985,(R Z2846 u63 63),(R Z2846 u63 63)⟩,Z4178⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4442 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z984 28),Z5197,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1921,(R Z5722 u107 107),Z1921,Z1921⟩,⟨Z3427,Z7372,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z329 71),(R Z4610 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),Z5344,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z6742,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3642,Z7605,Z3642,Z3642⟩⟩,⟨⟨Z611,(R Z4984 u112 112),Z611,Z611⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R Z5447 u100 100) u112 112),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2633,Z6875,Z2633,Z2633⟩,Z3841⟩,⟨⟨(R u1 Z814 1),(R Z5096 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5603,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u127 Z2866 127),Z7075,(R u127 Z2866 127),(R u127 Z2866 127)⟩,Z4224⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4487 u100 100) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R Z5237 u106 106),Z1032,Z1032⟩,⟨(R Z1973 u118 118),(R (R Z5771 u106 106) u112 112),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3471,Z7428,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z389 1),(R Z4674 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,(R Z5364 u107 107),Z1210,Z1210⟩,⟨Z2310,Z6773,Z2310,Z2310⟩,⟨Z3696,Z7673,Z3696,Z3696⟩⟩,⟨⟨Z654,(R Z5013 u106 106),Z654,Z654⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5473 u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u116 Z2699 116),Z6901,(R u116 Z2699 116),(R u116 Z2699 116)⟩,(R Z4076 u100 100)⟩,⟨⟨Z877,(R Z5120 u112 112),Z877,Z877⟩,⟨Z1706,Z5627,Z1706,Z1706⟩,⟨(R u121 Z2961 121),Z7162,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4280 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4331 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,(R Z5149 u106 106),Z932,Z932⟩,⟨Z1777,(R Z5660 u100 100),Z1777,Z1777⟩,⟨Z3335,Z7235,Z3335,Z3335⟩⟩,⟨⟨Z267,Z4543,Z267,Z267⟩,⟨(R u54 Z1086 54),(R (R Z5292 u112 112) u114 114),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u71 Z2022 71),(R Z5825 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3545,Z7498,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z478 76),(R Z4914 u112 112),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1270 121),Z5393,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2402,Z6812,Z2402,Z2402⟩,⟨Z3757,Z7800,Z3757,Z3757⟩⟩,⟨⟨(R u7 Z719 7),Z5060,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1578 u63 63),Z5516,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6947,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4148⟩⟩,⟨⟨⟨Z35,Z4391,Z35,Z35⟩,⟨Z967,Z5169,Z967,Z967⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R (R Z5687 u100 100) u112 112) u114 114),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z3385,Z7299,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z308 7),(R Z4578 u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),Z5324,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2055,Z6718,Z2055,Z2055⟩,⟨Z3606,Z7556,Z3606,Z3606⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4956 u106 106),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5431 u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u57 Z2521 57),Z6851,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3823⟩,⟨⟨Z772,Z5080,Z772,Z772⟩,⟨(R u127 Z1598 127),Z5578,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2851 u63 63),Z7010,(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4450,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1000 116),Z5204,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1925,(R Z5738 u114 114),Z1925,Z1925⟩,⟨Z3443,Z7385,Z3443,Z3443⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4627 u114 114),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1182,Z5348,Z1182,Z1182⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6750,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3649,Z7613,Z3649,Z3649⟩⟩,⟨⟨Z623,Z4988,Z623,Z623⟩,⟨(R u28 Z1395 28),(R Z5451 u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2638 u52 52),Z6886,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3868⟩,⟨⟨(R u65 Z843 65),Z5102,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),(R (R Z5610 u106 106) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2878,Z7089,Z2878,Z2878⟩,Z4255⟩⟩,⟨⟨⟨Z164,(R Z4500 u100 100),Z164,Z164⟩,⟨Z1048,Z5243,Z1048,Z1048⟩,⟨(R u7 Z1986 7),(R Z5779 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3489,Z7439,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z415 65),(R Z4681 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1217,Z5370,Z1217,Z1217⟩,⟨(R u110 Z2322 110),Z6785,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3712,Z7705,Z3712,Z3712⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5021 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1484,(R Z5478 u107 107),Z1484,Z1484⟩,⟨Z2719,Z6909,Z2719,Z2719⟩,(R Z4088 u107 107)⟩,⟨⟨Z885,Z5124,Z885,Z885⟩,⟨Z1720,(R Z5633 u112 112),Z1720,Z1720⟩,⟨(R u57 Z3032 57),Z7191,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4290 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4342 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z942,(R Z5153 u106 106),Z942,Z942⟩,⟨Z1790,(R (R (R Z5666 u100 100) u106 106) u114 114),Z1790,Z1790⟩,⟨Z3353,Z7245,Z3353,Z3353⟩⟩,⟨⟨Z272,(R (R Z4556 u106 106) u107 107),Z272,Z272⟩,⟨Z1105,(R Z5300 u114 114),Z1105,Z1105⟩,⟨Z2032,(R (R Z5840 u112 112) u114 114),Z2032,Z2032⟩,⟨Z3550,Z7506,Z3550,Z3550⟩⟩,⟨⟨Z509,Z4918,Z509,Z509⟩,⟨(R u121 Z1277 121),(R Z5399 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2425 u63 63),Z6818,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3762,Z7824,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z725 7),(R Z5064 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1582,(R (R Z5525 u100 100) u112 112),Z1582,Z1582⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6963,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4156 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4410,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,(R Z5175 u112 112),Z971,Z971⟩,⟨Z1897,(R (R Z5693 u100 100) u114 114),Z1897,Z1897⟩,⟨Z3410,Z7314,Z3410,Z3410⟩⟩,⟨⟨(R u7 Z315 7),(R Z4591 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z5333 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2080 u72 72) u112 112),Z6724,(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,⟨Z3611,Z7579,Z3611,Z3611⟩⟩,⟨⟨(R u76 Z583 76),Z4961,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1349 28),(R Z5436 u112 112),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u121 Z2550 121),Z6860,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3829⟩,⟨⟨(R Z780 u12 12),Z5084,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u28 Z1612 28),(R Z5590 u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2855,Z7022,Z2855,Z2855⟩,(R Z4207 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4472 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1008,(R Z5212 u106 106),Z1008,Z1008⟩,⟨Z1951,Z5747,Z1951,Z1951⟩,⟨Z3449,Z7405,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z338 7),Z4636,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1200,(R (R Z5354 u100 100) u107 107),Z1200,Z1200⟩,⟨Z2202,Z6757,Z2202,Z2202⟩,⟨Z3661,Z7624,Z3661,Z3661⟩⟩,⟨⟨Z644,(R (R Z4996 u100 100) u114 114),Z644,Z644⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5461,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u116 Z2645 116),Z6890,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4052⟩,⟨⟨(R u65 Z851 65),(R Z5109 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),(R Z5614 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2911 116),Z7122,(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4263⟩⟩,⟨⟨⟨Z194,(R Z4515 u106 106),Z194,Z194⟩,⟨Z1054,(R (R Z5252 u100 100) u114 114),Z1054,Z1054⟩,⟨(R u7 Z1993 7),(R (R Z5790 u107 107) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3498,Z7462,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z427 65),Z4698,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1226,(R (R Z5376 u106 106) u114 114),Z1226,Z1226⟩,⟨(R u110 Z2328 110),Z6793,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3718,Z7713,Z3718,Z3718⟩⟩,⟨⟨(R u110 Z685 110),(R Z5030 u114 114),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5489 u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2757,Z6919,Z2757,Z2757⟩,Z4103⟩,⟨⟨Z895,(R Z5130 u100 100),Z895,Z895⟩,⟨Z1729,(R Z5639 u114 114),Z1729,Z1729⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7199,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,Z4298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4318,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z912 u114 114),(R Z5138 u106 106),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R Z5653 u100 100) u106 106),(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,⟨Z3318,Z7210,Z3318,Z3318⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4528 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,Z5265,Z1075,Z1075⟩,⟨(R u71 Z2010 71),(R (R Z5803 u107 107) u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3506,Z7476,Z3506,Z3506⟩⟩,⟨⟨Z440,Z4906,Z440,Z440⟩,⟨Z1235,(R (R Z5383 u107 107) u112 112),Z1235,Z1235⟩,⟨Z2339,Z6800,Z2339,Z2339⟩,⟨Z3735,Z7770,Z3735,Z3735⟩⟩,⟨⟨(R Z699 u94 94),(R Z5042 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1553,Z5500,Z1553,Z1553⟩,⟨(R (R Z2767 u118 118) u125 125),Z6927,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4126⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4354,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z950,(R Z5160 u107 107),Z950,Z950⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R (R Z5674 u100 100) u107 107) u114 114),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z3373,Z7267,Z3373,Z3373⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4564 u106 106) u112 112),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5317 u106 106),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2042,(R Z5857 u114 114),Z2042,Z2042⟩,⟨Z3585,Z7540,Z3585,Z3585⟩⟩,⟨⟨Z519,(R Z4946 u114 114),Z519,Z519⟩,⟨(R u28 Z1290 28),Z5408,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6832,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3782⟩,⟨⟨(R u71 Z742 71),Z5069,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1588 127),(R (R Z5544 u106 106) u112 112),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2828,Z6975,Z2828,Z2828⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4434 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z978 28),Z5184,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1914,(R (R Z5711 u106 106) u114 114),Z1914,Z1914⟩,⟨Z3422,Z7347,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4598 u107 107) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R Z5340 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z6734,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3619,Z7585,Z3619,Z3619⟩⟩,⟨⟨Z599,(R Z4979 u100 100),Z599,Z599⟩,⟨Z1381,(R (R Z5444 u100 100) u106 106),Z1381,Z1381⟩,⟨Z2626,Z6869,Z2626,Z2626⟩,Z3837⟩,⟨⟨(R u76 Z796 76),(R Z5093 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5595 u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u127 Z2862 127),Z7062,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4483 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R Z5223 u100 100),Z1023,Z1023⟩,⟨Z1963,(R Z5765 u106 106),Z1963,Z1963⟩,⟨Z3458,Z7418,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z343 7),(R Z4654 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1206,(R Z5359 u100 100),Z1206,Z1206⟩,⟨(R Z2213 u44 44),Z6765,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3689,Z7662,Z3689,Z3689⟩⟩,⟨⟨Z651,(R Z5003 u107 107),Z651,Z651⟩,⟨Z1458,(R Z5468 u106 106),Z1458,Z1458⟩,⟨Z2658,Z6896,Z2658,Z2658⟩,Z4067⟩,⟨⟨Z864,(R Z5117 u106 106),Z864,Z864⟩,⟨(R u65 Z1701 65),(R Z5621 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2946 57),Z7152,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4275 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4326,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z916 u114 114),Z5143,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1770,(R (R Z5657 u100 100) u114 114),Z1770,Z1770⟩,⟨Z3322,Z7222,Z3322,Z3322⟩⟩,⟨⟨Z247,Z4539,Z247,Z247⟩,⟨(R u54 Z1080 54),(R Z5282 u107 107),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2018 71),(R (R Z5817 u112 112) u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3522,Z7494,Z3522,Z3522⟩⟩,⟨⟨(R Z464 u12 12),(R Z4911 u106 106),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1254 57),(R Z5387 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z6807,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3750,Z7782,Z3750,Z3750⟩⟩,⟨⟨(R u7 Z713 7),Z5051,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1574,(R Z5512 u107 107),Z1574,Z1574⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6940,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,Z4139⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4379,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,(R Z5166 u114 114),Z961,Z961⟩,⟨Z1825,(R (R Z5681 u100 100) u114 114),Z1825,Z1825⟩,⟨Z3380,Z7280,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z304 7),(R Z4570 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R Z5321 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,Z6715,Z2052,Z2052⟩,⟨Z3593,Z7551,Z3593,Z3593⟩⟩,⟨⟨(R Z545 u107 107),Z4952,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5421 u106 106),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u57 Z2509 57),Z6848,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3818⟩,⟨⟨(R u71 Z749 71),Z5077,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1594 127),(R (R Z5566 u112 112) u114 114),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2848,Z6986,Z2848,Z2848⟩,Z4179⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4446 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z987 28),(R Z5199 u107 107),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1922,(R Z5726 u114 114),Z1922,Z1922⟩,⟨Z3428,Z7377,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z330 71),(R Z4623 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R Z5345 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z6743,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3644,Z7606,Z3644,Z3644⟩⟩,⟨⟨Z615,(R Z4985 u114 114),Z615,Z615⟩,⟨(R (R Z1391 u92 92) u123 123),(R (R Z5448 u100 100) u114 114),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R Z2634 u52 52),Z6877,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3854⟩,⟨⟨(R u1 Z817 1),Z5097,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5605,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u127 Z2868 127),Z7076,(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨Z160,(R (R Z4490 u100 100) u114 114),Z160,Z160⟩,⟨Z1044,(R Z5238 u107 107),Z1044,Z1044⟩,⟨Z1977,(R (R Z5774 u106 106) u114 114),Z1977,Z1977⟩,⟨Z3472,Z7431,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z392 1),(R Z4675 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,(R Z5367 u114 114),Z1212,Z1212⟩,⟨(R (R Z2316 u46 46) u61 61),Z6774,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3707,Z7675,Z3707,Z3707⟩⟩,⟨⟨Z657,(R (R Z5014 u106 106) u112 112),Z657,Z657⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5474 u107 107) u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u124 (R u116 Z2701 116) 124),Z6903,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,Z4079⟩,⟨⟨Z879,(R Z5121 u114 114),Z879,Z879⟩,⟨Z1712,Z5628,Z1712,Z1712⟩,⟨(R u121 Z2962 121),Z7179,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4332 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,(R (R Z5150 u106 106) u112 112),Z938,Z938⟩,⟨Z1782,(R (R (R Z5663 u100 100) u106 106) u107 107),Z1782,Z1782⟩,⟨Z3341,Z7239,Z3341,Z3341⟩⟩,⟨⟨Z268,Z4544,Z268,Z268⟩,⟨Z1088,(R Z5295 u112 112),Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z5829,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3546,Z7500,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z480 76),(R Z4915 u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1271 121),Z5394,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2403,Z6813,Z2403,Z2403⟩,⟨Z3758,Z7803,Z3758,Z3758⟩⟩,⟨⟨(R u7 Z720 7),(R Z5061 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1579 u63 63),(R Z5521 u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6951,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,(R Z4150 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4399 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z968,(R (R Z5172 u112 112) u114 114),Z968,Z968⟩,⟨Z1871,(R (R Z5688 u100 100) u112 112),Z1871,Z1871⟩,⟨Z3386,Z7300,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z309 7),(R Z4579 u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),(R Z5328 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2059,Z6719,Z2059,Z2059⟩,⟨Z3608,Z7560,Z3608,Z3608⟩⟩,⟨⟨(R u76 Z577 76),(R Z4957 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1341,(R Z5433 u106 106),Z1341,Z1341⟩,⟨(R u121 Z2544 121),Z6856,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3824⟩,⟨⟨Z773,(R Z5081 u112 112),Z773,Z773⟩,⟨Z1600,(R Z5587 u100 100),Z1600,Z1600⟩,⟨Z2852,Z7011,Z2852,Z2852⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4451,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1002,Z5205,Z1002,Z1002⟩,⟨Z1928,(R Z5739 u114 114),Z1928,Z1928⟩,⟨Z3445,Z7387,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z335 7),(R Z4628 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1193,Z5349,Z1193,Z1193⟩,⟨(R (R Z2160 u44 44) u58 58),Z6752,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3651,Z7618,Z3651,Z3651⟩⟩,⟨⟨Z625,(R Z4991 u100 100),Z625,Z625⟩,⟨(R u28 Z1396 28),(R Z5454 u106 106),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u116 Z2640 116),Z6887,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3875⟩,⟨⟨(R u65 Z845 65),(R Z5103 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),(R (R Z5611 u106 106) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2888,Z7101,Z2888,Z2888⟩,Z4256⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4502 u100 100),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1049,Z5244,Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R Z5780 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3491,Z7441,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z418 65),(R Z4682 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1219,(R (R Z5373 u106 106) u107 107),Z1219,Z1219⟩,⟨(R u110 Z2323 110),Z6786,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3713,Z7706,Z3713,Z3713⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5022 u107 107) u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1485,(R Z5482 u114 114),Z1485,Z1485⟩,⟨(R u54 Z2729 54),Z6911,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4091⟩,⟨⟨Z887,(R Z5127 u100 100),Z887,Z887⟩,⟨Z1723,(R Z5634 u112 112),Z1723,Z1723⟩,⟨(R u57 Z3033 57),Z7193,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4291 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4343 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R Z5154 u106 106),Z943,Z943⟩,⟨Z1791,(R (R Z5667 u100 100) u106 106),Z1791,Z1791⟩,⟨Z3355,Z7259,Z3355,Z3355⟩⟩,⟨⟨Z290,(R Z4558 u106 106),Z290,Z290⟩,⟨Z1114,Z5304,Z1114,Z1114⟩,⟨Z2033,(R Z5843 u112 112),Z2033,Z2033⟩,⟨Z3570,Z7515,Z3570,Z3570⟩⟩,⟨⟨Z512,(R Z4925 u100 100),Z512,Z512⟩,⟨(R u121 Z1279 121),(R Z5400 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u127 Z2441 127),Z6821,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3763,Z7826,Z3763,Z3763⟩⟩,⟨⟨(R u71 Z733 71),Z5065,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1583 127),(R (R Z5526 u100 100) u114 114),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6964,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4412,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z972 28),(R Z5178 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1900,(R (R Z5694 u100 100) u114 114),Z1900,Z1900⟩,⟨Z3412,Z7323,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z316 7),(R Z4592 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z5334 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),Z6725,(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨Z3612,Z7580,Z3612,Z3612⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4963,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u28 Z1350 28),(R Z5437 u114 114),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u121 Z2551 121),Z6862,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3830⟩,⟨⟨(R Z783 u12 12),Z5085,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1614,(R (R Z5591 u100 100) u112 112),Z1614,Z1614⟩,⟨(R u127 Z2856 127),Z7026,(R u127 Z2856 127),(R u127 Z2856 127)⟩,Z4212⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4474 u100 100) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 Z1009 116),(R Z5216 u114 114),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u110 Z1952 110),(R (R (R Z5755 u106 106) u107 107) u114 114),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z3451,Z7411,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z339 7),Z4638,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1202,(R Z5355 u100 100),Z1202,Z1202⟩,⟨Z2206,Z6758,Z2206,Z2206⟩,⟨Z3663,Z7636,Z3663,Z3663⟩⟩,⟨⟨Z646,(R Z4997 u100 100),Z646,Z646⟩,⟨(R (R u28 (R Z1418 u12 12) 28) u60 60),(R (R Z5464 u106 106) u107 107),(R (R u28 (R Z1418 u12 12) 28) u60 60),(R (R u28 (R Z1418 u12 12) 28) u60 60)⟩,⟨(R u116 Z2646 116),Z6892,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4056⟩,⟨⟨(R u65 Z853 65),Z5111,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),(R Z5617 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2914,Z7139,Z2914,Z2914⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4520 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,(R Z5254 u100 100),Z1058,Z1058⟩,⟨(R u7 Z1995 7),(R Z5793 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3500,Z7463,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z428 65),Z4699,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1229 u72 72),(R Z5377 u106 106),(R Z1229 u72 72),(R Z1229 u72 72)⟩,⟨(R u110 Z2330 110),Z6794,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3719,Z7718,Z3719,Z3719⟩⟩,⟨⟨(R u110 Z687 110),Z5031,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5491 u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2758,Z6920,Z2758,Z2758⟩,Z4108⟩,⟨⟨Z901,(R (R Z5131 u100 100) u112 112),Z901,Z901⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),(R Z5640 u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7203,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,Z4300⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31643 ok31643)
