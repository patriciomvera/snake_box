import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s33600 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 8855211858086892765208) (lf 155659) (lf 155659)) (node (lf 35737416622121) (lf 1026915279751872556) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120885333) (lf 1080980466318344256) (lf 8120885333) (lf 8120885333)) (node (lf 16712130745) (lf 91262015537164) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182836931263069331474) (lf 9150593950447406153752) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 104466155389082) (lf 1008908577555300404) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510338129) (lf 8855446071655795523656) (lf 6510338129) (lf 6510338129)) (node (lf 3211559) (lf 7453232287984164061210) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 94562295316520) (lf 4228128799) (lf 4228128799)) (node (lf 118211393167559) (lf 1080987063388209204) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500755017) (lf 8855419057754612645974) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 7305703377987562766374) (lf 3318163) (lf 3318163))) (node (node (lf 126456052433063) (lf 1144024264971190312) (lf 126456052433063) (lf 126456052433063)) (node (lf 14966972615) (lf 8855473083357955145782) (lf 14966972615) (lf 14966972615)) (node (lf 131407411994831) (lf 101165136265224) (lf 131407411994831) (lf 131407411994831)) (node (lf 1053936877918584843) (lf 8781587032269226901566) (lf 1053936877918584843) (lf 1053936877918584843)))) (node (node (node (lf 79791760605869320014209030) (lf 819738699360550936) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1080961229026328720) (lf 8043735273822407524396) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8120967193) (lf 1117012562409111616) (lf 8120967193) (lf 8120967193)) (node (lf 2089185) (lf 1044917583901540372) (lf 2089185) (lf 2089185))) (node (node (lf 117659959230615) (lf 1008892084880736284) (lf 117659959230615) (lf 117659959230615)) (node (lf 35738356211759) (lf 131948912050228) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772459235) (lf 8412670172889455689804) (lf 15772459235) (lf 15772459235)) (node (lf 3309873) (lf 828759099197227040) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 109955995041832) (lf 14966579351) (lf 14966579351)) (node (lf 7047094345) (lf 1144046255204073524) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803303) (lf 9150666042126304673878) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391851) (lf 8781695105466144456742) (lf 3391851) (lf 3391851))) (node (node (lf 90067113590792198824411146) (lf 1080981565829988392) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553901350691461164236816) (lf 1144016568389730362) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1657386792662138928) (lf 130849265975304) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 981886979388424203))) (node (node (node (lf 647199) (lf 1143997876692058136) (lf 647199) (lf 647199)) (node (lf 11437512780695877238806) (lf 9371927868729675431980) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489244826) (lf 1144040757645852736) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326217) (lf 122058139484180) (lf 3326217) (lf 3326217))) (node (node (lf 101165808427158) (lf 981870486713958428) (lf 101165808427158) (lf 101165808427158)) (node (lf 860289795624386718) (lf 1008918473160097844) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 56631493189671) (lf 9372026965513663807564) (lf 56631493189671) (lf 56631493189671)) (node (lf 3547567) (lf 101166210138148) (lf 3547567) (lf 3547567))) (node (node (lf 123705863938201) (lf 1026920777309929512) (lf 123705863938201) (lf 123705863938201)) (node (lf 129207314784459) (lf 981884780365217846) (lf 129207314784459) (lf 129207314784459)) (node (lf 13355938164155175485482) (lf 9371981940512506298464) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3539313) (lf 8560145030894435418160) (lf 3539313) (lf 3539313))) (node (node (lf 3288703013) (lf 1117024657037197352) (lf 3288703013) (lf 3288703013)) (node (lf 8855446076609906966672) (lf 8486529196882861523002) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 811091) (lf 114361557975048) (lf 811091) (lf 811091)) (lf 1053954470104891403))) (node (node (node (lf 3288473609) (lf 8634031073187070640152) (lf 3288473609) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 954863182198259764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658228184424395685918) (lf 9371900862525073948744) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227927) (lf 6494001593950499291158) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 1008892084880932892) (lf 1286173) (lf 1286173)) (node (lf 1679561) (lf 1008923970718318644) (lf 1679561) (lf 1679561)) (node (lf 135805726941351) (lf 8486529211176512684116) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244369) (lf 127555697704996) (lf 3244369) (lf 3244369))) (node (node (lf 55528894341157) (lf 123151745286184) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465223) (lf 7822338321638029361206) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574767) (lf 9372063010803357253738) (lf 69826572574767) (lf 69826572574767)) (node (lf 3408255) (lf 936859785516154954) (lf 3408255) (lf 3408255))) (node (node (lf 4228243495) (lf 1144008871808237612) (lf 4228243495) (lf 4228243495)) (node (lf 6376054855) (lf 954875276826345536) (lf 6376054855) (lf 6376054855)) (node (lf 8523800679) (lf 2416082956) (lf 8523800679) (lf 8523800679)) (lf 8412417942723020161048)))) (node (node (node (node (lf 548883) (lf 900803493190074392) (lf 548883) (lf 548883)) (node (lf 62126769446957) (lf 1116987273641459756) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510272537) (lf 1008923970718318656) (lf 6510272537) (lf 6510272537)) (node (lf 69826438225983) (lf 1044926379994693644) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 47832447000599) (lf 9150611964845915668504) (lf 47832447000599) (lf 47832447000599)) (node (lf 483373) (lf 1080966172666970164) (lf 483373) (lf 483373)) (node (lf 1585320401457250336) (lf 9150611991234194735176) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326247) (lf 7453250302382673575962) (lf 3326247) (lf 3326247))) (node (node (lf 6375596059) (lf 963864884028997672) (lf 6375596059) (lf 6375596059)) (node (lf 117661570236615) (lf 1053967664244621364) (lf 117661570236615) (lf 117661570236615)) (node (lf 62129454227529) (lf 8634085150467459645526) (lf 62129454227529) (lf 62129454227529)) (node (lf 3514795) (lf 909828290939273254) (lf 3514795) (lf 3514795))) (node (node (lf 57727112241189) (lf 1053954470104891432) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 9372062982216054931510) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017742) (lf 87963346403336) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 116553870114827) (lf 8560226107782356140102) (lf 116553870114827) (lf 116553870114827)))) (node (node (node (lf 614411) (lf 8264979098121896673304) (lf 614411) (lf 614411)) (node (lf 3691421747) (lf 8855392013067104190508) (lf 3691421747) (lf 3691421747)) (node (lf 52232909905995) (lf 1053965465221333056) (lf 52232909905995) (lf 52232909905995)) (node (lf 139654621692128) (lf 1044923081459761172) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 18143619768341) (lf 7379472334386467536924) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216705567) (lf 954873077803057204) (lf 69823216705567) (lf 69823216705567)) (node (lf 195720049893474) (lf 8412679180088710447180) (lf 195720049893474) (lf 195720049893474)) (node (lf 3522869) (lf 891813892027105312) (lf 3522869) (lf 3522869))) (node (node (lf 35736342749213) (lf 119852807651368) (lf 35736342749213) (lf 35736342749213)) (node (lf 14027399367) (lf 7822257256844736544822) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388489) (lf 8855446081551400173658) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162479) (lf 999900283755282474) (lf 3162479) (lf 3162479))) (node (node (lf 129204361732267) (lf 1026943867054456872) (lf 129204361732267) (lf 129204361732267)) (node (lf 123709085573321) (lf 8486403096093294919738) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194345) (lf 891803990382395400) (lf 16175194345) (lf 16175194345)) (lf 117653516058635))) (node (node (node (lf 1433745) (lf 8265042148516679974936) (lf 1433745) (lf 1433745)) (node (lf 105015777091751) (lf 9150593961442522431532) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034775) (lf 1117024657037197376) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326221) (lf 936857579513495572) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 1053928081825628188) (lf 1269787) (lf 1269787)) (node (lf 1144019320927797406) (lf 1117004865827602484) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 108203214782563847118798886) (lf 8486466160781729382484) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 101166478606372) (lf 3260743) (lf 3260743))) (node (node (lf 1008894837821505688) (lf 954865381221548072) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1053962173398221003) (lf 1053942375476887606) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 129207851638955) (lf 9372026976508780085344) (lf 129207851638955) (lf 129207851638955)) (node (lf 3252619) (lf 8781695110963702595632) (lf 3252619) (lf 3252619))) (node (node (lf 11812577450) (lf 94562295382060) (lf 11812577450) (lf 11812577450)) (node (lf 5839167571) (lf 9372062984415078187066) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 936853181466918920) (lf 2023651) (lf 2023651)) (lf 1144034160575987723))) (node (node (node (lf 5436219409) (lf 8265105198911463276568) (lf 5436219409) (lf 5436219409)) (node (lf 136351858475160) (lf 1026920777309929524) (lf 136351858475160) (lf 136351858475160)) (node (lf 140202833862871) (lf 8634040106774604464200) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162395) (lf 828759098526138390) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 1080949679992602652) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369674957) (lf 1080981565829988404) (lf 15369674957) (lf 15369674957)) (node (lf 8781695141208057757862) (lf 9371972926716181774420) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391829) (lf 1044939574134423588) (lf 3391829) (lf 3391829))) (node (node (lf 30239724216359) (lf 131948912050216) (lf 30239724216359) (lf 30239724216359)) (node (lf 6375989323) (lf 9150539923744552026166) (lf 6375989323) (lf 6375989323)) (node (lf 110621361578709332567834670) (lf 2416017416) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3539327) (lf 999913478834339920) (lf 3539327) (lf 3539327))) (node (node (lf 11879702695) (lf 8412535047308448284716) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 1026932871938015296) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 12348194828) (lf 7986667575) (lf 7986667575)) (lf 774702701744554008)))) (node (node (node (node (lf 319495) (lf 981868287690702872) (lf 319495) (lf 319495)) (node (lf 91882494582086001678942224) (lf 8043681230626878980140) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510256201) (lf 1080981565829988416) (lf 6510256201) (lf 6510256201)) (node (lf 1720444884026638398) (lf 108863999754252) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 84023517546408279848181766) (lf 9150638986443679940632) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 532509) (lf 112155286831156) (lf 532509) (lf 532509)) (node (lf 15101206689) (lf 9150620998433449492552) (lf 15101206689) (lf 15101206689)) (node (lf 3162411) (lf 7674701303260138422298) (lf 3162411) (lf 3162411))) (node (node (lf 10805829787) (lf 1035922479140667432) (lf 10805829787) (lf 10805829787)) (node (lf 126458200178887) (lf 1053968763756265524) (lf 126458200178887) (lf 126458200178887)) (node (lf 57731139051561) (lf 8486529212276024311894) (lf 57731139051561) (lf 57731139051561)) (node (lf 3457381) (lf 1071957877524906022) (lf 3457381) (lf 3457381))) (node (node (lf 26940786647049) (lf 1035944469373550632) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843418185) (lf 963872580610555962) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762097385646) (lf 1044923081459761160) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 128649974415371) (lf 8781695128555888640080) (lf 128649974415371) (lf 128649974415371)))) (node (node (node (lf 139275) (lf 963853888912883736) (lf 139275) (lf 139275)) (node (lf 12483739827) (lf 8265105209906579554348) (lf 12483739827) (lf 12483739827)) (node (lf 1558297154224209946) (lf 1035953265466703936) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3449251) (lf 101166210138132) (lf 3449251) (lf 3449251))) (node (node (lf 2214797335) (lf 8486276978811053899804) (lf 2214797335) (lf 2214797335)) (node (lf 96114251527134608588390430) (lf 1026930672914726964) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 195720049893412) (lf 8855446073854818779212) (lf 195720049893412) (lf 195720049893412)) (node (lf 3162431) (lf 7674701306558673305632) (lf 3162431) (lf 3162431))) (node (node (lf 53330676293657) (lf 128649974415400) (lf 53330676293657) (lf 53330676293657)) (node (lf 127557309112518) (lf 8412553067204515938358) (lf 127557309112518) (lf 127557309112518)) (node (lf 1117024664621465800) (lf 9372063002007264231514) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3309935) (lf 891813893100847152) (lf 3309935) (lf 3309935))) (node (node (lf 128654538801323) (lf 1053967664244621352) (lf 128654538801323) (lf 128654538801323)) (node (lf 132505178579089) (lf 8043735281518988918842) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194289) (lf 855780690384781320) (lf 16175194289) (lf 16175194289)) (lf 125351036977163))) (node (node (node (lf 1695919) (lf 8855337958876459368472) (lf 1695919) (lf 1695919)) (node (lf 100617327796375) (lf 9371972904725949218860) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701903) (lf 8633995070778330677320) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260687) (lf 7453178242589612261398) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897410068490) (lf 819740898383806492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 1008922871206674484) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777095) (lf 9371909876321398472788) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195211) (lf 999895880608120868) (lf 3195211) (lf 3195211))) (node (node (lf 2617548835) (lf 1026922976333217832) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921869) (lf 7822320307239519846454) (lf 44535388921869) (lf 44535388921869)) (node (lf 129207784521898) (lf 9150621013826612281444) (lf 129207784521898) (lf 129207784521898)) (node (lf 3449251) (lf 999903583229689918) (lf 3449251) (lf 3449251))) (node (node (lf 1433647) (lf 963864884029063212) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 981894675969933376) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 999907975236206600) (lf 1859763) (lf 1859763)) (lf 1053967664244621323))) (node (node (node (lf 114361021759633) (lf 9150548914451132366872) (lf 114361021759633) (lf 114361021759633)) (node (lf 4228341803) (lf 1116992771199516724) (lf 4228341803) (lf 4228341803)) (node (lf 122610245099679) (lf 8265123239698251857992) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178785) (lf 891813891356016662) (lf 3178785) (lf 3178785))) (node (node (lf 1946329101) (lf 8855419025868775440412) (lf 1946329101) (lf 1946329101)) (node (lf 125358554317000) (lf 1026940568519524404) (lf 125358554317000) (lf 125358554317000)) (node (lf 1908841) (lf 9371981933915436531796) (lf 1908841) (lf 1908841)) (node (lf 3391835) (lf 999910174259494948) (lf 3391835) (lf 3391835))) (node (node (lf 88858040197222780681601030) (lf 954873077803057192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449862223) (lf 9371909859828724056118) (lf 7449862223) (lf 7449862223)) (node (lf 110621361574202983892762670) (lf 87963077869576) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 85766202163211) (lf 1071978769453793374) (lf 85766202163211) (lf 85766202163211))) (node (node (lf 12819226795) (lf 8412553061706957799468) (lf 12819226795) (lf 12819226795)) (node (lf 122609976533143) (lf 1117004865827602496) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783975) (lf 114354578161676) (lf 17114783975) (lf 17114783975)) (lf 1026904284635398168)))) (node (node (node (node (lf 9740061028098951421958) (lf 1053925882802372632) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 132503030833297) (lf 9371846803936382615596) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704851481) (lf 1026940568519524416) (lf 5704851481) (lf 5704851481)) (node (lf 140203773386943) (lf 999913472794427404) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 118209782161559) (lf 774704900767809564) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564735) (lf 123151745286196) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 9371999941716876279880) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 1044923081459793952) (lf 3309867) (lf 3309867))) (node (node (lf 10671579287) (lf 1144008871808172072) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 1080992560946430004) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500509225) (lf 9371972927815693402198) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408231) (lf 8560145025396877279270) (lf 3408231) (lf 3408231))) (node (node (lf 10920940892388331929636) (lf 981902372551442472) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 101553310987325458780586000) (lf 1035930175722225722) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856913457) (lf 108856349065224) (lf 62129856913457) (lf 62129856913457)) (lf 139646432870411))) (node (node (node (lf 253963) (lf 1035911484024553496) (lf 253963) (lf 253963)) (node (lf 1499191) (lf 8265123224305089069100) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 1144039658134208576) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 999895880608120852) (lf 3211529) (lf 3211529))) (node (node (lf 1677893641) (lf 900805692213329948) (lf 1677893641) (lf 1677893641)) (node (lf 140200551866551) (lf 1117002666804314164) (lf 140200551866551) (lf 140200551866551)) (node (lf 61029942616135) (lf 9371972922318135263308) (lf 61029942616135) (lf 61029942616135)) (node (lf 3350935) (lf 8560226086891635212320) (lf 3350935) (lf 3350935))) (node (node (lf 88521357631641) (lf 837769590141796392) (lf 88521357631641) (lf 88521357631641)) (node (lf 99740291233317385855918090) (lf 900819985864589366) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630363545429098570) (lf 9150612004428334268512) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441009) (lf 1044936280431722544) (lf 3441009) (lf 3441009))) (node (node (lf 3288703019) (lf 1053968763756265512) (lf 3288703019) (lf 3288703019)) (node (lf 132506252353681) (lf 8265105217603160948794) (lf 132506252353681) (lf 132506252353681)) (node (lf 16174948529) (lf 1044931877552914440) (lf 16174948529) (lf 16174948529)) (lf 136347495432203))) (node (node (node (lf 2214731789) (lf 9371864807339775852568) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 837769590141796404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105785658228184424664186958) (lf 8486457146985404858440) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3195157) (lf 8560009908611962896406) (lf 3195157) (lf 3195157))) (node (node (lf 120409073901723) (lf 918820090991345692) (lf 120409073901723) (lf 120409073901723)) (node (lf 5570617411) (lf 1080980466318344244) (lf 5570617411) (lf 5570617411)) (node (lf 131407143526599) (lf 8634085149367948017748) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457357) (lf 108863999754276) (lf 3457357) (lf 3457357))) (node (node (lf 55528088969251) (lf 112155286831144) (lf 55528088969251) (lf 55528088969251)) (node (lf 14027432139) (lf 8633977046484216512566) (lf 14027432139) (lf 14027432139)) (node (lf 62129856929871) (lf 9150666049822886068324) (lf 62129856929871) (lf 62129856929871)) (node (lf 3219847) (lf 936857586492899398) (lf 3219847) (lf 3219847))) (node (node (lf 7449485359) (lf 1035922479140732972) (lf 7449485359) (lf 7449485359)) (node (lf 186922681647124) (lf 1053952271081603136) (lf 186922681647124) (lf 186922681647124)) (node (lf 8523817079) (lf 1071984262045827080) (lf 8523817079) (lf 8523817079)) (lf 1144046255204073483))) (node (node (node (lf 29139004497941) (lf 8412724187497681911832) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911211163) (lf 918836583665713204) (lf 105015911211163) (lf 105015911211163)) (node (lf 9371954918371161194654) (lf 9371927884122838220872) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3326241) (lf 828750302701420570) (lf 3326241) (lf 3326241))) (node (node (lf 1310877) (lf 9371954881531346681884) (lf 1310877) (lf 1310877)) (node (lf 98531217785703672605851654) (lf 1144034160575987764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 9150666041026793046100) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162463) (lf 828755801064947750) (lf 3162463) (lf 3162463))) (node (node (lf 127005875364007) (lf 1035937872303685672) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040730831) (lf 9371954895824997842998) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735783) (lf 127550328307720) (lf 140203907735783) (lf 140203907735783)) (node (lf 139646432772107) (lf 8781541996272953114686) (lf 139646432772107) (lf 139646432772107))) (node (node (lf 16040583343) (lf 954857684640202796) (lf 16040583343) (lf 16040583343)) (node (lf 1108003719927611542) (lf 1008922871206674496) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577781943) (lf 765696601867108364) (lf 16577781943) (lf 16577781943)) (lf 7379472332187444281368))))) (node (node (node (node (node (lf 286731) (lf 819738698689445912) (lf 286731) (lf 286731)) (node (lf 62125695688745) (lf 1035922479140831276) (lf 62125695688745) (lf 62125695688745)) (node (lf 5839167513) (lf 1117009263874179136) (lf 5839167513) (lf 5839167513)) (node (lf 16712016057) (lf 12348325900) (lf 16712016057) (lf 16712016057))) (node (node (lf 10182981046451145187346) (lf 9371954879332323426328) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 102816283967642) (lf 1026922976333217844) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510338081) (lf 9150593976835685220424) (lf 6510338081) (lf 6510338081)) (node (lf 3227943) (lf 7674593216869081333786) (lf 3227943) (lf 3227943))) (node (node (lf 6375612447) (lf 900814488306286632) (lf 6375612447) (lf 6375612447)) (node (lf 127007486189767) (lf 1117015860944044084) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500754985) (lf 9150566962934502342742) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342687) (lf 8560081975002093977638) (lf 3342687) (lf 3342687))) (node (node (lf 126456052433063) (lf 963882476215304232) (lf 126456052433063) (lf 126456052433063)) (node (lf 16040714439) (lf 9371981917422762115126) (lf 16040714439) (lf 16040714439)) (node (lf 131407411994799) (lf 936831191234035720) (lf 131407411994799) (lf 131407411994799)) (node (lf 102258474123275) (lf 8560289153779092930622) (lf 102258474123275) (lf 102258474123275)))) (node (node (node (lf 106507) (lf 8264961083723387158552) (lf 106507) (lf 106507)) (node (lf 131953275027600) (lf 8265096202707324796972) (lf 131953275027600) (lf 131953275027600)) (node (lf 8120770585) (lf 1144034160575987776) (lf 8120770585) (lf 8120770585)) (node (lf 2040049) (lf 936833390257324052) (lf 2040049) (lf 2040049))) (node (node (lf 963870386419859607) (lf 1026906483658653724) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 69823350956087) (lf 136347495432244) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772475619) (lf 8486457149184428113996) (lf 15772475619) (lf 15772475619)) (node (lf 3326257) (lf 7674638256163890004000) (lf 3326257) (lf 3326257))) (node (node (lf 14966841503) (lf 112155286732840) (lf 14966841503) (lf 14966841503)) (node (lf 5436416009) (lf 1144050653250650164) (lf 5436416009) (lf 5436416009)) (node (lf 132506789404873) (lf 9372026971011221946454) (lf 132506789404873) (lf 132506789404873)) (node (lf 3441003) (lf 828759099868315690) (lf 3441003) (lf 3441003))) (node (node (lf 90068884478223274941366282) (lf 1144031961552699432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912858317001) (lf 7822320309438543102010) (lf 114912858317001) (lf 114912858317001)) (node (lf 1657386792661942320) (lf 792724797103849480) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 109955995140103))) (node (node (node (lf 647215) (lf 7527172385566955733016) (lf 647215) (lf 647215)) (node (lf 105015777091763) (lf 8412724198492798189612) (lf 105015777091763) (lf 105015777091763)) (node (lf 122060489179290) (lf 1080992560946430016) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195149) (lf 130854232637460) (lf 3195149) (lf 3195149))) (node (node (lf 12349284502) (lf 1008892084880834588) (lf 12349284502) (lf 12349284502)) (node (lf 1144019321196298414) (lf 1026932871938015284) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 65428391780423) (lf 9372062994310682837068) (lf 65428391780423) (lf 65428391780423)) (node (lf 3162439) (lf 891803990382395428) (lf 3162439) (lf 3162439))) (node (node (lf 123705863938193) (lf 1144014369366392872) (lf 123705863938193) (lf 123705863938193)) (node (lf 129207314800843) (lf 1008906378532094006) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962059) (lf 8855491120846208843872) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359091) (lf 8191291214212866113584) (lf 3359091) (lf 3359091))) (node (node (lf 26941055082509) (lf 1144046255204073512) (lf 26941055082509) (lf 26941055082509)) (node (lf 8855446076609906933904) (lf 8855464078357723643962) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811059) (lf 122058139484168) (lf 811059) (lf 811059)) (lf 1144026463994478603))) (node (node (node (lf 5435957257) (lf 8855392002071987912728) (lf 5435957257) (lf 5435957257)) (node (lf 136901614297241) (lf 963870381587218484) (lf 136901614297241) (lf 136901614297241)) (node (lf 105785658223678075989245982) (lf 8043744296414825070664) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277079) (lf 828753600967917590) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 1026906483658850332) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369674953) (lf 1026938369496236084) (lf 15369674953) (lf 15369674953)) (node (lf 131407143297191) (lf 8634103163766457532500) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260753) (lf 130854232637476) (lf 3260753) (lf 3260753))) (node (node (lf 10773132750418941878306) (lf 125351036977192) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 6376005711) (lf 9150503894947532996662) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324327) (lf 1342275592) (lf 69826438324327) (lf 69826438324327)) (node (lf 3441023) (lf 999910180299456586) (lf 3441023) (lf 3441023))) (node (node (lf 7449468967) (lf 819749694476828716) (lf 7449468967) (lf 7449468967)) (node (lf 6376054807) (lf 963882476215304256) (lf 6376054807) (lf 6376054807)) (node (lf 8523800663) (lf 91262015406092) (lf 8523800663) (lf 8523800663)) (lf 8486204919017992585240)))) (node (node (node (node (lf 548899) (lf 918817891967991832) (lf 548899) (lf 548899)) (node (lf 62126769446953) (lf 1144008871808335916) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120885321) (lf 1026938369496236096) (lf 8120885321) (lf 8120885321)) (node (lf 1720444884563640414) (lf 101166478606348) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 84022336846697872777953286) (lf 9371972893730832941080) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 483357) (lf 1116994970222805044) (lf 483357) (lf 483357)) (node (lf 15101321425) (lf 9371972920119112007752) (lf 15101321425) (lf 15101321425)) (node (lf 3408169) (lf 7453277323980437848090) (lf 3408169) (lf 3408169))) (node (node (lf 4228112407) (lf 981879282806915112) (lf 4228112407) (lf 4228112407)) (node (lf 126457663258823) (lf 1080989262411497524) (lf 126457663258823) (lf 126457663258823)) (node (lf 62129454227497) (lf 8855446079352376918102) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375461) (lf 936849888703545382) (lf 3375461) (lf 3375461))) (node (node (lf 26940786663433) (lf 963886874261880872) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434573) (lf 900822184887844922) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762366017710) (lf 747685501624123400) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 119852807651339) (lf 8191291228506517274698) (lf 119852807651339) (lf 119852807651339)))) (node (node (node (lf 9887652997286160605194) (lf 900803493190172696) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3959857203) (lf 9150539918246993887276) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 1080987063388209216) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 96760244764692) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 7822194192156302082076) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216672815) (lf 963880277192015924) (lf 69823216672815) (lf 69823216672815)) (node (lf 1603338648727339044) (lf 8855401037858544992332) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359031) (lf 909828290536620064) (lf 3359031) (lf 3359031))) (node (node (lf 35736342732825) (lf 123151745187880) (lf 35736342732825) (lf 35736342732825)) (node (lf 15638012103) (lf 7896044233139708969014) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899593) (lf 9150593986731289870426) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244399) (lf 8560199070791429079082) (lf 3244399) (lf 3244399))) (node (node (lf 129205167038635) (lf 1035951066443415592) (lf 129205167038635) (lf 129205167038635)) (node (lf 132505178595529) (lf 9371846811632964010042) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074449) (lf 1044926379994693640) (lf 132507192074449) (lf 132507192074449)) (lf 119852807749643))) (node (node (node (lf 1695889) (lf 8412616101106624823320) (lf 1695889) (lf 1695889)) (node (lf 105015777091735) (lf 9371954890327439704108) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701915) (lf 1144046255204073536) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 999913472794427412) (lf 3162383) (lf 3162383))) (node (node (lf 50031738740763) (lf 1080949679992504348) (lf 50031738740763) (lf 50031738740763)) (node (lf 9371806279240076607646) (lf 1144026463994478644) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 108203214755541699262988326) (lf 8634040113371674230868) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293511) (lf 101166881308708) (lf 3293511) (lf 3293511))) (node (node (lf 1008894837821505680) (lf 963872580610506792) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 128657491853515) (lf 1080963973643763766) (lf 128657491853515) (lf 128657491853515)) (node (lf 130857656139978) (lf 9372063005305799114848) (lf 130857656139978) (lf 130857656139978)) (node (lf 3375481) (lf 891817192172601406) (lf 3375481) (lf 3375481))) (node (node (lf 11812577450) (lf 900814488306352172) (lf 11812577450) (lf 11812577450)) (node (lf 6107603027) (lf 918844280247222336) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 999903577189629960) (lf 2023635) (lf 2023635)) (lf 1026943867054456843))) (node (node (node (lf 11879587985) (lf 8412679151501408124952) (lf 11879587985) (lf 11879587985)) (node (lf 136351858475160) (lf 1035927976698888244) (lf 136351858475160) (lf 136351858475160)) (node (lf 123710025162911) (lf 8855401035659521736776) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195163) (lf 7674638250666331865110) (lf 3195163) (lf 3195163))) (node (node (lf 1946378253) (lf 1116978477548437532) (lf 1946378253) (lf 1946378253)) (node (lf 1745101) (lf 1117010363385823284) (lf 1745101) (lf 1745101)) (node (lf 9076843046387410583718) (lf 8634112170965712289876) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490133) (lf 936857579513495588) (lf 3490133) (lf 3490133))) (node (node (lf 56628003282983) (lf 136347495432232) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449731147) (lf 9371900852629469298742) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 91262015340552) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 83565568262155) (lf 1044949475108126800) (lf 83565568262155) (lf 83565568262155))) (node (node (lf 12819243183) (lf 8633895976193365557292) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631495) (lf 1035940071326974016) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130791) (lf 104457765552140) (lf 16712130791) (lf 16712130791)) (lf 83566373699608)))) (node (node (node (node (lf 581639) (lf 1008889885857579032) (lf 581639) (lf 581639)) (node (lf 91882494649641645491191824) (lf 8265042159511796252716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8120967253) (lf 1117010363385823296) (lf 8120967253) (lf 8120967253)) (node (lf 17114718431) (lf 114361557975052) (lf 17114718431) (lf 17114718431))) (node (node (lf 84023517546408279781031942) (lf 9371999915328597213208) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 434221) (lf 116553870213172) (lf 434221) (lf 434221)) (node (lf 123709957996704) (lf 9371981927318366765128) (lf 123709957996704) (lf 123709957996704)) (node (lf 3195179) (lf 7453376403172240179226) (lf 3195179) (lf 3195179))) (node (node (lf 10805829783) (lf 1053936877918584872) (lf 10805829783) (lf 10805829783)) (node (lf 1646665) (lf 1080990361923141684) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 8634103164865969160278) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506533) (lf 7305766428382346068006) (lf 3506533) (lf 3506533))) (node (node (lf 57727649128485) (lf 1053958868151468072) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192781) (lf 981886979388473402) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372022478413690945710) (lf 91262015537160) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 131948911951883))) (node (node (node (lf 253969) (lf 981868287690801176) (lf 253969) (lf 253969)) (node (lf 3557187621) (lf 8412679162496524402732) (lf 3557187621) (lf 3557187621)) (node (lf 1558295504352788506) (lf 1053967664244621376) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3482023) (lf 936839987327189012) (lf 3482023) (lf 3482023))) (node (node (lf 1677910025) (lf 819740897712701468) (lf 1677910025) (lf 1677910025)) (node (lf 96114251522628260181950494) (lf 1035937872303685684) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15638241507) (lf 8486529206778466173004) (lf 15638241507) (lf 15638241507)) (node (lf 3244351) (lf 8191210140623480274976) (lf 3244351) (lf 3244351))) (node (node (lf 87045020344130017658339344) (lf 131948911951912) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1663051) (lf 8486340043499488362550) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449416) (lf 8486529217773582450784) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3342703) (lf 909828291610361904) (lf 3342703) (lf 3342703))) (node (node (lf 128655344124075) (lf 1080989262411497512) (lf 128655344124075) (lf 128655344124075)) (node (lf 132506252353737) (lf 8265096210403906191418) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507191877809) (lf 891809487940616200) (lf 132507191877809) (lf 132507191877809)) (lf 126450682822667))) (node (node (node (lf 113261375897744) (lf 9150485864056349065240) (lf 113261375897744) (lf 113261375897744)) (node (lf 105015642742935) (lf 8855473077860397006892) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701855) (lf 7896161336625625464904) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293455) (lf 828750302432985110) (lf 3293455) (lf 3293455))) (node (node (lf 102815008792731) (lf 837755296893321244) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362477601) (lf 1026937269984591924) (lf 4362477601) (lf 4362477601)) (node (lf 131407277777063) (lf 8634058127770183745620) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375437) (lf 1044931877552914468) (lf 3375437) (lf 3375437))) (node (node (lf 2885984291) (lf 1080966172666970152) (lf 2885984291) (lf 2885984291)) (node (lf 182524299550794) (lf 8265042165009354391606) (lf 182524299550794) (lf 182524299550794)) (node (lf 1957999) (lf 9371981942711529554020) (lf 1957999) (lf 1957999)) (node (lf 3473785) (lf 1044939579503476798) (lf 3473785) (lf 3473785))) (node (node (lf 3288719403) (lf 981879282806980652) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 1008916274136809536) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 1044943972181000200) (lf 1728691) (lf 1728691)) (lf 1080989262411497483))) (node (node (node (lf 1543675923) (lf 9371909843336049639448) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 1144014369366392884) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699579599) (lf 8412697192288196706376) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211553) (lf 999900282413105174) (lf 3211553) (lf 3211553))) (node (node (lf 10738704538) (lf 8412724189696705167388) (lf 10738704538) (lf 10738704538)) (node (lf 1630279) (lf 1053962166686400564) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 8855491114249139077204) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440987) (lf 999913472794427428) (lf 3440987) (lf 3440987))) (node (node (lf 88859811084653856798556166) (lf 981894675969933352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448523) (lf 8486511180285328752694) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090855) (lf 91262015406088) (lf 132507192090855) (lf 132507192090855)) (node (lf 1053928081825431563) (lf 1071984267011932264) (lf 1053928081825431563) (lf 1053928081825431563))) (node (node (lf 16040452267) (lf 8486340038001930223660) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553951430) (lf 1144026463994478656) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783959) (lf 122052099080204) (lf 17114783959) (lf 17114783959)) (lf 1080947480969150488)))) (node (node (node (node (lf 9740205143287027277830) (lf 1080947480969248792) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318457409680) (lf 8265060173910305767468) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120868889) (lf 1035947767908483136) (lf 8120868889) (lf 8120868889)) (node (lf 1148553160883421374) (lf 792716001010696212) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 118209782210711) (lf 85765396955164) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356244535) (lf 125351036977204) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778806339) (lf 9150666034429723279432) (lf 6778806339) (lf 6778806339)) (node (lf 3178801) (lf 828753601639006240) (lf 3178801) (lf 3178801))) (node (node (lf 12819095707) (lf 100059182432296) (lf 12819095707) (lf 12819095707)) (node (lf 7047028807) (lf 1117021358502264884) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404901) (lf 9371981935014948159574) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424615) (lf 8781505954281794551846) (lf 3424615) (lf 3424615))) (node (node (lf 10920940888539839889416) (lf 1008923970718318632) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 101553901283135817486237712) (lf 1053944574500143162) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856716849) (lf 114354578292744) (lf 62129856716849) (lf 62129856716849)) (lf 100059853537291))) (node (node (node (lf 385035) (lf 1053925882802470936) (lf 385035) (lf 385035)) (node (lf 34638307581975) (lf 8412697176895033917484) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 1053968763756265536) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 1044931877552914452) (lf 3227913) (lf 3227913))) (node (node (lf 2214797321) (lf 918820090991247388) (lf 2214797321) (lf 2214797321)) (node (lf 140200551866527) (lf 1144024264971190324) (lf 140200551866527) (lf 140200551866527)) (node (lf 61029942616103) (lf 8855473095452583051340) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408193) (lf 8781587015776552484896) (lf 3408193) (lf 3408193))) (node (node (lf 123705863954589) (lf 100059853537320) (lf 123705863954589) (lf 123705863954589)) (node (lf 99740291233317385788735498) (lf 918834384642506806) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098538) (lf 9371972933313251541088) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457393) (lf 1071957878195994672) (lf 3457393) (lf 3457393))) (node (node (lf 26941055131661) (lf 1080990361923141672) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609906966728) (lf 9371909862027747311674) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367650955440) (lf 1071953475719790600) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 139646432968715))) (node (node (node (lf 3288473613) (lf 7896161310237346398232) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 100059853537332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105784551419033653416149022) (lf 8634031099575349706824) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227925) (lf 747680004066017302) (lf 3227925) (lf 3227925))) (node (node (lf 102265185861787) (lf 954848888547180572) (lf 102265185861787) (lf 102265185861787)) (node (lf 6644359235) (lf 1117009263874179124) (lf 6644359235) (lf 6644359235)) (node (lf 131407143526567) (lf 8855446078252865290324) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490125) (lf 111063023042596) (lf 3490125) (lf 3490125))) (node (node (lf 29140078370853) (lf 116553870213160) (lf 29140078370853) (lf 29140078370853)) (node (lf 13960323274) (lf 8855337975369133785142) (lf 13960323274) (lf 13960323274)) (node (lf 69826572574823) (lf 9372026978707803340900) (lf 69826572574823) (lf 69826572574823)) (node (lf 3416479) (lf 999907981276201030) (lf 3416479) (lf 3416479))) (node (node (lf 3154468903) (lf 1053936877918650412) (lf 3154468903) (lf 3154468903)) (node (lf 1745106) (lf 1080973869248479296) (lf 1745106) (lf 1745106)) (node (lf 8121147495) (lf 82464848642060) (lf 8121147495) (lf 8121147495)) (lf 6346382606463792283672))) (node (node (node (lf 46731190542357) (lf 8486511163792654336024) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816351084699) (lf 954865381221548084) (lf 102816351084699) (lf 102816351084699)) (node (lf 9371954918371161129118) (lf 8412724213885960978504) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195173) (lf 7674566195271317061658) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 8855464061865049227292) (lf 1302559) (lf 1302559)) (node (lf 98531217821732469624815622) (lf 1026943867054456884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 9372026969911710318676) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211615) (lf 7453250308979743342630) (lf 3211615) (lf 3211615))) (node (node (lf 12215238823) (lf 1053952271081603112) (lf 12215238823) (lf 12215238823)) (node (lf 13893198023) (lf 8855464076158700388406) (lf 13893198023) (lf 13893198023)) (node (lf 132507192058063) (lf 82465788182536) (lf 132507192058063) (lf 132507192058063)) (node (lf 94561490010119) (lf 7674755366246876266558) (lf 94561490010119) (lf 94561490010119))) (node (node (lf 8781505959783715651750) (lf 963864884029161516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108007568553853078) (lf 1026937269984591936) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 909811792090447884) (lf 16577650871) (lf 16577650871)) (lf 7822194189957278826520))))) (node (node (node (node (node (lf 548875) (lf 837753097467363352) (lf 548875) (lf 548875)) (node (lf 35737416605737) (lf 1053936877918748716) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510272585) (lf 1144030862041055296) (lf 6510272585) (lf 6510272585)) (node (lf 136905708339384) (lf 127550328438796) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1237015) (lf 8486529178191163850776) (lf 1237015) (lf 1237015)) (node (lf 532539) (lf 1035930175722176564) (lf 532539) (lf 532539)) (node (lf 53332689952801) (lf 9371954905720602493000) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 828755800259641370) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 918828887084204072) (lf 2080595991) (lf 2080595991)) (node (lf 127008023060679) (lf 1144037459110920244) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273269289) (lf 8412724221582542372950) (lf 57731273269289) (lf 57731273269289)) (node (lf 3408225) (lf 855785095410728998) (lf 3408225) (lf 3408225))) (node (node (lf 26940786663461) (lf 1008918473160097832) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 9150639002936354357302) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452495) (lf 1044917583901540360) (lf 140203773452495) (lf 140203773452495)) (node (lf 4295393287) (lf 8781695118660283990078) (lf 4295393287) (lf 4295393287)))) (node (node (node (lf 221195) (lf 837753097870065688) (lf 221195) (lf 221195)) (node (lf 131953275011216) (lf 8412670155297269645356) (lf 131953275011216) (lf 131953275011216)) (node (lf 12691900407449786056728) (lf 1026943867054456896) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 2040033) (lf 101165807435796) (lf 2040033) (lf 2040033))) (node (node (lf 117659959279767) (lf 774704901304713244) (lf 117659959279767) (lf 117659959279767)) (node (lf 69823350956063) (lf 139646432968756) (lf 69823350956063) (lf 69823350956063)) (node (lf 128658297356515) (lf 8855392030659290234956) (lf 128658297356515) (lf 128658297356515)) (node (lf 3473717) (lf 8560081971703559094304) (lf 3473717) (lf 3473717))) (node (node (lf 8191210140627843104918) (lf 116553870114856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874249) (lf 7379535399074901999670) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 9372062999808240975958) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457387) (lf 7305703380186586021930) (lf 3457387) (lf 3457387))) (node (node (lf 90068884532267569981440010) (lf 1026940568519524392) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085573325) (lf 7896107285733515526202) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488242360368) (lf 101166210138120) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 109955995140107))) (node (node (node (lf 81605370723245044590002182) (lf 7822320290746845429784) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 8486511174787770613804) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410617757850) (lf 1117021358502264896) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244301) (lf 936853181466918932) (lf 3244301) (lf 3244301))) (node (node (lf 101165808427158) (lf 1026906483658752028) (lf 101165808427158) (lf 101165808427158)) (node (lf 1144019321196298398) (lf 1053954470104891444) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 61029808136231) (lf 8265105231896812109908) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 1044926379994693668) (lf 3211591) (lf 3211591))) (node (node (lf 123705863905425) (lf 102258876825640) (lf 123705863905425) (lf 123705863905425)) (node (lf 119860593524939) (lf 1026920777310011446) (lf 119860593524939) (lf 119860593524939)) (node (lf 131407411962027) (lf 9150639026026098540640) (lf 131407411962027) (lf 131407411962027)) (node (lf 3391859) (lf 8560226095687728234544) (lf 3391859) (lf 3391859))) (node (node (lf 3288702989) (lf 819749693805723692) (lf 3288702989) (lf 3288702989)) (node (lf 8855446076609772716176) (lf 9371972912422530613306) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 679987) (lf 127555697704968) (lf 679987) (lf 679987)) (lf 1026937269984591883))) (node (node (node (lf 3288604689) (lf 9150539907251877609496) (lf 3288604689) (lf 3288604689)) (node (lf 12416630936) (lf 981884780365135924) (lf 12416630936) (lf 12416630936)) (node (lf 123710025195735) (lf 8265105225299742343240) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293463) (lf 7674593214670058078230) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 1035913683047809052) (lf 18143888236557) (lf 18143888236557)) (node (lf 1745097) (lf 1035945568885194804) (lf 1745097) (lf 1745097)) (node (lf 9076870068535266394310) (lf 8855464092651374805076) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293521) (lf 936853181466918948) (lf 3293521) (lf 3293521))) (node (node (lf 10773348923201055662114) (lf 126450682822696) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7449747535) (lf 8265096208204882935862) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324303) (lf 84664140267528) (lf 69826438324303) (lf 69826438324303)) (node (lf 3473791) (lf 1044946176573243466) (lf 3473791) (lf 3473791))) (node (node (lf 7449600047) (lf 7379517379178834346028) (lf 7449600047) (lf 7449600047)) (node (lf 5839052823) (lf 981896874993221696) (lf 5839052823) (lf 5839052823)) (node (lf 8523800631) (lf 93461307097100) (lf 8523800631) (lf 8523800631)) (lf 8855139800492854706200)))) (node (node (node (node (lf 73735) (lf 954846689523826712) (lf 73735) (lf 73735)) (node (lf 62125695639569) (lf 7822320301741961707564) (lf 62125695639569) (lf 62125695639569)) (node (lf 5839069209) (lf 1035945568885194816) (lf 5839069209) (lf 5839069209)) (node (lf 1720444884563640382) (lf 101166881308684) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84023517438318590189256710) (lf 8855473066865280729112) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 532533) (lf 1144016568389681204) (lf 532533) (lf 532533)) (node (lf 123710025113761) (lf 8634112164368642523208) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457321) (lf 936849887898239002) (lf 3457321) (lf 3457321))) (node (node (lf 6375596055) (lf 1008900880973791272) (lf 6375596055) (lf 6375596055)) (node (lf 126458200129735) (lf 1117018059967332404) (lf 126458200129735) (lf 126458200129735)) (node (lf 66527500738633) (lf 9150593984532266614870) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391845) (lf 999900283486847014) (lf 3391845) (lf 3391845))) (node (node (lf 57727649128487) (lf 1008922871206674472) (lf 57727649128487) (lf 57727649128487)) (node (lf 62127843434569) (lf 918836583665762362) (lf 62127843434569) (lf 62127843434569)) (node (lf 8855513644349823500462) (lf 101165807435784) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 125351036878859) (lf 8560289163674697580624) (lf 125351036878859) (lf 125351036878859)))) (node (node (node (lf 9887797112474236461066) (lf 918817891968090136) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3959873587) (lf 9371900847131911159852) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275530) (lf 1117015860944044096) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3318163) (lf 114354578292756) (lf 3318163) (lf 3318163))) (node (node (lf 1677910037) (lf 8264916049926136627228) (lf 1677910037) (lf 1677910037)) (node (lf 69823216672799) (lf 981894675969933364) (lf 69823216672799) (lf 69823216672799)) (node (lf 1603338648727339044) (lf 9150548943038434689100) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424567) (lf 999900283084193824) (lf 3424567) (lf 3424567))) (node (node (lf 53328528777241) (lf 125351036878888) (lf 53328528777241) (lf 53328528777241)) (node (lf 128107132035271) (lf 8043618185729653817398) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117024664621465828) (lf 8855464095949909688410) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260783) (lf 8191291210914331230250) (lf 3260783) (lf 3260783))) (node (node (lf 129205167055019) (lf 1053965465221333032) (lf 129205167055019) (lf 129205167055019)) (node (lf 132506252353741) (lf 7822338323837052616762) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 1071947978161569800) (lf 132507192074417) (lf 132507192074417)) (lf 123151745286155))) (node (node (node (lf 1433759) (lf 8486403077401597247512) (lf 1433759) (lf 1433759)) (node (lf 101717107859607) (lf 8486529189186280128556) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701911) (lf 1144050653250650176) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211535) (lf 1044949469739221012) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 1116978477548339228) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592305) (lf 963886874261880884) (lf 4362592305) (lf 4362592305)) (node (lf 128108608643271) (lf 8855401042256591503444) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342663) (lf 891809487940616228) (lf 3342663) (lf 3342663))) (node (node (lf 1008894837821472912) (lf 981886979388424232) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128657491869899) (lf 1116992771199598646) (lf 128657491869899) (lf 128657491869899)) (node (lf 130857656139946) (lf 8634112179761805312100) (lf 130857656139946) (lf 130857656139946)) (node (lf 3408249) (lf 909831590682116158) (lf 3408249) (lf 3408249))) (node (node (lf 1417386) (lf 918828887084269612) (lf 1417386) (lf 1417386)) (node (lf 6107619411) (lf 954873077803057216) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 1044939574134423560) (lf 2023603) (lf 2023603)) (lf 1053965465221333003))) (node (node (node (lf 14027071633) (lf 8634040080386325397528) (lf 14027071633) (lf 14027071633)) (node (lf 16644513944) (lf 1053942375476805684) (lf 16644513944) (lf 16644513944)) (node (lf 122610245099727) (lf 9150548940839411433544) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244315) (lf 8191147084731138834454) (lf 3244315) (lf 3244315))) (node (node (lf 18143888187405) (lf 1144000075715313692) (lf 18143888187405) (lf 18143888187405)) (node (lf 1876173) (lf 1144031961552699444) (lf 1876173) (lf 1876173)) (node (lf 9076870068535266164902) (lf 8855473099850629562452) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277145) (lf 999907975236206628) (lf 3277145) (lf 3277145))) (node (node (lf 56628540153895) (lf 139646432968744) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989319) (lf 8265105215404137693238) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332567638062) (lf 127550328242184) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 1026904284635267083) (lf 1071971072872398928) (lf 1026904284635267083) (lf 1026904284635267083))) (node (node (lf 16040468655) (lf 837764092986343468) (lf 16040468655) (lf 16040468655)) (node (lf 122609976631447) (lf 1053954470104891456) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130775) (lf 108856348934156) (lf 16712130775) (lf 16712130775)) (lf 83567179005976)))) (node (node (node (node (lf 40134926016521) (lf 1026904284635496472) (lf 40134926016521) (lf 40134926016521)) (node (lf 91882494649641645491159056) (lf 8486403088396713525292) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6510256153) (lf 1144031961552699456) (lf 6510256153) (lf 6510256153)) (node (lf 17114718399) (lf 122058139484172) (lf 17114718399) (lf 17114718399))) (node (node (lf 100615985504407) (lf 9150666008041444212760) (lf 100615985504407) (lf 100615985504407)) (node (lf 434205) (lf 117653516058676) (lf 434205) (lf 434205)) (node (lf 1859683) (lf 8855491107652069310536) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 8191291202118238208026) (lf 3244331) (lf 3244331))) (node (node (lf 12819112095) (lf 1080958476085461032) (lf 12819112095) (lf 12819112095)) (node (lf 5436416071) (lf 1117019159478976564) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642281) (lf 8855464093750886432854) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539301) (lf 7674701309857208188966) (lf 3539301) (lf 3539301))) (node (node (lf 57727112224777) (lf 1117009263874179112) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843418129) (lf 1008908577555349562) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 96760244764680) (lf 1974385) (lf 1974385)) (lf 136347495333895))) (node (node (node (lf 385041) (lf 1008889885857677336) (lf 385041) (lf 385041)) (node (lf 3557072917) (lf 8855401020266358947884) (lf 3557072917) (lf 3557072917)) (node (lf 12765570287405265141786) (lf 1080989262411497536) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3547567) (lf 1044926379994693652) (lf 3547567) (lf 3547567))) (node (node (lf 18143619751945) (lf 837755296490618908) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911309487) (lf 1053952271081603124) (lf 105015911309487) (lf 105015911309487)) (node (lf 15571132642) (lf 8855464088253328293964) (lf 15571132642) (lf 15571132642)) (node (lf 3277119) (lf 8560145022098342395936) (lf 3277119) (lf 3277119))) (node (node (lf 87046200935750735069642768) (lf 136347495333928) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979623499) (lf 8855274924974350483510) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 8634103170363527299168) (lf 1925227) (lf 1925227)) (node (lf 3375473) (lf 936849889374634032) (lf 3375473) (lf 3375473))) (node (node (lf 1417261) (lf 1117018059967332392) (lf 1417261) (lf 1417261)) (node (lf 123709085524113) (lf 8855392020763685584954) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175145137) (lf 936845484885409800) (lf 16175145137) (lf 16175145137)) (lf 128649974513675))) (node (node (node (lf 1187857) (lf 9371846792941266337816) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 8855491092258906521644) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451415) (lf 8265096218100487585864) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326223) (lf 7674566193072293806102) (lf 3326223) (lf 3326223))) (node (node (lf 120407194837147) (lf 8264979100320919928860) (lf 120407194837147) (lf 120407194837147)) (node (lf 1441187619047604256) (lf 1035944469373550644) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805324288199) (lf 8412724220483030745172) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391821) (lf 1071953475719790628) (lf 3391821) (lf 3391821))) (node (node (lf 2886000675) (lf 1144016568389681192) (lf 2886000675) (lf 2886000675)) (node (lf 1495239061920104460) (lf 8412616117599299239990) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856929895) (lf 8855491123045232099428) (lf 62129856929895) (lf 62129856929895)) (node (lf 3539321) (lf 1071961177267748926) (lf 3539321) (lf 3539321))) (node (node (lf 3288719399) (lf 1008900880973856812) (lf 3288719399) (lf 3288719399)) (node (lf 119861130461395) (lf 1026930672914726976) (lf 119861130461395) (lf 119861130461395)) (node (lf 135255098540210) (lf 999913472794427400) (lf 135255098540210) (lf 135255098540210)) (lf 1144039658134208523))) (node (node (node (lf 1812111379) (lf 8412697165899917639704) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276715) (lf 102258876825652) (lf 105015911276715) (lf 105015911276715)) (node (lf 9371954918371161194702) (lf 8634058121173113978952) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3244321) (lf 1071957876451164182) (lf 3244321) (lf 3244321))) (node (node (lf 10738704538) (lf 8486511165991677591580) (lf 10738704538) (lf 10738704538)) (node (lf 56630687899719) (lf 1080983764853276724) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 9150639019429028773972) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473755) (lf 1044957166320730148) (lf 3473755) (lf 3473755))) (node (node (lf 88859811120685952419553286) (lf 1008916274136809512) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027448519) (lf 8855446061760190873654) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090831) (lf 96760244633608) (lf 132507192090831) (lf 132507192090831)) (node (lf 100059182333963) (lf 7674737351848366751806) (lf 100059182333963) (lf 100059182333963))) (node (node (lf 12819226791) (lf 900814488306450476) (lf 12819226791) (lf 12819226791)) (node (lf 999917328870719638) (lf 963886874261880896) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114783927) (lf 127550328307724) (lf 17114783927) (lf 17114783927)) (lf 774702702281457688)))) (node (node (node (node (lf 9740205152083120300038) (lf 1116976278525083672) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 131953275027628) (lf 8855355984270085161004) (lf 131953275027628) (lf 131953275027628)) (node (lf 8120967241) (lf 1053962166686400576) (lf 8120967241) (lf 8120967241)) (node (lf 2089209) (lf 101165136265236) (lf 2089209) (lf 2089209))) (node (node (lf 100066162573463) (lf 85766202261532) (lf 100066162573463) (lf 100066162573463)) (node (lf 35738356244511) (lf 126450682822708) (lf 35738356244511) (lf 35738356244511)) (node (lf 7181492323) (lf 9372026963314640552008) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 7674593220167616217120) (lf 3211569) (lf 3211569))) (node (node (lf 14966579355) (lf 102258474123304) (lf 14966579355) (lf 14966579355)) (node (lf 4899528713) (lf 1144042956669141044) (lf 4899528713) (lf 4899528713)) (node (lf 136904835916005) (lf 8855491115348650704982) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457383) (lf 8191291208715307974694) (lf 3457383) (lf 3457383))) (node (node (lf 10920940892388331929608) (lf 1026938369496236072) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 101553901350691461298487312) (lf 1080966172667019322) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129454063665) (lf 122052099211272) (lf 62129454063665) (lf 62129454063665)) (lf 102258876825611))) (node (node (node (lf 647179) (lf 1080947480969347096) (lf 647179) (lf 647179)) (node (lf 11437512784544503578662) (lf 8634058105779951190060) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 1080990361923141696) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 104465953177620) (lf 3260681) (lf 3260681))) (node (node (lf 101715631349911) (lf 954848888547082268) (lf 101715631349911) (lf 101715631349911)) (node (lf 140200551833775) (lf 954875276826345524) (lf 140200551833775) (lf 140200551833775)) (node (lf 57731273252903) (lf 9150621000632472748108) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473729) (lf 8560289137286418513952) (lf 3473729) (lf 3473729))) (node (node (lf 123705863954585) (lf 963870381587218472) (lf 123705863954585) (lf 123705863954585)) (node (lf 120410416455883) (lf 954863182198341686) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545428901930) (lf 8634112177562782056544) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3482023) (lf 7305766433879904206896) (lf 3482023) (lf 3482023))) (node (node (lf 24741897609229) (lf 1117019159478976552) (lf 24741897609229) (lf 24741897609229)) (node (lf 8265082710607389065360) (lf 8486484160886587736122) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974947) (lf 104465953177608) (lf 974947) (lf 974947)) (lf 1008916274136809483))) (node (node (node (lf 5435957261) (lf 8265096191712208519192) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 900819985864507444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105785658228184424664186910) (lf 8855392028460266979400) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3162391) (lf 792716001010810902) (lf 3162391) (lf 3162391))) (node (node (lf 119857371906203) (lf 963856087936139292) (lf 119857371906203) (lf 119857371906203)) (node (lf 14295867593) (lf 1144030862041055284) (lf 14295867593) (lf 14295867593)) (node (lf 127008828350631) (lf 9150593983432754987092) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178833) (lf 114361557975076) (lf 3178833) (lf 3178833))) (node (node (lf 55528357437477) (lf 117653516058664) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695823) (lf 9150485880549023481910) (lf 1695823) (lf 1695823)) (node (lf 62129856897103) (lf 9150666050922397696102) (lf 62129856897103) (lf 62129856897103)) (node (lf 3359103) (lf 1044943977549987910) (lf 3359103) (lf 3359103))) (node (node (lf 4228243499) (lf 1080958476085526572) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 1117002666804314176) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 84664140333068) (lf 8121147479) (lf 8121147479)) (lf 702645108243398680))) (node (node (node (lf 46732801155093) (lf 8634085116382599184408) (lf 46732801155093) (lf 46732801155093)) (node (lf 104466155454634) (lf 963872580610506804) (lf 104466155454634) (lf 104466155454634)) (node (lf 9371954918370892693662) (lf 8486511190180933402696) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3309861) (lf 909811792090529818) (lf 3309861) (lf 3309861))) (node (node (lf 2214846491) (lf 94561490010152) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768226848774) (lf 1035951066443415604) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243913) (lf 9372062998708729348180) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244383) (lf 828759099599880230) (lf 3244383) (lf 3244383))) (node (node (lf 15436464295) (lf 1080973869248479272) (lf 15436464295) (lf 15436464295)) (node (lf 14966972619) (lf 9150611981338590085174) (lf 14966972619) (lf 14966972619)) (node (lf 132507192058031) (lf 747680004065902600) (lf 132507192058031) (lf 132507192058031)) (node (lf 94561490010123) (lf 8191291221909447508030) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 1450033) (lf 981879282807078956) (lf 1450033) (lf 1450033)) (node (lf 6510272597) (lf 1035944469373550656) (lf 6510272597) (lf 6510272597)) (node (lf 2039929) (lf 936833390257324044) (lf 2039929) (lf 2039929)) (lf 7895981166252251250712))))) (node (node (node (node (node (lf 286739) (lf 83567179104280) (lf 286739) (lf 286739)) (node (lf 62125695672361) (lf 1080958476085624876) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120967255) (lf 981902372551442496) (lf 8120967255) (lf 8120967255)) (node (lf 2089087) (lf 101166210138124) (lf 2089087) (lf 2089087))) (node (node (lf 30238650343447) (lf 8855464059666025971736) (lf 30238650343447) (lf 30238650343447)) (node (lf 483381) (lf 1053944574500094004) (lf 483381) (lf 483381)) (node (lf 6510223393) (lf 8855464086054305038408) (lf 6510223393) (lf 6510223393)) (node (lf 3309863) (lf 7305676349792728727578) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 954857684640038952) (lf 4228112411) (lf 4228112411)) (node (lf 127008023109831) (lf 1035953265466703924) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 8486511197877514797142) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490145) (lf 891813892429758502) (lf 3490145) (lf 3490145))) (node (node (lf 22542605918217) (lf 1026932871938015272) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297862) (lf 9372026953419035902006) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452463) (lf 720660604922314760) (lf 140203773452463) (lf 140203773452463)) (node (lf 4295393291) (lf 8191291226307494019142) (lf 4295393291) (lf 4295393291)))) (node (node (node (lf 352267) (lf 7896044216647034552344) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 8486457131592242069548) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1035951066443415616) (lf 1794139) (lf 1794139)) (node (lf 1974497) (lf 936836688792256532) (lf 1974497) (lf 1974497))) (node (node (lf 1253401) (lf 774704902110019612) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 918844280247222324) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 9371900864724097204300) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 855785095008075808) (lf 3506485) (lf 3506485))) (node (node (lf 1318945) (lf 117653515960360) (lf 1318945) (lf 1318945)) (node (lf 7047028745) (lf 7527109351664846848054) (lf 7047028745) (lf 7047028745)) (node (lf 136905372803301) (lf 8412724223781565628506) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506539) (lf 891813892698193962) (lf 3506539) (lf 3506539))) (node (node (lf 102816082665643) (lf 1080983764853276712) (lf 102816082665643) (lf 102816082665643)) (node (lf 132505178595533) (lf 8265042167208377647162) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792259289136) (lf 855775192826560520) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 116553870213131))) (node (node (node (lf 1302673) (lf 7896107267041817853976) (lf 1302673) (lf 1302673)) (node (lf 101717107957911) (lf 8855446056262632734764) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 1144042956669141056) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 1044939574134423572) (lf 3260685) (lf 3260685))) (node (node (lf 12349341849) (lf 1035913683047710748) (lf 12349341849) (lf 12349341849)) (node (lf 1144019321196232862) (lf 1080976068271767604) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 108203214782563847118798918) (lf 8412679184486756958292) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227975) (lf 1071947978161569828) (lf 3227975) (lf 3227975))) (node (node (lf 725166411895472272) (lf 918836583665713192) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 128656686547147) (lf 1035927976698970166) (lf 128656686547147) (lf 128656686547147)) (node (lf 131407411765419) (lf 9150666047623862812768) (lf 131407411765419) (lf 131407411765419)) (node (lf 3424627) (lf 8560289146082511536176) (lf 3424627) (lf 3424627))) (node (node (lf 11812577450) (lf 837764092583641132) (lf 11812577450) (lf 11812577450)) (node (lf 1728595) (lf 9371981919621785370682) (lf 1728595) (lf 1728595)) (node (lf 1666396739890462770) (lf 130854232637448) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1144030862041055243))) (node (node (node (lf 5436088337) (lf 9371900836136794882072) (lf 5436088337) (lf 5436088337)) (node (lf 16644513974) (lf 1008906378532012084) (lf 16644513974) (lf 16644513974)) (node (lf 123710025162959) (lf 8412679177889687191624) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326231) (lf 7453250300183650320406) (lf 3326231) (lf 3326231))) (node (node (lf 2214830107) (lf 1053928081825726492) (lf 2214830107) (lf 2214830107)) (node (lf 1876169) (lf 1053959967663112244) (lf 1876169) (lf 1876169)) (node (lf 9076870068535266394278) (lf 9150611997831264501844) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342673) (lf 999903577189629988) (lf 3342673) (lf 3342673))) (node (node (lf 1368103) (lf 128649974513704) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 8486457137089800208438) (lf 5302214727) (lf 5302214727)) (node (lf 69826438291503) (lf 87963077804040) (lf 69826438291503) (lf 69826438291503)) (node (lf 3506559) (lf 1071967774337515594) (lf 3506559) (lf 3506559))) (node (node (lf 11879702699) (lf 8264961094718503436332) (lf 11879702699) (lf 11879702699)) (node (lf 47834326425623) (lf 1008918473160097856) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 96760244633612) (lf 7986798647) (lf 7986798647)) (lf 9371648634557661675544)))) (node (node (node (node (lf 188423) (lf 963853888912785432) (lf 188423) (lf 188423)) (node (lf 91880723694654925561987088) (lf 7896107278036934131756) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8120885273) (lf 1053959967663112256) (lf 8120885273) (lf 8120885273)) (node (lf 1720444884563509310) (lf 999895880608120844) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84023517546404981246148614) (lf 8855491081263790243864) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 532525) (lf 109955995140148) (lf 532525) (lf 532525)) (node (lf 15101321377) (lf 8855473093253559795784) (lf 15101321377) (lf 15101321377)) (node (lf 3522857) (lf 999900282681540634) (lf 3522857) (lf 3522857))) (node (node (lf 6375858207) (lf 1026915279751708712) (lf 6375858207) (lf 6375858207)) (node (lf 1035945575865450695) (lf 1144039658134208564) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 66527500738601) (lf 9371954913417183887446) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424613) (lf 1044936279760633894) (lf 3424613) (lf 3424613))) (node (node (lf 57727112241161) (lf 1026937269984591912) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750395977) (lf 954865381221597242) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762365821102) (lf 936836688792256520) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 126450682724363) (lf 8781650092559614853200) (lf 126450682724363) (lf 126450682724363)))) (node (node (node (lf 9887797121270329483274) (lf 954846689523925016) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12550856883) (lf 8043744281021662281772) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224275482) (lf 1144037459110920256) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 792724797103849492) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768329) (lf 8412490002516081475612) (lf 18143619768329) (lf 18143619768329)) (node (lf 96111964126363120197550110) (lf 1008916274136809524) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195719848542244) (lf 8412724216084984234060) (lf 195719848542244) (lf 195719848542244)) (node (lf 3522871) (lf 1071957877122252832) (lf 3522871) (lf 3522871))) (node (node (lf 53330676293661) (lf 126450682724392) (lf 53330676293661) (lf 53330676293661)) (node (lf 15638077641) (lf 8264979114614571089974) (lf 15638077641) (lf 15638077641)) (node (lf 1080992019110461640) (lf 9371972930014716657754) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3285391) (lf 855785096081817648) (lf 3285391) (lf 3285391))) (node (node (lf 102266259734699) (lf 1035953265466703912) (lf 102266259734699) (lf 102266259734699)) (node (lf 123709085556881) (lf 7896161328929044070458) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194321) (lf 101166881308680) (lf 16175194321) (lf 16175194321)) (lf 125351036977159))) (node (node (node (lf 1695903) (lf 8633977029991542095896) (lf 1695903) (lf 1695903)) (node (lf 105015642841239) (lf 8855464070661142249516) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690001951) (lf 7896125307828606435400) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244303) (lf 6272586621870053474326) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 1144000075715215388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592289) (lf 981901273039798324) (lf 4362592289) (lf 4362592289)) (node (lf 128108608643239) (lf 9150548947436481200212) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162443) (lf 936845484885409828) (lf 3162443) (lf 3162443))) (node (node (lf 1008894837687255184) (lf 1008908577555300392) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1679437) (lf 1144014369366474806) (lf 1679437) (lf 1679437)) (node (lf 130857655943338) (lf 8855473108646722584676) (lf 130857655943338) (lf 130857655943338)) (node (lf 3424633) (lf 936853188446388286) (lf 3424633) (lf 3424633))) (node (node (lf 1441965) (lf 954857684640104492) (lf 1441965) (lf 1441965)) (node (lf 14430150867) (lf 963880277192015936) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 936857579513495560) (lf 1859795) (lf 1859795)) (lf 1144037459110920203))) (node (node (node (lf 14027202705) (lf 8855401009271242670104) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 1080963973643681844) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 9371909869724328706120) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277083) (lf 855785094336987158) (lf 3277083) (lf 3277083))) (node (node (lf 2214830093) (lf 8855392004271011168284) (lf 2214830093) (lf 2214830093)) (node (lf 1876181) (lf 1008926169741606964) (lf 1876181) (lf 1876181)) (node (lf 9076870067985174806694) (lf 9150621005030519259220) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359067) (lf 1044943972181000228) (lf 3359067) (lf 3359067))) (node (node (lf 56628540203047) (lf 918844280247222312) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731143) (lf 9150548930943806783542) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332299202606) (lf 84664140333064) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 85765396856843) (lf 1044957171689521246) (lf 85765396856843) (lf 85765396856843))) (node (node (lf 11745452199) (lf 7379535393577343860780) (lf 11745452199) (lf 11745452199)) (node (lf 118211661586583) (lf 1080976068271767616) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 111055640625164) (lf 16712130743) (lf 16712130743)) (lf 963853888912687128)))) (node (node (node (node (lf 40134926082057) (lf 1035911484024455192) (lf 40134926082057) (lf 40134926082057)) (node (lf 132503030849709) (lf 9150485875051465343020) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120868937) (lf 1008926169741606976) (lf 8120868937) (lf 8120868937)) (node (lf 17114587327) (lf 127555697704972) (lf 17114587327) (lf 17114587327))) (node (node (lf 118208171548823) (lf 9372026936926361485336) (lf 118208171548823) (lf 118208171548823)) (node (lf 368669) (lf 119852807749684) (lf 368669) (lf 368669)) (node (lf 6913040483) (lf 9150639012831959007304) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 747685501624156192) (lf 3260715) (lf 3260715))) (node (node (lf 14966595743) (lf 1116987273641295912) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874311) (lf 1144040757645852724) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 9150611998930776129622) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359079) (lf 8191210143922015158310) (lf 3359079) (lf 3359079))) (node (node (lf 57727649128457) (lf 1144030862041055272) (lf 57727649128457) (lf 57727649128457)) (node (lf 62128917192777) (lf 1026922976333267002) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 12348325896) (lf 62129856913489) (lf 62129856913489)) (lf 136347495333899))) (node (node (node (lf 647185) (lf 1026904284635594776) (lf 647185) (lf 647185)) (node (lf 1387137825643986964) (lf 9371909854331165917228) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066955) (lf 1117018059967332416) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 936845484885409812) (lf 3178761) (lf 3178761))) (node (node (lf 2214797333) (lf 85766202359836) (lf 2214797333) (lf 2214797333)) (node (lf 105015911309471) (lf 1080973869248479284) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892455) (lf 9150611993433217990732) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 8191291205416773091360) (lf 3309887) (lf 3309887))) (node (node (lf 87046201075363972919787536) (lf 139646432870440) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99740291179273090748661770) (lf 9150422830154240180278) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 8855464099248444571744) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408241) (lf 999900284157935664) (lf 3408241) (lf 3408241))) (node (node (lf 26941055131685) (lf 1144039658134208552) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178546321) (lf 9371900854828492554298) (lf 132505178546321) (lf 132505178546321)) (node (lf 132506789224625) (lf 999895880608120840) (lf 132506789224625) (lf 132506789224625)) (lf 131948912050187))) (node (node (node (lf 1140957193) (lf 7896125281440327368728) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 9372026947921477763116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451359) (lf 8412670170690432434248) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178773) (lf 8191075027137100775446) (lf 3178773) (lf 3178773))) (node (node (lf 120409073885339) (lf 900805692213428252) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033746499) (lf 1053958868151468084) (lf 5033746499) (lf 5033746499)) (node (lf 128108608413863) (lf 8486511196778003169364) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440973) (lf 104465953177636) (lf 3440973) (lf 3440973))) (node (node (lf 6644097059) (lf 109955995140136) (lf 6644097059) (lf 6644097059)) (node (lf 182524098199564) (lf 8486403093894271664182) (lf 182524098199564) (lf 182524098199564)) (node (lf 69826572574827) (lf 9371999957110039068772) (lf 69826572574827) (lf 69826572574827)) (node (lf 3187075) (lf 909835988728627270) (lf 3187075) (lf 3187075))) (node (node (lf 4228259887) (lf 1026915279751774252) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 1035937872303685696) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1044949469739221000) (lf 2023543) (lf 2023543)) (lf 1080992560946429963))) (node (node (node (lf 1812127763) (lf 9371927857734559154200) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276699) (lf 900822184887795764) (lf 105015911276699) (lf 105015911276699)) (node (lf 8265145767599913156766) (lf 8855419050058031251528) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277089) (lf 8191291199919214952470) (lf 3277089) (lf 3277089))) (node (node (lf 1286298) (lf 8855446047466539712540) (lf 1286298) (lf 1286298)) (node (lf 98530627489893313900199942) (lf 1117012562409111604) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 9371999948313946046548) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490139) (lf 1071984262045827108) (lf 3490139) (lf 3490139))) (node (node (lf 88859811120685952352403462) (lf 1026930672914726952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 9150593966940080570422) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090799) (lf 114354578161672) (lf 132507192090799) (lf 132507192090799)) (node (lf 4295294983) (lf 8560181067388035842110) (lf 4295294983) (lf 4295294983))) (node (node (lf 16040452263) (lf 918828887084367916) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 981901273039798336) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781975) (lf 130849265844236) (lf 16577781975) (lf 16577781975)) (lf 774702703086764056)))) (node (node (node (node (lf 9740205152083657170950) (lf 1143997876691959832) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1080961229026328720) (lf 7896161321232462676012) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6510157849) (lf 1080983764853276736) (lf 6510157849) (lf 6510157849)) (node (lf 2089201) (lf 936831191234035732) (lf 2089201) (lf 2089201))) (node (node (lf 117658348617879) (lf 954848888546983964) (lf 117658348617879) (lf 117658348617879)) (node (lf 69823350956091) (lf 128649974513716) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504023779) (lf 9372062992111659581512) (lf 15504023779) (lf 15504023779)) (node (lf 3244337) (lf 8560036935707285307424) (lf 3244337) (lf 3244337))) (node (node (lf 12819095703) (lf 4295393320) (lf 12819095703) (lf 12819095703)) (node (lf 57729259986953) (lf 1117024657037197364) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608659657) (lf 9150639020528540401750) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359083) (lf 8560226090190170095654) (lf 3359083) (lf 3359083))) (node (node (lf 1400875) (lf 1053959967663112232) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298454544) (lf 1116994970222854202) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1657386792662138960) (lf 127550328438792) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 954865381221548043))) (node (node (node (lf 385055) (lf 1116976278525181976) (lf 385055) (lf 385055)) (node (lf 11437512784544503578646) (lf 8855419034664868462636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489244874) (lf 1117019159478976576) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293449) (lf 114361557975060) (lf 3293449) (lf 3293449))) (node (node (lf 10738671766) (lf 963856087936040988) (lf 10738671766) (lf 10738671766)) (node (lf 140200551833759) (lf 963882476215304244) (lf 140200551833759) (lf 140200551833759)) (node (lf 61029808365639) (lf 9150666036628746534988) (lf 61029808365639) (lf 61029808365639)) (node (lf 3522881) (lf 792724797103849508) (lf 3522881) (lf 3522881))) (node (node (lf 88521223381137) (lf 1008906378532012072) (lf 88521223381137) (lf 88521223381137)) (node (lf 129206509478091) (lf 963870381587300406) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630361895557480490) (lf 8855473106447699329120) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506545) (lf 7674701315354766327856) (lf 3506545) (lf 3506545))) (node (node (lf 3020251149) (lf 1080992560946429992) (lf 3020251149) (lf 3020251149)) (node (lf 8855378520966094717072) (lf 9371954898024021098554) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974931) (lf 108863999754248) (lf 974931) (lf 974931)) (lf 1144024264971190283))) (node (node (node (lf 2214731785) (lf 8486457120597125791768) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651826838) (lf 918834384642424884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105785658228184424664121374) (lf 9150539933640156676168) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211543) (lf 101165136379926) (lf 3211543) (lf 3211543))) (node (node (lf 119859250970779) (lf 981870486714056732) (lf 119859250970779) (lf 119859250970779)) (node (lf 15369609417) (lf 981902372551442484) (lf 15369609417) (lf 15369609417)) (node (lf 135805726941383) (lf 9371954912317672259668) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211601) (lf 122058139484196) (lf 3211601) (lf 3211601))) (node (node (lf 55528894308389) (lf 119852807749672) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436465227) (lf 9371846809433940754486) (lf 5436465227) (lf 5436465227)) (node (lf 62129856897071) (lf 9372026979807314968678) (lf 62129856897071) (lf 62129856897071)) (node (lf 3383707) (lf 1071965575314260038) (lf 3383707) (lf 3383707))) (node (node (lf 7449468971) (lf 1116987273641361452) (lf 7449468971) (lf 7449468971)) (node (lf 5839151175) (lf 1144024264971190336) (lf 5839151175) (lf 5839151175)) (node (lf 8121147447) (lf 87963077869580) (lf 8121147447) (lf 8121147447)) (lf 702645109048705048))) (node (node (node (lf 46732801187861) (lf 8855446045267516456984) (lf 46732801187861) (lf 46732801187861)) (node (lf 104466155454618) (lf 981886979388424244) (lf 104466155454618) (lf 104466155454618)) (node (lf 1843297) (lf 8634085142770878251080) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 828753601236353050) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 819749693805658152) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768159698950) (lf 1053965465221333044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243881) (lf 8412697199984778100822) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277151) (lf 7010555472807673069606) (lf 3277151) (lf 3277151))) (node (node (lf 15436529831) (lf 1117002666804314152) (lf 15436529831) (lf 15436529831)) (node (lf 16040714443) (lf 9371972910223507357750) (lf 16040714443) (lf 16040714443)) (node (lf 140203773485287) (lf 792716001010696200) (lf 140203773485287) (lf 140203773485287)) (node (lf 94562295316491) (lf 8560226103384309628990) (lf 94562295316491) (lf 94562295316491))) (node (node (lf 26941189365801) (lf 1008900880973955116) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167561) (lf 1053958868151468096) (lf 5839167561) (lf 5839167561)) (node (lf 206716307161192) (lf 936836688792256524) (lf 206716307161192) (lf 206716307161192)) (lf 8412490000317058220056))))))
set_option maxRecDepth 524288 in
private def p33600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c048408b801e022a19cc029067100b6011802c8e630e4c1a941a5804e0692397c0bd213d1ca63a887468e371d4438d46ad8ea21ab2387c7510e1d1b563ad86d48cb71d2432d47098eae41a2367c7570e511b063ab86ce8d7f1b0435f46a98d821aa2347c6c10d1d1c1e38487068def1c2437b46eb8e121baa36dc7090db51c9639e87248e3b1cf438e46d98e7a1b62388c73d0e21171e3af85c68e3f1d7c38f47178ebe1c5a35cc6b90e651c0e35c87028dcf1ae437347018e021cc233ec7010cf91bfe39786fe8ddb1cbc37646778e5e19da33dc7590cf5171e3a185c6a0a7017c0069052a16709cc08381dd055d422600890889fff01dc0078ffea15703f48554fbb80da3eea858c1f9205d42be08980bd0139414e8298018a15b02ec09a50ab804a01d407180cca153120c09b50a783ae0194168820ea097041c008823b209542960538264a0b711ec23e869787a61112337c6970cdd3f9e82d86b78e021ada341c1e1020e09cc7f382b30d061d243594a2f889a28ba334c7570cd1428e011805b038600aa850c15f1f4d427e089824d013942760898052a137025c1fc4693860a0fe2328c693034901163288044a13301bc84bc37500a54256037866186ee014a327c00d008a003432787490cc241c404550938b360e6a848c2d10265423e3618636a11b40f409b508b85ae0cea803d007008942260ed8fe68da31d64368508783ce014a842c21900a5118e3048462a0130114804808c8c97011432587570c6e006a4dfc9bb137e158c4e1508383d2014a812d025026d41fe083802520fd420611d8686a0ff01dc11d9020a0fb012c111506d80c20d9c836507986be003416b9078a0f7003483cc31905f141de36e839a8cab195402250758c120aca839c00d015e023219dc537067541c611c817a9f6312147d8506f8c761b82836c197063e41ae0069014a0d3192c0224fe99fd205ca3a2c75b0e8a171a49cc29f1271419e2db8222a0cb00340c38018a0c718ec34f5061815e017c0c581d50d0d417e1688214a0bb12141cf4ff7808e0134304856f0b2a088a343c00d20b61c043438171000e3fda82dc00d0c7e0062803d00702e91ad639786b4a0b3402c33646998e021a6282bc051078541562d68fb28d9b1ae4366464d8c9a01127d8c045073e3ec43255053a04a04ca827c00d00ae413a828c2cf0265413e015801b209b18ec322504b80ee022a0d0c273034141261e68449085d411e2248d3aa08b07ac1635043804e0682820d037207f0664346875297370a1c1468b9aa07b402c33a46978e5e1a5a81dc6e70d721922317c62f0dcd40e60f4817a8d1b1cf434650378bb217fa81ac7610de31d6c378474f8ea21d3a329c65300891ba63ad86e8a067178c226860ea06313d47d3475d8ebe1d747f046598cb21d6431c502f86f2014a816c38508f540ae08f824b01393fee0d18693808a3fec34946918eae1a42814c155098a05da813c7490d05409633a863b8e9218ea811c0af0265408600780452012024a34ec6930d3a0842321c7590c85407e7f18210a03b3e7c385501b89563fbe2e38fef0e1540663ac8692a00f401c34150138022404a33fc05b03860842317c0450c5e1952315c62b0cfd405e3278044a02b0114325862b8c5618dc00e46c78e921b1a809c15502e5404616b83e905fd084e10980448d3b1d6434e500f86e6014a806d00900891a863508044a0171d2433050098cc2401e3a4864e8d4319447e3808a8427194c109862d8c5a1a8232ec7570cb94016007805f015e400e00c8fa1808a3e8431b50018e5e19ba7f9cff30cfd3ffe082808a9ffb1d5c33f466b8eb219aa361c7570d853fee3ac864c9ff319c409a46638cc61cbc3424ff7811600647fac65d1fe71d5c31b4ff18eb219627f7c75f0e853fb631686869fd71d84390c75b0e413fa634380450c5a194a7f3c15502e13f961078fe3808a1a6c7d0c7570c951cee3b285a10c6718cc39d42c58bb23e82161c2c5009a0b0a357c04f058d18d631a86ae84bb026412e4fe18bb2183a7efc05108f93f761058a4e9fb7179430746ab8ebe1aaa7ecc3cd085d3f5e1e783da9fab28047e9c28d13ad1d1e3a385c68ddf1d7c37746318dde1d7c3a5423f8c621ab411f4fd183620a027e7c1f1035d3f360f781b0997b182c2cf83c58eba1d7c39a43bb8776012c1e24cb783e206c265ac37b069932ce6598cb509e6141c65e4cb5997e13d465d4cb3996e32d427d8cb29b9f374c6eb831b1b9d3f2e108867f0eae1a6a23bc38102420fc423b46b18eae1ac26e9c321062a374a7e4c30b0bee0c227e3c72f0cc5135618584cd09aa17527e2c37b06153f0e1bd83089f830df41a64fbf870a014a7dec11708ed1be62f586048913112c244414f8eae1be20a4c14f008e05227ddc48d1f730ddc1e14fb784463ed6026814a9f6701ac1114fb18eae1b727d7c1ed0b210fee1bd834487eb0fec2e583f49f5b045c0a3447986ea0ca4185447588f2013c23a4fab86b20dcc1a24fa9866a14f27d3c5ff09563e963a6870d8eb61c327d1c33508650ed6271818287530ea41da80529f4317fc306874b1f3f1d7c3ae4f9d8b9e172c27584e51f3707dc0bd4f999f32336c2008d0a9f33101c2098ccc830707bc0c14f9788920f342164f959f2a101c2058bd29f2b2f3c20e8c089f27304c616840517b9) (ReplayFast.packedGroup 6 0x43c0f29074a43f041403b8092a43b003c0868652a437076c0bb52198216024a85dc10500ee038c05490baa3c347842b55217851a2a2290ac28d14dd150e1bf8543068d484e39286f4a4231d34907c70d095148361e7920b8bf61752904c4990951481e2fd83f6a40b14342545203822a46428ffc44b23fe17042df92018a723fac30551ff889608948fa51fd8b8212ba8fdc4a1035215328fcc5fb07e547de2ab915b8932456c29c51f5889610b28f9c555093a14e28f8c1fd0b4147be77c8f090a6e3c428f6c70f0e7143f687e801ca3d7070c70551e98722167a118c2310ba9479e7cf860c9f2f0cd47cb51e58aa61832349c5f70d25478e1b5856f23c31c0432951df893212aa8eec5150bfd476e19a8538a3b3142c25551d7866a10b28eac3350a7d44761e884448eab0d9c88e423f847e1d8a31ac6350ea9474e225842ea3a3006c826802e9bfb03b40718dfca39f1ca43b151cd83de05f28e5cff50115472601381d30ca5471e23e80470781471603783c0a387131417e51c180ee40228dfd163069946f601483690e1146ee0f0810f202d46e60598090a36f120423051b5823609e406d51b38bc21832872c06b21c946c603591af822e014a3aec75d0e9546b628384b11f4b3e942ff51ab87a644fa8cdc499095d09ae8cd826aa35344b429d51a78b4246963198752a33704548cd51a385ae0d9c18e91a1a21a0bda8cfc0b31bb5467681a842ea33718940a6519980da37c288cc3610632446417e519786a200b2066c10500ee03328cac4b708f1464e826802aa32307c4029518f8a9a32d28c6c27701be11bc161518b80e601dc6ee5009801e40228c4c105019a416404651878376055482151858bf217528c1c04b009218642c7518183a6054c0db81a2a2ff0dbc25c82f8a2fb166c10a517b82320292806c0ff201a02428bcc11b04f207c4160517784f23f3a8bac53b22e70a640cf827c844b1bdc3b386f50e4a155c29c85bd0c1508761128049043945c6117827ca2df45bc8b889350a162c328b8c5150a0e24b28b7cb1f1266143c585516d8ab613fc2d0516b892e12aa8b4c4c922cf1c5c385501b892e406a8b2c28d1731458e1e98440a2c3155c306515f83e20b228aec3850b21456e25491598e1e1c8a8abc6330b4d45561e883daa2a70d04880515181ae03da8a7c5530c1545362fd825aa2971c9429f5149888e3f828a3c1ab050514f62ab853ca28b12842a55143868210fa8a0c5fb01320fda89fc0d7088144f62258430a27707c4163513987a210fa842c029004e14f20a1c217210904ee0a1813b00a51ece0d5854c8f1f1ecc146878ea26f128425a5135835609f2899c6d90de944c6014802306a944be0148027225544b63a7872286ab0e4c1aa43b986ee0ee4029512b893214fa894c3cb0865449e2f9861aa24b004436586c71fda405c0018172a24700a41b58708a1a704cc869802aa2430c8c00d50dd80da437288fc197223b0b5c18f911b85f24466847801ca22f045c0368660a22b03b4015511383ae0b4415751118946152a887c1d705a2194c35b82aea21b423c00d510b88da44261e9843ea20f046406d51058b2e12e42b55103821608ec045510187a6119421f50ff818e0272864c3f121911a760db81530d39137e089814c89b3136426f85d48ca3009c0ee82730ca143f67f98172a1f70dd418550f98e521bcc21650f7879610b287ac15120ca3fcc0b8506780de419a879c5b5044543c6195830aa1df0d8c38450ed823e014a875c48d029943a6826802ca1cf048404e50e5822a014a834c1db02aa009c0089068a1c707b42d6821ea1c3189c11150df884e034286ec48d0295436e16390d9859208bc14150d783d6048c84a4fbf82463efa2bac57500a5435635c8688a163047c85850d38c8619ca863c385218d434611c8174a19f075425d85990ad53efe0fc8fbea19b00ac040865b0c89432e25184eaa1930e0418450c78c3242f282fc63b0cb6402c82f801aa18b0dd418450c3890e04d2860c375077942fe1918020a07b120c1f18135207a02327e5c1d5097616647e581729ff31c247fc50778e1241da85ec1f90b2141a63298fed0d3241a285dc08d20b2033a85cc239058142de0aa8ffd0d2241a60b89069034919be066866f034942d613780cca13f18ec00e508b87060c2a83fc1f920f70e0c029469d83a61a740d1461583f2185416350738c3207e4164506d8cba3ffa834c23920c309bc160505f81060ffc046505d82121c22827c0191fea3ffa814c1f90c2a0b22248c0af1ffd097e24883c284af095c2e6825e9fef0dc47fb4fe980223fa2803c011200d4046014906c8c57004c315500581fe4012341c0110d05068601381a09f6f0d8c82e4f9383ae417a19dc0290675374e014908a88c70dc42314dcf83c241fa3afc01320511d6e1b490108eb3008c827475789e2373a3a8c06b1f6d1d267ca8f928e8f03fc839474381fe418239ec36120f51cce1918dd2803b003400e4019801a006200fc00d003d006e006801a8043003401040cd804a03320b8c01102e100be011802e8347009c0d140cf804a033a068c02501a10bee00982fa85f3004c17c402b804600aa19bc029066d0bde00982f685ff004c17f42fd80260bf20bbc01102ed05ce008817282eb00440ba4093801e024a046c00f0119023e007808e8123)) (q (ReplayFast.packedGroup 6 0x155467848d39c82234a2a0c49d0ac61502469c8e711a6239c96b531789de139c2928308991b323464a4e439f3e4c4a473c4410ba6458c13f8e4311ce189497d8295051a23ac20088dc91cf067c98b9319051a0a54473833311c20a6447688e911ba40cc7f5853ca63710441fe8c68a633187497353178c464b9e97d92dd852a0a34475841311c1390e22085d304fe0a648b1819f06664b9c96e8e430c4a4bcc46792df0a7a155c39287650c1a17642f18aeaa5bf232c1488aa09c874b7414c92fb06664bcc4678e4305224c3496f88bf0e4a1d9481952f58eca183296ec6210c3a4b72973d1630c4e188c96ed2fb1c860a4496e88c29c872a641fe8a94919f233c1488aa49c834bd497392fe9c7b38f472186091c814c563a79036a5cf0cf49739299039d4c4e2ad91b2a623044402952f5a5ea4c34987c295051a2382986c8c305222a62806c00f20194c2e8ac84aa991310442098c88a61317648d653078822104c1468bdca60b17647d3530391720a4454752f5a5ea4bfa980c1e704454bfe46992d6a5ef04b441b52f5a5f60bb497a512da25a14f297ac33d06660b8497381cf03fa086497b819f25ea4bcc24c92fd95360a4446252fba5f20a5414688daa5f322f41488a92a5ef0a54146841111ad4bd6979853f0e461c84387873725ea0a4446288b91196142490452f5951e2a8454d8509072e169a979c8c905222a7a978c40519954bbe09887dca5db07bc0d952eb8822104c1fe8c6ca5d3101c42d48d5a5d20a5414388d4a5d32a0414588c2a5cf069c06c8052a5cb2c4c2b18b2091a70a3414a828711a54b8e146829511cd4b860f9858ea5bf232c29e88cea5af22d496b52dd88260ff457548b585220a1445a52db8a1e247a96cc41108262ae296bc8b7051629d296ac4831c4d4b4e547828514ed427e031909ea23f0d9c88f50ff824243fa81ec103207919460838650a52b018c94a526b86fe49aa8b4c4f322d14a0627a9280a4df019493744c78bc2131a919c06324654b461e99140a2fb01a48be51bb802246ea856c05f2159471e1bb91c6a36f0d8c8db511980c644628c6c123231944161b791049f9706347e551ff8aae47fa910c1092441470e1b791c2a1cb07ac872518980ee46220d0c1dd03413ede0338fb69f2701947c9433b86d60cea6e9c3671ba5118e08784628ebf077c3af475b80261d6a945c11d251549fe08e927ea0ab07b482a52cf89e645aa966c2a31fb541ce0919072a1bb045c86e52cb80ae00ba942c4cf25094b260f781aea58f06c40288346a58b127429f52c3898a18aa960c0d708854afe06b92bd8882174c14152bb870a4ae60f98052a56f0a3495ac2870f394ace14682930efd4ac63a785fea55f035c94752ad845e09628ecc15f23b14aae36d873ea55307a40c052a78e1a1a2a325c64b000a4682952c5d109d54a8e05784ec8147031c05150a7836e429a88dc37f03e6151c2c6462ba23618aa950c3850246186423d521b82aa486a94fc5f307a611bc1f9529d850e0a144034e1d9c3a360470e80b11b194a66037806b09253e262849298992732346498555193132362ad85571919324664884fb0a2a25e2648c97f09fe32423abcf890ead1cce7c487331bad3e2618e8f88a5374a64644851512ed4a6628b851313694a5e25891ed0b414a561918487073d4a4e3318090a52305440f08170a51f0f44220528d89a2422a935c547237d464e02b919300313b0e761818b24d54a2e1be843b08f5228e451928b114a057c457528b82b6057446248a39132228c0b0889aa1c301ac870814c84ab13a427282550bee02922c5c11f059116262c480510b154a260d581c8a50f156c30687630d5a1c6c11e85c3099145a624b916b0ab645a2942c1e902f9416682c80d0a507100c204840f19b94a062ed8497242217fa925d24b0bfd48962629224a4df03b4937527f8876037293ec0ff00ca402293dd0430d32472293cc23922f1434e02c90d2a4ef0f542ea4ff18c723fc41468080a4eb3dc47b185371e5149ce086927187d20232937c1c3005549b61478210a4d7061c766526981da016401652678bf60982932c23b0e85498e0e1802ea4c3116c3818666873b18bc1ce525f82a205c2263c55b098d49762ad82a32365496e030818b03aa400a92cc6370031495e18e83231eb149560aa8fe8a027076c80950f5830e43d2929c23905911d763ae9036a4a336fc18a8dc0a49f035c914524d830e3b727c4c323064e3e22925c5c70e95492636486c71f8e405c000808ca47f127c25a51c18b9e17241fc4daba47e36aa276c1e1210113a627685c909d1361e32e808a9ae317643054d6f8682152a6b3c105238135966b28d711ac603946b74d659aca359c0748d869acb03b40718d64a48f187c23e511b8016446a922c49709513c06832863702de1c2272dc3e51cb53b0e76181911e01490e83182109c3b490c05780b51c39490e71280ab1ca5024e0bb86630125360e6c180a91aed49067ad84c51ee148fe0c28db8a47b035c0794e3b815e02d470f4d759c7635d40c78e2ea477063c75c52398316061c7655237893e13aa91ac18b1e6148ce31e92318632006a917c5470a921392889c101222548b60ea8fe88c5718ac0b9522b836648a6117827ea44f0544912c1e302e5427e1cc909f0dc1488e2c084a309c9488621580d0a0eb) (q (ReplayFast.packedGroup 6 0x2f64607852526ca34e62e784e491230a3462348898c3a15061468c4484ab234c3ab8929033e0ccc176861f112235844448d3904aa15049ccc28d17f515060cf84990a7e0a3439386f70a82189c5fc4541a72e44f212ad391196a0ccc9948541082644ac20d86271a6621e420084171a0a31ec2fb83f307ea148c2e7809704a934e669c9393851a301269cc3332652345e146853f093230e2444c623272622245bec28d1805222619993292256188c65a83331112189c69c4889986e112c99f86f70ece4b345be841507fa22249b78d16a7270a346264d619ac24e4c1468bf6a727189c9c4c28d26cf104c60b4d618c46347e1468c209123234c3ab861f12524d9c9bf8cb50c4e22425c2c0c92251224644882e126c122461e58623066635146b0844b23ea1bdc6228767259a2e1420a83fd11224dbc68f5367925248ae1468c1ca297105c55d4f4786e60ebc9c4492985da069c0cf8333229648ac7a3892926ce4e4c9948ad315b22b749a08adaa72714fc24c8b0f0a7a2c2a9b3caf115ee2bd457c93418a0e47da973c71f0e6924a61998625268224a4994853f09322bec9738b0aa6530ccc9cc492995e22bd457c8aef23ee142c49453078bca0a8c3064f4786662c245798ad716322c747a38b1b260e1764283936701924ca29b3c0f50282106c40c4f4795e62b5c1e58b1d16320ccc54f862515fe112c8fa86f50c664d9c1a689310096142c10582231e8d48ae8a5819f06661874915939126f64e4c310939b15a62b6456d92b114c14e6e9cd939d08262bea9cec4990a7e1c8c3a784131602299c28385df0bfd4e6e58684990a7e4e6639386f722524e5e06480f6a7272bc457b8af514ca4ac624c85070bbe4ac429f538b8272014a915c61d2725452e0d38cb5033e0ccc311861f2716452c5698acf15ba2b6c24c853f15261c9c39286f70eca48ac3138ad0a457112c89e8fe1259a032414c922b14c1452e313862306664e5c1e5914b273217642098afb093214fc39187270e521bdc1139129085a032422a80f504fe2b8408a841b05924dbc409539988262c128a5cb0d1646452c58153978c462bdc2098aeea7174e2c56b5395882e2ada9bdc2b926f54e4e3109307a60e2b5a9c8c37f06994e3e99f844b271b1bdc3b3860aa717188c3139306a713034c02947578eae4bfa9c3c3890b3d4e062fb83f2a49712742ed924aa6f717d430d471387b21bac389537583e606ca9b9d21308654c0e2f884ee91e306cc028834c8eaf23c43ab930325f54d06567934115ad4c0e4759303052a0a3420b82df11ad4c0e47582df082e4c0a9afc8c705222a72475c8eb26bd4c5698a8762a6df02641fa53618826105c63f4c818826105c64052f58b9e17241f945418bc2158c2a093610e4a0a6497a5361879612742f085410e461c9c39486f7044e4d84894533584b64c6608c80dc98ef0a8c53648cf80da0f0a3abc8f10eae234c0cf833318ee4bcc9aa88cf11d60a54146934f266a238a475c295051a23aa467d2fb119e14f42ab87230e4a1c843b2873726be1764306829926320a4416688c526db141c2d0531995362a5c98c8499079603249bd535f919a0a445515355a6aa4b7a9abc37f0b1d4d2e3a685fea6834db456e53358a0e14f42ec92b1a5621c8a973caf123fe2c3a8a5d14b267d31de31092e7261a4bec47dc8fb0522104c55148fb88262332478c75711a632d40cf83330c3a4cd41bf862511e223ec16f9373270a4d0497d88fb261e4d5c63b933f0dea1c942a08411191d31de2088c76a6834dbc9ba938126964d7c9a05385a69e233a9b9ccb511f6189430e833325c64dca9c1c29926c3032413f48fb8a3a127c9ac48f18c4a18740cf833325e64d8498792fb269e4d5c478829511f54e065578afd09fa2c029bfc28d17fd4df6064829926f71ca4113827ea6f31c849bbc7370b3d4dd69a29375155e2bf4580849d0a821c8c390871b0e6e131c18a859ea6eb4d149a0853d23fe1c845568737072e167a9a0caf526822c4a9b9caff16322c7456b8af31622112c99f903526e317842ad860aa6df2b3c9b6cad923fe2b429b5c49923b14d0699f92130a8123c624c853f052a1c9c9a088f0a6a74b3c2d08185099133ce9a98cf2a6cf4d9c9b4c1fd039d4d9e27885a70b420e5c2ad8ab50a4a2c429b2c5ed07e54d8e0378222a6c34c3446792df26964d7e8ff935d85222a5a9adc3fd15cd4d662f584e4a5e74b8c9795357a3fe4d4614a9350a6ab0a5414688e8a6a7156c6755351851a237a9a7c295051a23b2494c93323fe24a29a6c5570ac6323a9a5c8c123fe232a9a4c5570ac634fa9a3c5570ac633b29a2c5570ac62c4a3abc8d30eae4cd29a1c407083a314a9a0c6f7267f0f2c8fa5327952e2a4c54c8aa3154a0f2c8fa85d9264d1d5e1d386270eae073a99ec40115c14c1e57f841316351d5e3118cb505c21d5c97d9307261d1d5e2da93030e671d5c399533b883a2aa299cc44b0eb94bbe986829125dd4cde14a88e2a66b234c1a648d1852a2342999c40711b94cc60349076a65f0a44461532d8932428628790a0a657101c5665329a2524c9e31885fea6332a5c54d9129229712648a586f491a74c644695325860a4a7a051c0a301894c869909323850e0a345c7532194f64c7e1428a92a63b01340a65319a2a24b5e0d981e7039d39061428a8c91cf) (ReplayFast.packedGroup 6 0x2b6a96cd47d25b24ceaa3ecaaf082e2b425b2cb65082e2d4aa3dc88110a61044432534386fa11f2975d47d25d64d0ca3d547da9065204a3e5483998a33742058c54a903100420b8c64a8ff0c24274547d99060ffc686547b999e101462f54798bb2177c2ed8b82a8ef027c12b547588162abaa39c393072e2a9aa38d471083a10145755471957251be2038aaaa8db47cc535546b851e27129f3d3e7139951a62ef85dd14c5519e4e5828f151d51964e8828f1529518ea31880908122aaaa31c41f080a203a7c5c3351f155186a308af908922bb2a30c44d08962b7a112c3350449517e48f828f11f95176a2c8813081e2b82a2dc9dd051e2a82a2cc421080e203aa2bc11501e55156a2a85130a2a2482a2ac9330a322ada759d4551efa121c759545589061204758545396962d248f98b46a8a317742ef8b6ca89f155c6b8544d866a47fa64ac393071e3252a25c49d0ac645d48d954498a3a18127c5c38f1f15511e2268c06a88b469c81b54438ab613ec2cf544189d6139ca1fc38306113f4602681231fa108961e68455044a10b2a1ec4550c1550ee149828d13fd4e8e1e693a2a86717bc117827d04fe3f340699432a87308bc15c827ea86f08bc15c827ca58f4afc17692c6a86b0a345ec4cff889633faa19c261255a098c04f5431854640caa17c16102be2432a16d403154550ae22a844b1a1932de1418cb704fd4e0e0af891084ab4e0c12a834aa85314344ab5427852627d2a12c2931405508e117920ca8431154682541f8ba209f2a0ec40b1a09506e0ae8936a83317dc2ea541582b626a212ac2eb04a9502e11782b504f94e0e8aa8254a6ff112c3798763227a4b6e9c18fe084ab4b6c12a8feba6fe2b5a47dc563279a3fac8d942558c46187c96d88fb2816189c12a8bf7180a2fe4225833327664f045fe4255851a0952a05d2db04aa502c1468c0518061764a0a5417883a2f32a0ad2db12b6143c7d24d399a720fca7d2cfa52411502e96d939904ab4b6c549940b04aa0a3c4e7540b91f60d2a9e0d3cd1fd6502a96dc61f25b5229e45393c0a7a305840af8900a7834f049e848a7851a0a5445348af852a22baa09c7010d95504614689fca81f2a7414789d8a81b05ec2774a3d947a0a4c57952db8c46189c96d4a09851a28228b8c29922e15006a008a98a817158c2f0860aa5b74b6c47d82ed06954fc61468bf2a5b74fc447d92da94130a4c50452db86664b6ca04c28d0526501e4ff8413141150161469327852627f296dd40515364c9c96d8aa2a80b50042099403851e277aa00c28f13a94ffe54b828f13a54ff69fc93fb851a0a4c50553f993c20a3c55253f7851a30b29fac28d18494fce1468c16a7e323ec12a834aa7df1bcc387919a84ab09540e653ed851a30ba86cc0dd21b20a029f5c19f22554fa60af8918a7cf0a3c54853e5889a182a462c297118940c624b85db20614f8e11485e70b8d4f862ed8a6aa7bf0f4c8fc53dd94124f6e1498aa2a7b30a3446253c5851a4f129ebc29314014f564ed828f153d4f4e2fb830507e5229e14988a6a763176c9d853d1914a0a3c45b53cf8802104c68253cd893a158c29c53cb80de086a9e0c29127814f2614693c7852627e2457c293115d4f161498a04a7870a4414a93c1852e27229dfc1fd03914ef647093bb851a230a9dcc29515314ede2ee8c14a5bb0a343ef48fb8c4623ec8a892fa91f723ec313915125b94ed614688e4a767127c28dc51b096922ee45d8291152123ee8a8862711f54ec627a85fea75f057c4c953ad8bee139263bcc7716394eae287889aa7530dec1a3530d8ba609fa86cc0dd21b14b8e11782b704f923ee47d930c8f234b8c3c845f38be617529d3c12f025621e29d2c5f709dd4e8e22a842ca743141c2868ab6a73f0a340af8956a5ef4bdc471484b909631ec211887890971074210884aa737013c16446318c6210ca67fc44d19fd4b4e9cd92d2a73b1c8c3879208a7370a349c8c28717154e261438b9ca68307c4994c11b058d4ac61428a849ac32a04478c2851531234e24a84a884ab234c12a88f097430a341438b9496fb0a1c5cf4929850e2e82444c28717251d5e1428a968a83104c61442558eae234c0cf8333125209542a08b7d11124ac49948d61051a301429e87230e9e40dc28982df17994ca66b0828d17f64d0460252b191122df42a08929033e0ccc9c8937b05da35841468bfb25622cf26b0c28d180122265be85411252069c0cf938905da222268bc28d108122261998d61265244ac444853d26ad2226199912b1a2e106c44488869ac335841468c23268230629c4cb7d0a8224a40d38cb5033e0ccc9c8937b0c420bb49c493292256345c8f9853f092a104c699817b26053d1e1468c189ac30a3460f4d17882634da5bec54112520ccc68b8b7d051a30046018bf7180a18948ff8bf896fb345c494861d16f9345e17685411252067c1998d611e8e4ca468b853d051a44ac61a5357851a30e2915c28d18953d1e1468c1f1832308c24c853d0e461c3c8ec895e9ac3067c199861d1a3e4ca429f8499186f0a3461b4891845208da2a0c92926fe24a42a081a70826358420d8889051a20ea444c14101ea3d1c249454192522224915937f034e4d5c65a83331122358431285409ac30a3461448919122112c99f86f70ece0a346218c4526e230ec2f5841107fa)))) (q (q (ReplayFast.packedGroup 6 0x54fe06b8444a327070c8c953efa7de3e8aa9ec26d04ad54ee0248047059154e658f8509157154de24c8538aa6b1434287850712f954ce0f582c8aa630a34536552f8c4e0702a96d17329e953ae2ef8fa4a8b7516ca75552b851a2c82a94c50f12d1549e6029525851a2b72a91c46523554dde386937696df178c2f28b6ea98b18940e0519da98a303a1d7c5e308aa0f348ce860a85770aec069827e874b0ebc1d2805290f321e42078d04aa43484c7d1551f880e10844354cc7880e331aa8ec5d307b5546e20989ce886314e49098430aa33155c1cb85091979545e2008d0eaa2b035c13f551388aa4b6aa3ec40f110507060e093c4a7bb141c98a944e83830704203947d27ba0a4c7eb950eaa230a341498900aa1f0a344fd550d87964b6e3a6874b0de23e7c96d842ea64f4c9c824547d8382101c209947d29fa2742a3ec1c128fa3f5ca85c40728c951f60e0841328f954262038413143d347e68f8af6aa0f0cd49bf54338a4650caa82ca2d05262b72a81c2290bca1ca2a80c4f109cd40d622591d3206a3f6a9edc28d14d1282681d839883830704504828f03824f6a504ca0913bd4f269e489cea9ff4e74a7a527b83a649eaa01c4f50a1e26aa9eed3c5291a104c9ee81c11412500a9eed48d082607049ee54f7851a273aa73c41b080221a28f3d1e70e6952be22a842ea877011437f845aa8670c14274541b8bc60f3422a919d0c1d50061468b00a78b50eca0041c1838250ec9e25349a69252bc6a453e9851a2fe29e2c1c128014c9e06480f2a617155c285860b13d740748ef49db93b60a4ca0d49dba7d22782293c5bf085d07062938fd30c460704a75862328b5070698581c1278a276a0e0d30b29ee4c9c22581c113d612642ab828d29fe0f2ca8094332a061bc439091d30a7603240cf94e70506271411385e50e89540e39b87610b420b343085501851a10543fa54ff851a53f67eb89cea9cf17b4117826304ba3f3414153d5819210ba993c1c122a2274c985c28f038145d610593d4838353dc31189eb0bda18748a8930b1fae4c9c0e08a051392539c4fc8557079645d4a7e86050a4a4f442c48ee2a9fb126413193d113c6477c2f282291fdd45d62858900838353f42258557052650cc0e0873522ea3e7c11794a914b550ce285945ea61727ac98587f71fae10544fc530ba9fa45444f594f72866112c98584990aae53fc1498a5b045e45d40e0850b0526517aa7fc3cb08961794a5487610de21d148e98227019232daa7ec293153d4c2e7eb94b2838312642d081b903824c2ca7a53d58a1616824f5c0f70192188c8a894f727aa27aca2dc28d28b527ae1478a2f13a627ac14689d0a7ab4f54a75d4eb15414f56a2393d513f627f4a7e8a04a7ab511ca19829328ca4f54a7ec5e32092155c9c6543385262a5a4f5c5e320921bdc3b392cd2066182c14c8557286627aaa7dcc3929f30a345874a2f889628baa23c44b288d53de30e93fca9eb126429d54f3851a30f2a78d3450aaa2c5aa77c15d0fd553b61468c34a9d70a4c50354e7a9ce27e2a74d1ed0b4d1af62d086bd05a9539e20889f4a9cb12742f3855529c705b4264447388e6538618083f4a9bf44a4a6ed2130a71536e558828d17a9447606b911ca9b352e4a6c53d7866a0d4a7e9cfd327ae2a6aa6cd427151d274e14689d2a64f4c9c54b54b9851a530aa02d40527fd52ce9e38a929fa70a3c7e953f994760a3c60c52c787220d4a7e8c04b08f9149e17693f90a4e187406b92c71fa252cca5c54d7883e317a35ec6330d79535619991f293ef013c1de452793ee149aa69c419155d5346036814d299f013c1e053e78412081c4ad4527a7ce149c9ea53e7a7ce149c9ff54cd8412081c4af54cb947e0a3c60f54678b421cdca638734a7cf4f9c2939400a7cf519c16f93f90a4e4f9c311945aa993155ca224b8586662e12a63c7211f3e512aa62c4550dde10baa33c52705de5004a40841128cd530e14789caa90f11349b849f78c3a4fe2293d3f90c3a149a485c20b1215244610589108a4f149c4fb80d7290d27dea1d93f905260a349fd93c513fa0bb44fb833523fe188c50354c18726168aa5fc557260d52f61318604a977092413e4527a8764fe427885270a561474149828d27f64f1450389f51406155c1cb85e1197a111c22592c713f952e68af85d3296f521422254b5866a47ca8afc28322be09faa59c0d7045e32daa58c7170e6952be2aa8d40a95b52ac4ff820b121952ae104820712c145d639b87350e423e7c30586110b7a45d2a54c5570bca182aa42c37d068d4b1e06b92c7088550b62ab820928894fe6a42942d290a0bbca00841329014f9e9fc944d27cd52862fb94a0a94f3e6c9d654a5860a0cc2a51c3052759528618284eaa26744cc1a9533f866a4cfaa42d4851411527e04c9266a93b0f2c7d1549b872652662ab859ea92f0fb42ea5487a90e12d28c2c49f23095216a429496a3a70f2c8e9549785de4f22a4ac46f2355524e1468bd29907320ca3d54918826105c20d8848a35346a42ff548f941250b2a46d3c929012d9e2ef85db16cd320e20a84191905522e66f841d18c1522666f842110cd4a1e2f2928696ef2ddc2088b5ca90f174465b5409a5b250249e45485882650eaa0bd41717f1520e2ed8b16a903273ca3ec28f15254cee1468c40a5b34b6455c8b030822) (ReplayFast.packedGroup 6 0x1392b15c5ed0c09473e8e7860eac530df41a256278ba617341fb56258aae4ddc8ef5623872247b62cf91ed0951588638e8764ac3f043c1558fe4ac3b4c4c80e92ce9fcb01a41b18fe4abcf1c94af35379a6f214e2b0dc4c509763d72b0cc70d0dd212c411a83d8847f179411f8fdaac2f06b40d381c0a12701a4849561589ae43c2b09c07501c6017c06795cd0035584608683e316c9583e0f78052ac1b0d9c16b82f6ac170ca4864560980ea03f406756078906040c8565605820a0232970c54725c1580e250854cac03018400e55ff89461ecaafecfed02ed4c3606b930cabf73d542628f4aabf30ccc2a555f78a8e0d1aafac22d047957ce225950cabe3141c9b695efa34a17faaf6c0ab01523642af5cda5098a36faaf4c22f2269579eaee94f4a6a7125c3b087630eca1c3438d863326a557963d981ab283d578e2d881ceabc3138ca6b51698bc245a28bec1d922f9577e05495dea4c7151c9ba48b5851a22d202dc05b24c5445602c91149e030044780505f815a417a7fbc1e51fed478e01491e28d43003c350510f8202443a85bc1db216d49260079248abbf03fc5b252338c7a00628d0c0af24660c647e38747001246826b3c0251acd0eb61d68573068d54c638684b0969354c45a455dd833e071aaedc06d205d55260f691b0a6c35524232936118b6107466c55d988963f6aaebc0490096163aaeac04d009e163a964c54d259213ba8a0c0992282174c8a655d38af64eb2ae8c57d0b75573e14f8a76ab9b19ac31c55cb89c21752163c123058d2dde2fc84ea96a32d445bb542b80924c72695c11101bd3376a158cdd1a552f265e48c4cab930a3456d55c79e0a061c6de55c58bf602641fc4a59850a0a8c52c55c3851a298212ec22f04b957060e681cf042e06caadfc11522bd56f631395bc938f0a144e35547aa8e100420b8bcea2c711948b155bd85de568a8f5c5730a993c8e3048ed69d933c8c8f58ec8ab77048c13f55b986ee11f2adbc287172156d62dc835aa4170f4c905547faa8a51fa10dc051043556ce0f381ed0a9951ae146946a93ef011c4fb4bb38232027a10dc04b04352e9e08c809c9497292c5d384171765292e2098a4a9d77120c30484811d752d96039808c834714dc0d1492992520a347204b5196ca10745a855b197ba56be1468ab8a7e34fc456555ad90560a3440455ab83ea05f2ad4c38106152f265e4829b17112e7e2e685d307e5035623880d508812d465a88b5308262d72092c0d3056e04e404a8124966f2cdc5cf4b25853e2c92ad3c957051a248291ccabb12ab0a345ef494380e603fc804493b9286255414d896c9273251449c893a98db31b46cb92391d8156365498287171d292e20e8ba29493012402382c694830c5c1928dbe9457284c2098a0c942f285c52484111455164e024804b0b2528be5208a2f278929065258a41089228da636cc6d2b1956961bb83bcab2f0a34576494585460a9c4a254d783ee05f262ad4d7108a108462a54d78836104c424547b851a2aea92dc01124b5340e9f68b04973f2e7c1538b4c99bb11346814c83990651eca6b8cdcab2b39cc7868f371b863d449328eac98db06440c28da4907f31b441f4f399b8a3ce40c58f0eaae755cc142828d123955ceab9891eab17562c4b6548bab2e5654a455267a54211ec23a812124cd568ea0b95a1851a4b62acfc095017d09762fd825cab3b0a34565559b8132095a8fcd1f90bf656662e9825896570a7c1518b2aa82f505c5ee8c03082230b2a0bd417082e104c5e95597993e33f42088d4aab2b105c2098c84ab2705042494ba5882e2e92ac8c44910e5563e226844b1331563677e92391b5d192e009864aab170a144aa4b7d96fa0a341428a8a96fb2df45515589851a31b2ac3c1410c5156165c782a716792cde151829f166d560e64e838f198124a64948aa496ef2ddc5b446ad8d5a1d8a5b7c5d916dd5606025804f029955fe08b847ca71704fc9c5557d822a0b1aab6d56d1dfa063c6d754bd8bde52f2abdc4ff188155e614f9312827704ec07c5577882e2b72a3bc26d28ed520e2ff903729054e1e0a09387092555d60f68222aae70a1c4a25571851a24eaab7c28d12d155b60c681971b494af652d82a714e9436e25081ab0a9a55b406b92bd050207e430c812321b555b617684a12ad706ac2a6855106fe0d12ab4c28d17dd559e563838f156d55961468bd0aac70a8c81a556195462c7c1058934aabf2a541518a62a62b4c546b8552baa56312aaaecc23051a2be2aadcd17103d20fe41f8c0298db31b42008c6d083620c2aacc5571979087e0f3821eaaaf2ba42058ab6aa5b54b48b05555859a0b124e9c9d313f9553eaa78401083621b2690c40f10c531b65fa840f105d317e199835a90a7317c4298419080631b244accf9112a100c690483f9826100c41f55538a0e0a8c1625551901a108c55448618a1e24523fcc861082e106c3fc4861941a108c3fd484f90c2105c20d884e90c3316c211886090b7105c211885a8ffb554450784230ff95546205840f0ff1553e665840f10c15536149880eaa97552c20b8401141d552e50f840b14195526aa48417080231a2aa4cc5b0816332aaa3cbcd08162fd2aa2c5f709cd317e6678865081a317a429c85307fe21c2aa1c3f921ce0fcaa13c28d284d2e1e2ec85df170d550627a85071625)) (q (ReplayFast.packedGroup 6 0x3ec0ea8df1062e37b41bd86e52d2a37ac93d91911bca404c34486e70d72424c2b5834f0a6a0d1ab4ac10f020e5a4e6f9843b1bb91b961bd859907f60d341a785350736433c38086e4a4f737c418b8ded06f6154c0fe84f10b76166407d81d524f6377407e81050212377c6ed8df307e258dc04f80bd028a1be48aa8f99138149ee25d8041087637cc08681031bb6377c93d91b51bca404c34486e70d720e7c229856ea4f701249c5902ba05637a287ec00321f949b6014835f20d545f6019810b1bb60fc45d980a70042358a840cddb233e420286ac36122fa1cac36786c70dba0be4849800b069e43528bec1d90b360d842b5856f0a6a181c07d8fc10876377408381051bd6376c0fa8253059143560ec859b06c258a4a42843b0a6a377408381051bc237ac6ed917d1bc613140c2856b21aa05ca8bec06904a641de7758de8837300140ec859b00d20d8400986550ca641dc35c8699037215ac25b84c51bc637848c09105a39a3792351c481073d084e0c88de083730b5c16d800b000a01a41b0801306ae1b4c38f853f0372084c142927a862f0c5c351910522f91a8e3519105832e358a351c31703b2166c034926c862f12e418b81d90b3601a41b0869f0d361a8c36386cf0dce45fc17e91050ade424c1cf82d7089a14d41a78def290a37cab47c31d1ac53bae77590af1bbd3bae07e8103020237746f98deb2d1e3bac6f1568fa2f60fc46f68ba71ac60c741ee80a72d1e5a468398df6ad1f44348e1568d830e3782396c1e506ca0c2418583dd07e212dc6f98609021e15bc8db86ff0e595246195928c9907320c62acc552922108c20e885c9caf30942098bfa978f27b4144828f14e92f1657d841315a52e665cc8bc705362e0a5bfcb7f18720a6c5e24b3196622d141538b9696630a8c14f8b3096672e64151829f16652f2672a84811cad2cde59b8bc8a80f2d0c1538b94a40f301461784131899408e02f9022914b501c4fc47fb8136481a3edc7db0ff622ac03e88a48ff701e403d89ce8fb71fec3ed807f0fe953761e694dc93db0a34149828713d9209694e8825051a2012139c27303495a2e0578090aba70c0cae9568981fe0f94048568786c2121c18a839ead0b258cab6c28d1259474602b91d0a077078c0c7906a92e325c420989749e73018c191839f20de006a75fc28d15613a5e81d839a9c6b47340e64e2fa012492400482f69b2f365c7708f0f030e37126cbce2f031e06246cb4e2f9d8206546d24daba55258f48f54da38506046c13e4d8baada3ce26c4c189031e36826bacd751d2e063c6c44d75832a06246c54b2f853e0a8c59748a1914204c4096889c9143258409588a09ae735d46b98d79031638d26b9ce2f031a35ca6c9cdab1b463afc6c98dab1b463afc6ca4b2585462c925dbcb6b176e0a6c6024bbb97762dc414d8c14ad07247c9e889629b4736ac0c981950312368a6c9c18d1b255a065eb828d156522a61478291115159fe25a82f0a8330f3ca0c562d8b9e172cb16567d84da096aa6ec33529ba10b2717c18f032e38bab3dc5cd0ba2139275fc18f032e065475f52a58b9a4a92b3cc0e5026947de1ad833323ed588e2849622a50b4734942854cacef0dfc85e5675a09a4b2ab39c30107f159c6039808ea82b24ac57d815d13a9290ea1794151485504ea0982fca11f423cb06566f85e60fca7f7cfef095159b6847801eacd7042c5b2537380d6073a644cae1051a302262bcc7b1912315a66bcc570a0e317242fccd70842217a7f1c413083621ea677cce719f213cc6774ce189f6141c6704ced99ca13d46764307860e0fd27d4c0691fc510c621883351f5217049b94431866a10c2aa2d545274a0c1429949eb93d64582b34c4a30a99538e2f394e2a35312742aa84fb2351599e25196658afe1532af3c1fd2bcd3bae0fa817a9b37366c18e8eeaacc707d4124817aaa930e14aa454e9a9d212c2b30c3412581597e15385df0a063b1431a9036abeb0e141be9110ab770474add4f0387a60d12762c16d2be936ae7628dab1b3d3b16762818b030e3b4a762cec503223c0ab2ec907041628a2b2dca0b14064c4c5035063ac8a06448315659879e57126b8c44b1ae1595e2ec8fa4a3af0f348eb56558bbe47728f5c4a323d5594e2d6911aaca313cc2ad85e1197957be2b99110abb707ccaed559983c205d2961c5cb2b312e666208b99054e2d1a865c36f2585356602b801c9aa30dd4187452788963e7c37785270c1526f62c790cb0b2126d66ac8d51136a270427989bc9abb57bc2d34d599ab235744d984fb135d27a6b288a6902b627a2b28c15f02ba27126aec4f50a0e26ea6acc5030a1e14546a74d519aba356427f8d509abb13e42858d5cac9f14446ac564d832e0082b25c077011959261be843b0689591e21380dca0c7418c107564583220062b21c329218942361b983469bf3009c0128df89fc707647f1917c91eb03fc846808a815302a46f447e391ea1f8c09888e4ac83204c407844d103d430e03390c2ac7f127c28e84b4ac7b07bc0bd563b83d2088ab1ccd3319c2104c6a8563786f60c42b1ad12505f223e6002800b1fd123b62ad931309fe082c39d47e78fce30bc420812d11d91f9e3f388f90256220a3f3c131025e1f9ab19c1ed20fa3ebaa09d4130ad558c61a08444ac5f07dc0c0524380c2490c00e562d8af2) (q (ReplayFast.packedGroup 6 0x5b643f7809b1bb55b661f180fb009a05f40bd95e1096e134c11c8ded1bea024418d86670d9a5b4ab6bcd632dab467c05d81131bbd3fde7fb8de6ada70fa417e56d18446379ab67c23921c701340bd500da0e237d46b1805f1bd603ec026800d201a08e4b1e81811bc2379426b84d3032237b46fb8de706de5ac431d801b0632419c6f8500da0e237d46b1805f1bd601346f081911bce438c6fb900d2d2337b4b36c4d702f9438e02384d31c6a438a806c0fb03ca0dbc80683e91be604746ee918b004a1a82806d249201a009c0028de505fe12dc8e650719ac6488402690711ac6017c07d904f0032377431b811d0cba37cc1f1968aa45b12446ee50cf9ac6065c6f582d103ae017c6f09063036a06dc6f283b5030606c46f684b70a8e1d546f750938c7659146f04d45ac7a009c6f242158b320852327c077004a03ec026864e83e3014c8c881d103ea07ac6f28de31bce009c0aa8d4502e60184916868903e21ae419290cf1be214dc8498deea4db078c0c7835d07020dd41bd856f1be637c46f7832500c649b4229839eab4b12e418f966d05f94d86031906aa6630e0c188500583be37dc0e98de7200a5a4293ec11f0149487e8f08deb243e3eb67d68de4a3c3075c0f291e0a43f074c0ef91e19bce37dc0378379210543761f28ddaa0ff4884b4c502180d642726b3c3130615351625e84bb1bda41fc6fb472d86b20efa1cecdf70b360d9403484b703a201441ee83050e5a376c007810b0cc6378c0f784dd1bca4724380856b0ade14dc3048def1be60e748c746638216003c11d8093202e4084813800702ed024e000800301250e760cf8c971bee0f7425b802703a201241f884650876376c6ee800f020a198c6f3839d2b4a52146f885350b3601a48f0439d896e10ec6ee86631bce04148c59155084e009c0e88049069e0e746f88fb90c46320c053927d011a377c32f866b019e038486e466383a207a40f58de31bd6055411d8662873b0414007859b00d235141ce841f1acd198e0bb8663243d35162cd9330992f37dc024836506de0dc41b58df11bda37cc6f79669060a32d47eb846508de3ee4311948b0aca4d8464b8d45082233d294ac0ff020244666ed82531bd540166b184e31bda134c6fa84b700aa012c18f8195003a1d5431b863f1bde1a44802862d1bce074c0db9181042214d42ce8df106b20d1a802c06f1be240141b083651bda138c6fb500580d6377c0378df100aa011c32e86c3096e009c94a8ded22321cf41ee8009200a00fc0ee81df1bd637dcb668ddb015e0fa40458df3047241cab66c2530149401600690050e12376c07e81011bba37ac129917aa52b01ac6ef806f1be2135c6fa83252d3212dc31b86411ffa1b9cb668de309c6135c6fb8df50b2e4a52b66c15303b6061c0b956cb9ac601bc6f88055008e010c1af836106c60d946f78ded1be637dc1f8943f2c6e0c4c05284e304725aac6f181712d933fcc00e569180aa358c0378df100d6377cb488de3009205f2b48c027015e03fc0ed818721ea4014276823906c60d946f596911be55b1e05380af2d8b02746ed506183a606dc8309042ad870f741f4969cad435a846b156c18d8603341da81831bda12dc26982fd063e37d2b5fc3f11be53ec61b18fb0ad7b001c0b956bb83c25ae687a8de0ad6f09bcb5ac0e101b55ace08081d70e115ac601381dd202d5ab6b5696af817a37a2b56c09906ba358c063824d0496378c6f596af2d5a063c6f88df506c20d946f68df709a20c42b57cd630132029c11c803706ba031c1258deb2d5a37c41b083231bda00841888637096e5abab56cddf01320254b56804900de379c6b180c705a209341318de3031625ac4ae8407081625841d48956ad5b026404a80a70472358c063824d1bc65ab4b218decad5f3ff4acc56ad806e010c1ae831d06de37dc02981f303da37946f38155031605c47f98020ad57061c6f4824d1bc55aa66f496a7849a376ab52c121013d5a8618a80131bce01a40c8801d0c6e1b0c7fe96a11bc607540a8901f02e237dc11c838506fe37cc6f791bd2c1a043408483dd1bb645ec6ee56a1862a379c0348191003a1904373863f0c5a18dc36196a1096e5a946fb838506fe37cc6f783e12c195a966f3819100d207642cd91cd04225a8e0db8de4ad430d7403490791bde0dfc6fb859b037306e41cf569fa332358c18a81912d315a760528ddaad3718248db569980c60072b4bc0690b3a0e7a86ac1b7030a0842227c24d1bd106e618c836f0e7a41e417e81b91bde113c86a8df2ad27007c910c1951bc13eb6b1e80cd849237a2054d2ed04de09e46ee918b24423ffc0668df3014e02a40708fad1bbd49560139254a4f737948bc8ddca4a73f2c6f7508d830a378280fc06903c6062c18c90ca9f970d6484646e5887632d20f8c0330976063480986890d7207c429a85371bde1b9465a41f18b3212ec0c681d5219e15a41b283710c0e37c46f981231f9605546f281f1222e377c6b1901f24a605d27e5c599097606340ea8fcb02e6409c34f828f0429407e7fe8637017659327e7c1d500223fa4329901f02aa1c040da8de50ad645dc7e7853504ea32da81dc4bb21fa40ea372c18d01f601043728389212646646ef80fd02065a4a849c37b0b3212ec0c681d52322379480986890d7215ac29a835927511b962cc84bb0082) (ReplayFast.packedGroup 6 0x136e26d95ca98eb043c775824b1bd518be7e28d63064612043178de718ea412e1958df498eb212400d837b06c6212431b8641029e1b9c1cf83990b2a165c1a78df707f63ebc213860708b118be1bd8d63064612041b1884921e237d4b26906f2d2d115e2408365001a0c8c63f86212202324c64c8c75073e115c317503d8976078c0c781730d121b9c35c926c8d670d941b78df1213237b2158c6071bbe03fc11c80551bce005405780711bd209246f591e105a20ac484986b28e7b02bc07f918b2d6a414a004c10b0c76003c42496b11bca18dc361800100121c240f08de31ac6473425b84e30e7a37b2817c10b001e2124057900d0c6e18ec361865d011600040048ff71bee57846f683610e7a5ac425b9104a01b21248904ff786ca079480b4fb19bd6043c0808df31bbe01ac6f5810b1bb6041c6ee81011bbe005477580bd048e027c0a6827d08ca037a7d6c18b2c0123d6053814c8d4307b4817466780be0eb605d801a874314dc929431b9ffa18dc00f42738e5e37a20d1c1df034505de92482f681cf08ec9499598802b358c00a8273064637c200ac0151bc609cc6f880e706c637cc0918deb0242376c11d81171bbe04748c583ad1bda0d7c6f783651bee212424380b1220623d433386a10dce16541d0834f27520fec2b984712661039e1398df110923eb46ef81771bd6047c08d81231bb637748c58df30162039c81e417784e637c4424831b1fee3eb46ef80151bc6004407d81e1008a19dc0bb8ddb024237cc2428fb10b2a1a84b6b81368d43011c02682d12da105de00a8de3002209cc6f888491fee03ec0f09017204e08ec0bb800701621a827fbc2731be2212400a8de3004a00ec6ee8119023604746ed8deb1be60f8c3314fad84e637c442480151bc603ec0898111022a358c6ed8ddd231637ac01281e104765b54350484980c6358a18dcd63109200546f181e102de05ac6f591bb237e0c6a424c4b7075a37b400a8de3009e43c46fa818f21c50eb67d682731be20eb46ed81131bbe04846f9848509265b5c18a83e11092025c6324fad84e637c41b083ad1bb604646ee802501f600546f180110226377c033811f1bd6078402286ff202e1b1c0908df3009e01341898fb10b2a0f848db82fd2386181c25b85911bed0eb61398df106c200546f183e5075a377c08881151ac637746f580631b9d0eb61398df101f6019c24380b1075a193e805867521860a4409b43ad816200546f19689201a437a139cd6304e637d41d68deb022a047c08d8ddf1bb6462c1978fad1bda193c7e3874707ba4312327c3ad1bd646ec08a8ddf00be00543278de29f5b0eb46f5811b022a377c02f81231be6047c6ed918b237600546f192731f8e193e31e90651bc10eb61398df5009a3eb4b6a83ad1bb6044c6ef805f024237cc00a8de301f6062c16890a92daa0eb46ed81131bbe017c33b9232875b5b5400a8de3047603ec1d6904b0122377408e83e31be50eb600a8de304e637d402686651fda0eb40c58fac875b00546f1823b25223782139c0151bc6063c139805f1bbe044c08a8ddb1bd608ecb6a864f0cca3f1c7f6863d1fee12dcacc427384e600546f1818f01f60eb46f684bd063e58d40f08deb237640348dfcff500410eb6b6a83aca377045408f8ddf015e376a1d6c3ad1bde00a413980151bc6063c8df8df3064e008431b863b0cba46ec6f5811f0236376c6ee83e3231658121d6c3290759438eb6a80151bc6004407d9003004a377408c811b21c50eb627883ac93ef128c2a384e6875b3f0c7e2835927523f5c251967e84e700546f1818f009e011c01b922d1bee46fc6f9836d06d237b46f7827306263f141ac89f7075a0efa139d22d1bee00dc8df8df306da37b413986372daa00828dfc0151bc603ec0908123022e376c8df8deaa45b00dc02180151bc603ec1b88df30242048c871d0811bd5437e11d8dea84e73ff4334865d008600546f18273096e404c0b981751bca001c86f8ddb047637ac08a81231bbe37cc1f18746a1bf03ec027804d023204846ee8df306d237bc2a381b3069a09bc86f42738cba1a4401b80151bc603ec8718deb04e637cc09081171bb646fe9518ddea1c7045408f811b0246377c6ed918b1be61d1c1b483dd2c6e37ba139c037008600546f180fb009e111c1b48def2c6e420408c8ddd237e49ac29a8de502aa09ca838c0611ac5403607d811f0236048c6ed918b24e237ca10ac1d904293ffe03096449fef006400f8063063e37c423c8dec8c9f044c0888ddb1ffe377218dc115023e046c6ef922d1bb50056026817b089e5b3c6ed801501f6358cb6a831b00be40348dc8fc724650c6e6ef81151bd6045c6f981111bba0054026817d02f60c6c25b82391bee3ffc1b881e50cca193c38080611fed40366b180152daa0f8c6f9811d022e37746ef805f2d9e413a00acd632daa00527d6d0671bcd0056026817d1ac6013400a8ddb02f65aac6f040158fde37d42698df709ae37b41b78d6321c600546f98123022e40346ef40159bda0fa46fb84b701f608e404886670d9a5b4c17f8015000a002435081e503be3eb46f547efa442358a18dc04d02fa134c6fa95e11bda05ec11c80fb06361fbc04a8ddb07ca02447e3863d003e358a3f7c04d02fa134c6fa87ef1be6048408b8ddb20e2377a3f7d5e11bda01340bd836d07c2))))) (q (q (q (ReplayFast.packedGroup 6 0x13146f684b70a8a3f146f7802903c6358c6f28537061a56a46f9854f08ad1516073904a866f16b4aba4273830e0544b4c81650cfa18fa10dc4b7002a07a40298e350435039e6b1801501ce12dc3f783371bc6423413985451bda12e418f8df7003a0dfc1c286371bde37cc361960d1bd20fa4b5396c28a8b07a46b18fe724a50cde0738015097612f46fb8ded063707b483d40e79ac6488483f8df709e2358c00a8d670636378c2748337210e014c6f280e703d6404c6f586851ffa1ad437f86370ae20c9c6b1431ba0fe37dc6b1801521060d743518ded063e40f46f8837306ee487c6f78df305ae1514366864121321d5400f831b21a3029c04e50999ac60b5c2a286cd0c8200a418f81e9002a41d4835801f00be029c8708ddea07b21243aa46a386ba0e046f98d6303d2005484c8df1064a165c42486a29acf358c00a8d671bc642340f482730eaa37b484c8fe71be109ce6b1805f063609cc6ef47559ac60c7c1ae80150eaa00746f7863706fa1b0c6f982fd2da65aa4b614d67a0fe37dc6b1801503c60cdc84380531bca039c0f590131bd61a147fe86b50dfe18dc6b38ded06de1a0a6b3cd671ac615c601080a70ae2467a19bc1e31ac60054028835d066e1a0c6f690991be2165c81e81511bc11a0e18f862a866f358c00a831b066e1a0c36580a71fda434404e507f9ac6005412281ed1be2014c1bf8def070637b483c86cd0c820c9483f50cfad7e376a85bc1b7042142ce1b080ff01620c541f290b3000a38ba859c0b1062a03fc1f28176a12b37b46f081fd2d4141d6086810f22313f9e0488df306c621246f08fe7070637dcb368df5064a06542cb86a3803a190437386a29fcf41d400a8052812300541c08fe706460e046f3831107ba0fc46ed919f220a18dc32e817f02fa08e40fa8091021637aa846c0151fcf41d4841473da11a4a5411c8de720e200540668deb05a23f9c6f4824d1bb6006439e91ca9fcf423411c907104de3f9c889508d815e5aa283ad0752551420687f8df2a0eb01ac6ef806f1be240be6f48239049a09246ed902f1bd5419e02a8667003a377c0c8806b1bcd418e00a83dd07ca5b346ed502b814e40ac8cf4f038c763eb26e9d0712d2e0e7c6fa859b292237da426cddb02164202350c31d1bda0dd487842cba0e2007431b8691002a07648c090cb1bca583c6f142b18596358c3508de71bea0de42d58de9109a0ac46f1818b1bbe418c19782d312ad0ac602484d30302164412682b11bb50b2e6fa8de90d42379c6e98d63109a377c83885ab06f202ec83180210c7a19dc197907106f200541e1847f00a607e46f581010595374e1bc80151ba642346f1484d86f200540368d63109a062c6f18dd383ee014a426c06d20e216ac1bc8dd320ce379431b86911e06378c0fb884ca0cf358c1bc801d20c70c746f684d121e13c0e00a8ffd2026422425b8239215e376c11d8deb03f2163429a90b69ba70054aed484d802a134cb07858d1bca378429a91808d4337d40f690668d07017c6ef96af20e2379c4248df1002a039c84c8ded063e01543508df70972425402f8ddf204213c404f809d2b0217ec1f983a90b9e1394426431ba33e41c46f388491be2005407390991bda0cdc18f86cd0c825a4a073cd6320e2379c00a81ed03d2079c6fb8de31bca12ec0c790130d121b340738ded063e470c18d83dd014e027c8cf40e79ac641c46f381e91bc6063c0f68df70976079c6f290130d0a1bfc35a81eb1bd6017c6ef80e72d5e15c600a809f013a0f741f882391be6182483a84630d0609bc213866481cf376c8cf90711bce07a46f181eb1bd6063c0f68df70976079c6f290131ffa18dc4248df10066039c1ee801f0626431219bc01500aa21246f890711bce1a846fb909900a637b41b9854505ae37ba054c1f50152379419b9690815319a432e836b0aa60cccb1e91cd0472092412991110ae2376c02a80a88eb7073c8bb457183ea1b0c0148015096e135c6f6801305ae0bfc38482f907ba5b346ed875b01fe37cc6ef8315222e37c219bc6910a6e0cdc8c08de0866f0dac36082d70a6e0cdc6e982990d9e1b0c27895ab096e15c417c82ff0ad611542f183910b4e0f14307466581be37722a2c31f22fd138608191bc8773120c165c2d1026d091603786a0806f005401b81ed212900de6ef8d631bce49b4057803700820d7400a805324ca378c1658deb05a21384158824508fe0ee409b85910cea138c31d8ded063a199a122c2391bbe0b446b1926d00820d7400a847d08f63c0c1ee842723163774b45865f0cca19ac35b80d1216609bc6f281b30a8a482c1228de889c337ac1688d6324da02bc01b8043219e37d46f084d320c6060cb5142cb9bbe358c9328de324da186427082cb1e074a2c6f783671bda138c0be42cb802a1864936918b1bba49c413780cd059513866ef8d63015e02141ae8015074a0ea41dc80bf218e138c2708ded063a0d9c1f288471bde3c0c1fc52658e86499411c922ca4e31864020835d08fa4a841ee842720b21d1a936c1f703f2378c9328deaa4d710ec7d55125898a423447cd12511f20bfa929c3751be148b68398deaa37737ac8c88de4a24352446fa5105a0e25934881d6151be9438e8cf8d62a1bf0e041bd8df3085637ba854c31d2195424e8788df4a0df092c6f45065831e358a829c27f0365) (ReplayFast.packedGroup 6 0x3426a82470ef2400a123c015014e02741238de8834702246f68375053a358c07380a91bc6062c00a919103e237d419681a31f890a760448ded053a37c41658478853b0aa46f980e70152378c0ea90711ac6062c14e884d1bd60d947df8df6859700540448ded059637dc1b58def201e0d7407380a91bc607548388d6303160a744268deb2322325c1948fc285970aa46f980e70152378c0ea90711ac6062c14e884d06750aa607380a91bc607548388d6303160a744268deb002a0d8c1b883691be237dc6f781f9201d0a760448ded1ac6039c0548de303160054154809d013e08e41f88df306c60dc41b48df11bee37bc158900f064e07cc6f2829d21110aa602080891bda358c07380a91bc641c400a80a72d5a02941f88df306c60dc46f88df705620c9c8588f031bd619d46f480bd0772377a044c0150552010404482cb07ba027cb5680a4855302a46f182a91be20c5c07381d51ac6062c83886b4810f08e400a80a7010e5b1218bc4c5062d0b2e1d08367059637ba1d0c2a91be2039c0548de303aa358c0c5907111f2449418bc4bd056237da165c2a91be2358c00a900f063a0aa46f880e70152378c0ea8d63031641c48658df7056207cc25e8de5053a404a044c2a91be2039c0548de303aa358c0c590711bb6022425b82cb1bee0ac418f868306da37cc18b833b9f7e37aa18bc18b04760a74acc42cb9ac6039c0548de303aa062c83890a88113376c07380a91bc607546b1818b20e200341658df7098a0dbc892878f200e1c24044925885970aa46f880e70152378c0ea8d63031641c415884bd063e40446f782cb1bca404c7fe8637233e0082165c5af22350aa617980e70152378c6b18015203e42546fb82a925723792154c0a91bc6358c073818b03aa0d8483883190c5612f46fa84b7203e37dc1799095055237ac0fc82cb062e43b46ed4317821a37cc2d490c6859702a46f1802706c2358c18c80e703aa062c838906a855302a46f18155004e0d846b1831901ce07540c59071001a40546b1831901ce02a46f181d50316086c0b8829d9ffa18dc7d6421b8216376c0739071047241da054c0e720e2358c05481d103ee07bc0fa8df71bca37ac10d8df1055237b418c829c855302a40289615055202a40fb8df701ce086c6f8859b03fa358c6fa85bb032e0c944be42a9815207dc6fb80e703de37940fa8deb03a241c46b18313053b0a746f0421b8152039c6b1821b0552065c16542a983ee37dc154859905970cbc6fa42a983a207dc6fb81ef1bca07d46f582cb062601448388d63062e0aa431b869b00423e4c6f48ddf0e5e467a154c02720e2358c00680150d221b0436787092d6615b408781071bbe181c1548df31bba123423d81a52516109c005833b1bdd0c5e0fb8df706de0ca46f6429d804e00340c881b702a6007431b863f0d2218b48c090430342083c14e85590e11086e05481ef1bca07dc6fb80e720e2358c10d8df5032e16646f0869d059714d41d0421b843637b426b90fa843702a40f78de5004e07d46f581f71bee074407390711ac600341b7821b1bde3f2c7d585352d2a194c6f086992301086e05481ef1bca07dc6fb853700a2039c6b182131bc25a3c16542138426358a0d1c75523d63f2a054c0e71ac600540d18df1201e37bc10d8ded042602a210dc1a31be2005484b40a9834637c400a80a90cc237ca054cd63063a0d9c01481a31be2039c8388d63043637d41588df703b241ac6b1801520ea043c0868deb1bb602a404e8637014e008210dc0e720e2358c00a805306f237dc0ec90110373086c6f441a3802a068c029817d1ac637d419280e70b3a065c1c481fd037237b427183030b7625f20dcc4b706ba358c19280e70b3a41c400a83171bee0e141bf8df31bde41e436386cd0dc21904b4b8fb72c9a11fc47a8dde8347039c6b1966d1bda05f425b84d31bee068c10984571ac5068e2cd83611ac60c6483886370c821b0c37381b88343074c85b40e79ac6379c0738df50a8a06846f881a31bc607a426b8fe688c707b4029421b98ea04346ed41a39ac65a340d08df11092379c2a2821b002a37a40d1908706ba0e041bd83831bc237cc6f78df702a200a491381e31fda118c7f441a39bd206846f888491bce151410d8d63001a00546f2802703b6404c8138fed0346014c1ae83810ca637cc231cc75243a376a0d1cde5004e21246b1800d03da07ac6fb8deb1f623fda0d0cde7002a039c6fa854506ea420c6f190871bca05542db832d07860ac46fb821b044608740f581b51bd61a8c340868520321bfc0d181a11bde37747e183dd1f8a37dc2669669231e1b9421384631be51a8e90d82391bd21894133454581ce37d435185b70a8a58ec6f1454581ce37d435185b70a8a1b146f78755865e1cb2362cded01ce1a8c1588df706de37d42db821b05ae5a3c17c86c52032088c10e81e7036a37940aa81a28d6b0c7431546a39bda37c41b08d63063221242a2821b01ce37d400680152106378c35186b51bca088c19b8de903d637dc6f58fb12d621b1c81382fd0ebe0f7411c823b2d391ad600a90868d47039c2da8df48cfb58f40e64571a05e377a2a2c0e700a243cc6fa445786325a6210dc21b1bc612dc0738df5066e37dc2628ded08ae11e46f8445781ce37d422b81e721e5115e42480e71bea0cdc6fb821b1bc6)) (q (ReplayFast.packedGroup 6 0x3ff40b48239029e0224005806b1bbe01bc6f880cb07ba01546b18de102a243d494896cb007e078c6f58df7149218643038df3090a11820b5c44f02d305a409bc1371bc505a6044800b00d6377c06581751bda0fc46f9810300de37c41b184871ac60c8c94c80e700aa00340b5816f060a25d45a987bd02d105be4d58b730f1e05a60b4870882d70224005806b1bbe01bc6f880cb02ea37b424383f1253237cc07383dd00aa358c00684b70c5e37bc270816b02de24fa0bac0e70d860224005806b1bbe01bc6f880cb07ba01546b1831906c2470cb0682fd1bee37bc25b84bd1bea594c6f281db0c96040c7759080826f0224024817a81cf02246b1800b0c6e01bc6f8832301cd0346044800b00d6377c0378df100aa358c010c32301760082005c0cb1ac6379c0688de30316002c6f683f11be604dc31b86dd037237c41b1832302e906e604480551ac601b46ef80bb003104de6f380d11bc6358c0c5808900aa06e41918df1233204dc6ef8677017648ca0dcc0cb001637b41f88df31ac6379c0688de31e0619d437081371be20d8c0bac4811ba504de0a780cb001637b41f88df31bce03446f181d51ac60f740448055001a01b46ef80bb0206120c27081371bde37a41688deb049654ec303846108ba0dc419484271bee3f142bf8cb48017379c0688de303aa358c0c580cb07ba05d431b86c31ffa5a3c0dc831702e6002c17d41b981960f740ba86370d865a3c6f380d11bc607546b1808903163ff46f8807106c20bdc0058171047242bc6f441759ac6022418e80e7a0ce3782068c01501a2113c04e40d181960224024809902f5032e00a80a5019641bc6f540cb81120054052809f014e08e402a8d6301965aec6f140cb802a113c05240a9880e104c5fa408981ce41c40448ded01a202a41c081b91be502a66b18175233e039c0548de301a205d46ed810b1bd600540868df31f7e37dc0658df10b3646446f281d520e207ec31f862d21aa37820bac1f1011237b407380a91bc607546b1818b002a029404f8239014e07ec31b8ffd02ea12dc18841fb83e202246f68d6301ce02a46f1818b20e20084189830883e3032c6f88d6301ce02a46f1818b20e200540fd8deb232237940f884b720263ff431b902b217d07c60fd8deb01a20a740448ded1ac6039c0548de30316005410a8ddb021a37cc7df8df703e2424a10ac0cb1be20a740448ded0152378c0738d6307e237cc19184811e061b846e941fb81a202246f6810b021e433a068c2151bca032c6f8829d011237b407380a91bc607546b1818b20e2003400a80d1202e00a46f7837b2322014c6f581f31bee07ec25b839d21fa0c4c7e141fb811237b40148def06f602a46f190f10f1e12ec6fa40d1842a37940658df1011237b4073801503f60344185919100a60c246f581f3073903460fd9027019637c414e80891bda358c07380a91bc6062c838838306f637dc6f7859b0052034418684b705523f3c6f540d19ac600340739071053a02a46f181d5011237b41bd8def00521934335818b00a208546f2801507ba086c6f582470c0e0b2489d823904de09e40b88ddd000e437c068424787ba039c0548de303aa41c46b1800d053a02246f6837b1bde00a432a8703019637c41c091b71be5086e07380a91bc607548388d63001a0a740448ded06f637bc01486550e060e046f980cb1be20e0cb4d8df6842b032c6f8829d011237b407380a91bc607546b1818b20e2003400a802702aa49548e49017096e1a6438081fb1f8a422c1858def1bee014429b859b1f5206942b6829f20d237aa0fdcd6301ce02a46f183131e05032e14e80891bda039c0548de303aa358c0c59071002a0dd4065805303e637940fd919524a907ee06580891bda0dd400a805303f237ac0f98de51ac6039c0548de30316091c087810704360c4c6f98ddd21123fcc8be40cb811237b48ca80ca834703fc6ef40cb834637bc6fb80891bda0dd400a81fb042a091c8c88de50a6e02a46f18155053a039c0ea8d630316404c340868920321b4435c81a50ad609bc2ca83bf069e0ce421380cb0cc908560d18def005202246f68375053a039c0548de303aa358c0c59071002a085492a82a92375085607380a91bc6075483881a31bde00a46b1829d031641ac10a8df5096e1a82154c29d01ce02a46f181d51ac6062c838800d002a401c11c823b200643446ed421583f6068c6f780291bee02246f68375053a039c0548de303aa358c0c59071001a00542cc84bb03e237ac12391e32246401c151869b0429091e6f58375002a042c08781011bb637cc6ef83f11f76123492341fb834637bc0148df7011237b41ba829d01ce02a46f181d51ac6062c838801506260cb4781906b1bea1a7c3958599097607c410a856f054a37aa0d1cdf7053a02246f680e70152378c0ea8d63031641c40d18deb03f658dc7e28313065a37d4426903b07e2043c6f941fb815200540448ded201e039c0fe8df7034607ec6f5829d1bc607546b1818b20e212dc1238313060a0cb487e884d014a41ac2fc969513ee32d2123c0a9011237b40738df7034637ac1ba829d1bc607546b1818b20e23f0c7e483dd0cc6376c1f88df30c36043c1238df5064e40ea123c1a31bd602246f68fc3053a039c83880a91bc607541ee86631bb60fc46f98609021e0fbc1ba8d630316) (q (ReplayFast.packedGroup 6 0x21c20dcc11d01bd068e11780de83430684a73885c8343104c97441838a9a0d320bac5cb0ba6096a0b9d4d70a9905c6279849723d905be19a913323ad05ae117808882d30f34a894153881e20a2068c0d1026f172c1ed40d181a21004073d3e915a103462fb8c88819b17242e681ab00422e1414140cb8a1e266a048d6690392154c8f8408bab7a18a2044d13f2a7e56ec9a14071824611f2010c1ab0aa100561a08550801717442e48258801307b42d98220800f019c87740038b1216441bf85508003000411c8021026d00060058ddb1ac6001c6ef80af0002022402a80091bce01c40ec81d303ae000c6fb8de51bd637b4158831f2c9a00dc31b906d1bb900260108de30002002c6ed8089001237948028de0801300246f580150016376c6b180071bbe02bc044805501150026044806f1be200540058ddb1ac6001c6ef80af0002010c01f805503ca37dc00c86370012361a010cde90016376c6b180071bbe02bc0448055000207846f581db1bca005401082390117413c6ee803781f246d2010c0bf04c900566b180152d1a378a00ac0071bbe00040218d63002a00846f581d723c2379c6f8902f01a1008600080430041001e000808900d6379c0eb8deb03a637940ec8df703aa378c0218d63000637b4003863720c65b02003c08900d6379c0018ded2d3e3782001c00103ae37ac0e98de503b237dc0ea8de3019a0ed2000c00b011201546b180010116039c001919906c60d9401b8df31bee378c426922c80070004048808900e2000c6f78ddf000e37b40058ddb1ac6032c6f181530c6e19747fe83291f863f141ee84b72d7a1d1a001c00b1bb60dac1b4800282a7377c0058ddb1ac602bc04480550031032e6f0800b1bb6358c05780911bce022c044805500920054b2286370c7e1a4431681531bca429c0658dea82a718fc31686370d9e02446f3808b0002001c6f6808900aa060c1da84b709ae37dc6fa859904223e4c0da8deb2a763f3430385350ad1039e04882131bcd02460458001000e37b4020800b1bb6022402a804b0092358c00a806f00d61acc6f88ddf1bee0d8c01b80af1be6378c8398deb09da08ec8328df509a216b47d780bf0c42121c411408b8002001c6f680410016376c04480551ac608e40458de301220d946fb80e700d6377c057868720ca4482073c0010472022c6f180410016376c04480551ac6379c0c5919f0d0d02460058ddb0112358c6f8919900de377c3a18de6811702246b18de1006e37c48cc806f1bbe379c0c8873c806f001c6f68d6306c60d946f98df709c60242003c00b1bb602241b0836f06da37c48cc80039bee00dc6f94001800e000c6f18001004303340058ddb011201540248d63030237840c881951bce37d4037806b09ae37c46ef8ded21ba4682000c0031bc6001c00080a71bd2092413240018016376c04581a3011605ac31f862d0c6e1a440058ddb021a37cc0828ddd000e00040108de7011246646f080e70eb63792073c08900aa46040d085350b2a166c8c18df68197054c830408b800e000404480551ac6021e00690028003002c6ed808900aa01246b18015004e009401c80011bca377400c82790c6e197485c808a8007358c00a8de102a2022402a8049000e032c0b786371ffa05c411c80030d22039c6f390611bca05cc0058ddb02d245e478081051bb9000e6f08151019605bc31b8ffd02e2001c04480551ac6003404380030e1105be6b180cb0016022402a919f0031000e0138025000637946ee927902e105ae044800b1bb603fc6ef919900aa42fc6b141698016376c04480551ac6009c01280391bca377493c868681cf032c003800b1bb6022402a8d6300d6377c07f868704720084013802524f500860058ddb011201ac6ef80ff00de37c402a8d63001a1c2431b802081975a346b140078016376c04480551ac637ac0038de700d6377c05780cb1bc608ecb5c40cb800e379c0658deb01a3358c044800b1bb601ac6ef80af00de37c40858055001a58f46f296b10c764032003c0cb02d2022402a8d63001a002c6ed8deb0216034480b902720161c2433886370096039c6f1823b200e05bc0b584b7000e115c90c8ded07ba0c42073c0cb0016376c6f5810b1ac60034044805501a21c2431b801520065b1c6ef919901ce3782068c0d11bc105be11d817082d302240248d63031605ec6f140d18196002c6ed8deb1ac606440688de304761dd2068cd450197002c6ed8deb0216022402a8d630472032c6f18169000237840688df1233201bc6ef8de7015e05ba068c0891bc2000411c800b1bb6042c02a8d6301a2379c8cf816e81cf358c0c8808900aa012c00e969f01cd05be0458ff52c8905a611c800b1bb6042c04480551ac6003438490170ce2402c0b4816b8016376c085808900aa358c00680151be246640378ddf1bce1244168910f1bba5adc81141698016376c0858d63001a022402a87090c6e012c1c480d11bce01c46f081912d3e41ac073cded064a440a068c0891ac601ac2b840cb8472022402a8d632d72438c005c0891ac6002c0358ddf017605ac6f18d632d1a05ac6f180cb02d2026411c80e71ffa1ac4044800b00d6377c0378df100aa358c00680d10ed6422431d8de502de09bc8378deb020256640f08ff7056612dc3848df70c0e164c1af85471bdd05be0b58de301ce) (ReplayFast.packedGroup 6 0x48fa4d7c8e10826236a4d5cfab0a95030613380c08ff711ac3fd4979924a2b644768ad492eb3f149469668927f06a42a749319262143c28c8bd4926350a44b149178b064442488c0570031133626690f0920f4e84a9c48f59f3e46ca477ce292bda396246ccbfd0ac62ffa464c29511b107860f081dd1df1220643f883d025e1f92438cc35051a2c2a432cb3116fd17a65b785e91711217e14683c490bb2f3c1468aaa90b7337469846bd81fa1af2429c1d5230d124607e8490909b148cae9484980ce42ca423c0ff2d151d561b98754908b019cb4348298bc64f9240cc11721d51fbe0da8bc6801301bc00447bd80ae006a3bcc37f25c11dd605696108ed7038cb044769804637e23afc11901bd1d6e039905e8e8f0e1493347438bd64c5a39ec061223d16a62d488528e5f14d412a472d98c631e42268c708e5749845b247019f8643141ad46c78a9615441c192b88d830ca486046bd80b259e234dc1052c951a660dd802a8a3b0dcc39643c5878a2c6c34d8aff0a3a104c56b451d8a3a1a62342c46f253e4ea489c451d8e560f163118b190a3a20641e2861d0d790f1658c869b15fe1b04579870115ce17b454f861d0c0a2c7422583c516121b1c58885250d09147630e869b15fe1c043608af3163a112c28e46c18d362bfc3608819082a455456b46c18e022b9c3978623163218742f68a9f0d7a1814341852b16222c2436384470d811cbe3808ae70d362bfc342cab508221a1235eca9f04c61af2380c69b15fe0ff456b91550d362bfc2048819080a2ad4579872f158a18743118b1d0d362bfc54f8b1907261c043b087670de21c1c82484890192049c09780f311911cbe34d8aff07fa2b5c20282dd15691b3e13d81ca8d7b1af458e869b15fe111c226844b15ce2bcc360d2f3050a46ac54346bd926229b458e92cd0ed21afc34d8aff052223243b08c77041623b413382d51622049c35e8ab5072e145c36046bd8de21a6c57f86bd15ae3f5c8aa8ae7264e2bca35ec69b15fe4d6c292872f10322a7c34189310416187458e826314da179463b85950d362bfc182923f1612142c35e85530d9e4eb422385cf26c91af63448529090a1af2397c69b082a2bfa395cb1b0d36101c57f4701963a1a6c57f948720662c4463b82630d051476380851c8e37473413e47018d362bfc31184211635147657387011612147458d869b15fe10742098ab505c62b5a2d2c22f0ba9147658c8b1d0bda1c6c54f83c50c0a098c4988c7711da58fc58843c58d362bfc278852b0a3a24c455a8b1104160e5c9b8855b078a169238dc8190d362bfc20a86848e032c64380850b12611c065738b190d8e2c4449886850d9f1a6c57f8b19163a104455a86cf07121a6c57f841316361b9629294a48d9f1a6c57f84150826206458d8683153e098c3608a6c8d8f2c74362c4f326e2125c90787608d834b3410591570ec91ae62ad935326e11ad60a080f28d674c6413f46b18bea50e411782b926691a8e8d385fe8d4317dc34fc3051a711a6e979869b10321a760a080f88d37189458d841b081e2b5c34ccfd715cd1a2630683c50b451a1e24b94e28d0b3f5c56b46838a4a1be2340c5f707f119960ad815d1615198e2bf91108cc3128c0d9464d85be56f2317ccd1083621ca315c55726ee482230cc5510a9618460f985908b67479c2cf45ad8ab605c22d4c5a90816216a2d4c5a9081e106c62945a9908a10044234593804e3fea2bbc06b029915d62ad93132c4213222b8c1f504f915b627f94e48ad73a6c73180af1b491566721870a8a730cd4a9085388a8b15142b8855907fa15b42b58a0f0a5628ca2b5c56d1faa15ac29594b88adb18741fe84150aea180c2b585770ad915ae20a87f713ea14942b58a028aef13c414689cb13c21fd429289d90bc2156c9a9930726264dc44e28299088e45022bad50f13a115662b885590a8a13c4506852b0a4a28944838a270aea18745164575892e17842ad93530b424f949b88739143e111c225871b0bda288426383d32cdd15c62b8841313f2104ca7b457193be11fc14688a48ad311bc96845598a8a15642b4847f114a156420985450ad2082c48b45698ad214944fa820b120515a61fe85691212082c4fd45698ad224445014569882a15a42b5820b0ad915be1e991428adb0a3447e456b89e216544fa852b1402240424b856b0c3a282c2f0855b26a6596c9b88299088e12048a0859f13c61ce438d94e28ad7098c4f189c90bce05b40af822922d2406c50588a713da0f2ca4a89fc8ad31fa410587f68ab31654b2e89f885e70bcc1fc454588224f2229bc4950b7a47942a645298e761842276c28712a5138630883c523e1135605b90c2892302d4b09446189a658ba22ec1bb1d91113e2ab94f4877314a489b43b58a5212d21d0c29b054e2f7a160c11502960124160439d88ce124c1ba83f486772cac59f431799ba352a17dc2fb09e613f44bb42fb92f214244d742cb996a27dc8f542b383560732158c3930b3d0aa61548f211dee061c6ec42a99b1236b40ca8ec6853b57bc8f583fb245d091e28a91dd041640fa110c5732bfd086e2bb8574842b4a9c8ef4213860a48da03cc07900f601f4465407991de01e456c41f1a50607c420d8421198908467f1885e83f70df48d741f1a50634349418415199d078e2258d0a83430684440886507fa)))) (q (q (ReplayFast.packedGroup 6 0x15e64268ab1142217f42bc87470c3e01c23a3c61f08fa0484a9e457989e228445ad830509d24a942bc857d0e8e014c1db830509e20cc25aec3ab0af60c0c5ae84e509bb13741984b77856a2dda426c84d156217f40d04faf856e09fa5bbc2b700a521365088b5b060a2ddc97a884c96ef2ddc5088b5b02f20c1427883f501363ebc0294b7796b60c1427892f516ed3ebe1db83309f1324dc146896c9bc3173c1ed4ab7845e2ada62bc28d15dd0fae2e783eb09c92d6e7c48ab116b610744904ab18c4e2842490c9210a1e2ac24b8c5fd1bc2315c28789709f130a344984de18a32143420b898e99af106c20b88088e8f11ac238874697bb108c6374b5f96be20342078acc96bf100420d880e8c5f18bc200840f10cd2d762bd830309d12d6e557850d15f52d665ac8d0f084221ca5acc40728f929762838a5c88c70e142314a119422141c2fe8a5d94ba33125abc46527bd0ea604c84f10d260c142e7936f16ee11ac0bc83a929491ace3598260956f3e2413f4a5d851a45ba508ca1110e116162c3858500a5284628a85fd22de27961468962920f0a4414a8a9a8f4b0c14b2c47a39672167e1468a5c855b112c9578a1085573c6ca6d890716ae536c5aa89e50bbe4b4c55b8bdb0f4a1e8c547829313ea2d6c14c82ad0556167c5ac8bd88b3f0a4c81b87530c661d34386855727ba4dac2cf8de096b306aca8e827c96af536c5aa89e525a61d245ab8b5919ae141c64084012a4631aa5acc0d70bbe40dc3a6872116b22f6c547829313ea2d6c14c8e6105020ccc0cf81ab22562f625add0370e963e7c162931322c2154c5eb95ff17b12d663a58f9f01ae4b34223913f0ba65454a2b915e96af2d5c483c907051a2f725abd0370e9a2adc5e88bcd151e0f2cb0c4ab7956e40dc3a58f9f260e154c15185df24ba458414694c3156657fc1e24b558e9248e24f2cb5516ba2d6c3a492d316be176459c828f13ca2d5caaa86a296af154c2ad855716ae57fc5ac4aff88ca2bfa632c72d089611546324fad8aa655125c5c5571d89283e2c0858300a50e865078b39141e0e845c54b258b02488c1bd9110941f283c14d8b2516bd3ea61498a149f3701247da45f18be215fc30d41478096013c0a34e5f9cd2397c0c88d809207240c4904f85a2aa34ae69580f68e9318747c286211fae1d247c286211fae56bc1468f9295732ae4404840f1555313e2078c4e920705844814f93a8de2aba5d9cbb301ed29262e78a489f0b18747c24f8d81ae50e27c4cbb304b53e1631095a2915322a446b829713e93c6e78d8f7991ae0a545474f1b851a0a4445c4f038b8212a2780c74d04661d12775c4a325913b1e336865b01013b1631995e70b412d765ad850716b92f765ed850717b93af63128a269d730cd48ad4e9f87263d824f7c9ef05120a144fa49ef93de0a3c5c54e99ac62450c1a082790a9e3efc1d8835a9ce306aca0f80208a9315241414e61a61a54fa72cc5d32a7d005600a82792c61390e1c2905a802b0d0400a854f0946431a717d1432cc2173c1a08015236a110a701c57f2bfd34ae69580f89bff0924b1e4dfb839e085c10c80f901ee4c441d3835b067e0df412a95c09bf301ac9804df780de420a2cfcfe50b3d37d60b684ff250d37ce105936c9b23061c7304d759aea3a646c881871d3d37c613085d307f137be14c95149bdb0d8417b4de789f6379a6f5c427019d37a67c28f1b097a3de26f3c5db0aaa1a8a019c0330035379608181349bbf377c76c4de38aa616ca6f0c5070bbe1a8a6efc4c51dc537762aa859e9bb735bc2e791429baf125c27984a8918b06ac8a382810ba208bc09190290f6522be45788c513ad374e2ea827b035d326e2e885cd09d63e6cb3d41f38a9615440f981ae93ef15b4a5885a08c6b0a6c762863513ed28c6a848a310802288a58ec3512595290e52194148003000407480e51c4d000600080e31bfd2bbea308b1d15dd321e7e1911093832704a9a929b190e14644d949c19ba6326cb2789c09ba73e2494d850b12fd351e75e84871f19336e6a38c8119b506de0db8e029b5b4e445474d8997b62ade1468ab682ef38bc00281769b0f008c0148dfa886f10dcb144a5794ae08146254d6786de0bf20f8cd23182a082c4d141a183e206826b1c0e124fd352e1f08e709793111c2418bc89a8b0fd41e9847a9a7310045744d3198020a3456c4d219e620f947344ccf982210046004cc5986a54a46244c9786ca166c1cf4a9fa6c6014454f4c798942245e48b861898ef176c8d44c7583fa4a22464c8b7116b229c15988b4917722ec14688c898e3108c205886e98c71dacae68ab498a7314c6dc859b1bad314e2cb85991b692f5605991bf01192f1e295962a97574d246a14b85880234825bfc37f2bed2dce012905c96a7046c13b80da9663011c02783c2945b125c0af8a2c963b2c1422a8ae09637508469d4b19889611246374b11882e104c5094b098906120475c4aff87a60fda579cf732c363c3a573caed08022b723f2c115029501fe03c87e500fe206a56bc3e51e0d2b1603a80e921992ad602f80b500312a7e03783c2950f06acb0144e78b9a17442734a6d86824442524c30909dd28b627c84ac944f28b451394d315a128b6404881308222032513c41f082a2aa2512c0bd029128861c985a6941f2c945d549f78bb6140c2ff49df8a3e) (ReplayFast.packedGroup 6 0x3f067e08254a0ef0a3483ac29111351f7e3ef8295100d41c617195bca0df05b454e506d83163a82834c18b1e5d419e14692fca0cb0a443ee5063a7a25a0c0ae89c8a0c347c40e44a1b85220a344594863872e286a03fcbe1066a2fda03cc07f00f2218a82fc8e9052a2a826eec3971bb941765ad8a9c9fc73f8c582505ba66e2a6a827c291051e22aa825ca9520930a5446e48f791d204c447b47e18fc24e9c97b8c249b0f240445342ab8bfa0aaa1f5c5f707d5325e0348c968c6b176c31a45e98bba17a235cc5e10d711a6602b8698812700ec049481980da2062645c74919152c460128d869457093c93e4a2386de569235cc50b0d7111760fe845c812700e40494a1780ca5aca003c103000d278e5118a1691e70a1440248e38526278a3f0c8e30fc204c44794a2394562c4420e8a22a07f1fe4147903da07a106c20b882aa07b20bc2118bcca067108c81948db93f20a5c46d4c1d82d2307281dd03717161d4a7a9c2a31ea5219e20b842310cd40ce205883099b717f466d502f882e108c4314cd199a231bc2008c6099a3102c20b8cd0a057303c2008bfe81970ec40654fe782823f9a814d51128bd28465089425281d409e843827c92a7254c2878bc2a04720f4146881aa03f4f6c5a2501595c60a346055013a7322b4a662d40118552b0e16e915515863e5c57840cb819617f48b7828d198a17f4065916f0a2a141c4f25011a01a4e24550500d850a485a663cc25051a2bea5cbccc7172e401e1438a9a851307041444879aa3e21e2414c55710513f9e060917b01e53e7606b915e9aa74b941e24cff87a611949e94b85970a333420d886e99cb299c2098a6099bf104c99e4cd58bfa45ba4b8c97118212ee65808ab188262b624ebc5571aa5271e9af829527692636b1e827c84270c1424f94a70425241e48393d911c525c61468ae88b1f0de42c74921851a2592130c11b2051032e06582e504c1139e0bd84e68afb16e40e7451999fe2632065c26105ce032c4e343b78546246a065c26105ce032c13086271561032e06583b185ce0982065c261076625c42dc8261076e0eac1d889d70afa014c1d9825b09e20724b1e80cb0a32025c49049d78766096c27880cb060a275a5ccd2b115392d6e14391649667337c2099516956313c4a5280ca81b3036455884430ba656ea558c0d908892a0e12a844293db2ccc5cc49c78c4e25c2457c305115e174c4e349d789d258f40e449c7812e56ec1fa44db8bbe4f821d8c627076254bc26d43b18c4e0ec24c5cce90836222a44ccbfd083620e227dccf1082635021d8c3b10a06339444c829311350ec627d83b092e333542fe8ab112e1136e27d84db0a060ec24b8d403131524060e087ee89f7189c27d81c127662402498c123023e0fd2144c97115060a244eb4921860a17dc7ce95428fdf27b43f789c7139124064f687ef09b6143c4eb48af8bee0c1484d46a1888e1a820a9c1531771146627880cb0a0317dc18291c109d513ee9d984fa842717dc10944fb89f622bc2878901113113ee14988af052e4eaa130c2610a0217f4ade8b5a87630ec427d426184c20bbc28c8931051a2482454c1c111512e1e3108b868a333f9c9d98518948329046e0831f1eb114662868518a00b55c448d460d8bb21832130c2611fcd400e15191609ff7111c1c495929fef17f4ad1426184c217f4ade4fe9852a2272672c29712030a4448049f19272183228cc5192ada24c2130c25b0bfa27c413082ab0a26105c67249f184b617f42868261055525c6143829313e1098631389708347068c1304fe7a8aa0a347f485131fcd3fa67f3851912d127ce117944a916344049d48b5689f727641448297150a070446343b185260a1c14a89f3038222c212dc3b109f6096c7f444fb8762096c27d4ff3aade24ca27dc4fb051a3fca27dc92f09f624ca7f9c96909f62592276c4ed12653fa628a8503192353cc5894c8f809201441e045018a0217f4648897d0a06323a280c5190a2614044dd425b84b6127c27884b49fcf255c28a8bda99b7107466d4fe395020a7c54c4173a39a05ca7eac961051a24aa1d8c25b05ce0ec27e8c095056e095a7e7c09504ad3eeeadb8a9499bf337c2038cd0815302a4604840117f121ee3f1812b025e21ea7dad48504a90ec62fe95bd04b50e9e1d883a700a53446025804f0295331e142828d15052846146940e84b72844313825a8e3708bc38d425b84b63ed44c58cc70a063eec2038d109f77096c7da8cc70a0617f47eb96388e371c6ca4f4cc784b63ed4ab68cc69f6b096c27a850f1f632594146892e9563104c558963899ab13d4287940308262642663cc310a06258a5aed1cd03912ac6281898e9317262c4d4498d9636349a4c5c5031a6503561e980d4909b06bc2a74747808e012c23d4579808e3f4226ec3d10ba90ea68aa847484b72d6c1728a1116b6096c1d486270197032c26e850f198e335226ec98b080e263226dc9ed28bd032e9e784010826032a1d4c5f909e20c1404c83a926de1a4c1e983eb2c5a0fb681681172b3d096e5ad85f9142213c45ae8ab10bfa06842bc8b5b060a096c2e982510d01096e5ad83050af2213455885f909e2137427283ed0bf217f4136825b25420f4c26d43ed87da136a26ec5790e8e13c426e8b5a8e8f2d6c2bc8179109a17e450885fd076e014c04d81232cf9)) (q (ReplayFast.packedGroup 6 0x510c7fd937097cb10a44708fd717fe30cc21485df01960f142ff8a978e9a23963868f032c311506214854111c310a460784071852425c34f48998c4e10a444c85419fae15045ff48998852303c3138429080e30a2214c8990852238417488e5152d2f1653d841315012a5e2ef80cb0bfe0a343a58f9f152e188416f9099272a52fc8a54a97851a17f416f92d891c3238447288990196177c2ff828d1f4a3f5c3a58f9f16162f14a5f8621161d2266214889905d22a5c16f8bdb98464bea54bc69f0852226454b80cb1cae188417485df0bfe31ec2ef85ff17b62f9416f905c97b70b7c5ed4c7b98022f9460248998196430444c4a9798f610a42fe864c91bf2a5c14a88de98f7032c47085df1fae189c63d4af98e1a4822561c49d0ac6538a214c5df0852032c2ff874b1f3e3e4c4728ac3051a4b7ca5f907a958723847c9842911ca3f5c56186212186177c06585ff0e963e7c14690c52a463e5c2ef80cb0bfe1d2c7cf874d0e422be498394bf1aa6084c9ca4af996422be419a91f3082e2c5c1098abaa18b24a4a5f9010a187177c06585ff0e963e7c14690999a6252fc56e4ac381963e4c21488e50c420a345614f97959652fc5634ac38bbe17fc3a58f9f0e9a1c349048ac3297e2c2a561c5df0bfe1d34386920929f123963138f92885310a47cb88e11f26032c97d8ac320b62394611c4171e35239610986270bbe17fc3a9871d11c910a67c98f9711c2177c34f80cb0bfa430421495bd0bfe18840658c2317ca301482ec41717bd308e6008bdb882e2f6a5f2c74b1f3e1d4c3199098975f440423283d320ba2aa69d49380885318842ef8627042617fc3a6874b15521c847cf8a9117e62fbc5f5905d23e652a41148be50852492a554c6270c421d343a9874b0e4218cc7cf905d1552308c5d790998aae4264a544baf9542307c5d78c3c9847308c62594b518814176a9191012022535482e50c19f261a7c06586210bbe189c7d28c39186a17fc859c5570ea64c543199099888e4e1a801c5571d713e5e7eb88e09f2723847eb80cb1cae17f414692d905ce177c2ff874d0e1a3e4c2099209198d3e4e2ef8fa52025395e4708fd70bfa505c06582e71cad2aa63a687211fae01fc5fe91f31551395e2ef8c7b9f4a395a5d7c49d07964f8a555c287171922264448a9695534f34600861f180923a6474841708162b32474caab08022aa2470cc7b11d223841778baf0bbe032c2ff874b1f3e400c20086271f2e2ba25d7ccdf175e0b8c7c94baf883a102c5704ba39746102c5d7505f999a102c62e48e991c2032c474828d29d62b8c2008ad2a007337c3138ad91f2f52fc3108ae699bf337c566840715a123a6470869f11d2425c8014ac3819653aa474c5df019617fc3a58f9f0e9a1bc47d288e9051a40545618cc698f70a3447048e991d2341420e8c6691d3102c63d9431191523867cb88e125f6100482548e591ca0a5484c8aa091c323a447090b31f2e032c1718f1b05d2177c2ff87530c6622ec310938520be42fe2ab91e8a1730f345e848e98c4e42ca470cf9711c1239644e88e90ada2392859cf9721660a54999930ea1672a642038a94a133247c2b68a9ca12f17f47f34f979f2e1a7434f4f978152177c0658f951f2e4d2a7f5c3d1296e4a3a7cbd1550e1a1bc490482dd05c62fa46128c0b1f2e306234fc69f21321a7c20d8feb1fae103c34f8b6d90be303a34fcb6d0d3e425a5b6c41b081e1a7c8598b6d0d3e570a5b6c69f08462db417187a296db032c34f840f083610848598b6d0c4242de146901f2cae29ca5b6cfd716d942ce59f8fd7167942a68469088a14f0a3414789d0a1372a5414989fa979f40bc4284857905e104c41a47df90ae102c421469f979e1a7c3ef4bcf8d3e106c97d84230d3e2f3c80182e31e35400e2ef80cb0bfe1d34386920920cd2f3e211869f179e0b8c7bc4bcf8d3e238606588998bbe3e9482d483385224eea415d3b911c11a7e2ef80cb105617fc3a58f9f106622645e7900316be20343108cd7103e0a8c966930722c2111c2a985631036205c2fb85230d3d400e146882a979f0a3455cc80d0826204a44cc5df019617fc3a58f9f0bfa22641468957102a41c4310881b2006207a4abc0cb1f4922662ef85ff0e9a1c341468813083a20241719209102920ce065882b1066226420d85df0bfe1d2c7cf828d0c422b7415191610c4e2b6244cc42108360a345684833905620cc1718fd7084617f41468ab8906720ac2078fd70bbe032c1468fa515c520ae44c88251132201c11485df019617f4415882f207a20fc20988352a4618844198841079640dc925874d10721d1424c8213106d20ae44c85df01962f3c313883d0bfe1d4c319895705d2188441688410aae47a4171882a979f20d420e882b05c6255e7d288369133108420d85df019617f44ab8bcf152640f441f8bf90bfe1d4c38e932d17f6084c31388990ada30025e7c9570842108c207909b05c63f5c5e7509ba136177c54c932d1849255e20d895b08460b944ab509b8c4e0b94155509990be20ea84bc821051a200a471d46b11c6296a468c8d114b51f7e83287dea12b0a3444d5093893e5062095c12b11ed4236147828d0fe942263fb8293100d28d61028a34a107081c4fd508181f241fe0e78df90399084e28f8212a0f718849c25079a5ae0732832c28d20c9) (q (ReplayFast.packedGroup 6 0x2626233839d21b60b9c81f494f96ae34aa1cec6210bfa119c25083b5027605041ce82ef05ce2516474828d2a8d248e1428a9090e747a496386b38aa657e21cec5fb01322bfc1ce46b1857208bc2fa86b318c21ac242ad0370e9a1d2c97992ff298e271a233c2ef08cd124e249840f08162152249cbdd10e5119e1738bda828f051c233849306f226aa468c2b90e351f7e054828f14611abe02886ae83471d7c0d14619979e213ca64886689db13b4203841d18dd13b62768c848a635a9412b44ed8816343a1dcc4d322890e863ef8423189d0d0e2fd949722990ac625085311f2e16042c18345035e154209dc2ef042604ec15882e70bfa2d42158c13b205e17f431382b106860e8480243438fde04ec81790db11c50ac609d90052116186209dc13b042509ce4d68393131104ee81788d121b604ec1dc85df076217f42ff905f056213b41438272856324cc49182b1125509ce4a782b1128d04ee10988d1205e18841dc85df076217f486d85ff02761d2c7cf82c3094244dc0da84a704ce297cac5894513e2154c2a583fb1f5609ca09dc3b111a240bc31081cd0352436c25083b90bbe17fc3a58f9f2b1627c42a9854b068604ea468c3b92051186681791510fdd054e143815287730bbc10988d11ff640bc82e83b90bfa436c1d0828705ce292a1d0c4a1039a06a486d913714be188413383a113be186483e8c6c91a3084c82e8ffb0762177c81785ff21160ee42fe913721b618a44688287051a2e341588b9491a323447cc832b253d422e81785fd0c42084c133913714be436c17383a09ff7084c2fe8ffb20bb17f482f82128773084c17783b88c6b3f5c57043b9a11617f4133913714be177c81783b1212e417420992d91532277c1dc8afd21b618d454050978bfa099c250913714be40bc84b90db0c4207341d089df065e31b4b198df90a96124cb2480f487430b0c1d08fe6a12f17f47fdc267226e297c7fd508b8bfa417e25083b4a0bb2b6455e8ad123ba0ac63a986330e9a1b541584c7182da33c2635c297052a2752570cae1083a51ba428cc7118d6103c428504f8c3e14c2823d675122140be10988a705664bfa570d47515c13b5e76b8f05030a3cba59bc0c70186044c05242b18e620ac41998b36873b0e7430c4c938826324a80fc4d107f6451259bc553228909ce6de8f051e9e3b5c5fc827287432cdc1d041eb83d6088a62ed58701f12f3e5e7902f083631721dac3b52b7931868e694ba90cf219c630841b10a90ee61dc8ffb843a31b27f3d5c71dad1cae086872a9f4b15cc8f595ef2c7a0fec2744f97ac0645140d7805106893e4e02394ce9e27128493b4db3991e4d8a6d4cec31b5206146d94ee9867e014a72bd6372662153a610cbf1188a0cd46104e4789321bd439295dd0a7d38ee2aa8e21866a4de25dec9610826256a413c16d1779054e41381528c270d04b1884430b9e184c6b748278842101c4134dcd85c614c243ecd09081e21f21d2c3a506b517ce1e985f29b0738ec6c14d79868a153a6a9d05f0802105c6354b2f982a1004602429b85362cbca034d2f8ae6128ca5141b1809a06c46d14cf3974e457c08f827e99db09f46d182c8970b0cfc1c34895970a2252634cfc52116152a057c0af18d235e25dfcdcd1d6a02d4723446588ca0fca5ddc0512735239e473934719e52cae25d84b91e250a6e5df8c2f05362de219dc04900961642153cbbb06760a9c5958b9091cf33ec4738cf699bb33e42ab8cfc99b733b467c4b37966e105c5dbcbb72b0a0a7c1518b2891b7413c46d4cd990f620e264ed0471a5d32661be854e9927106c44149d78aaa275a42dc34322150c5e66e831710b611246924c8d8796171a477d44d12f502be47780b5015e3882640c4a10d8d18661a2861898d357b46c24c659dd23c640c38dcc94bf58f423096028d13155c3444a419482297a62dc0b31cc512f662d84bb097a3d7a62dcf0709723c42611c0030a992ebe7e184d122892c667608e07037a3be211dcf511ce608ec786472d98ca1cb458c8c849483324c5d7431994820c625fcd25724a12f9617483ba863337147b583191eb92ebe9a68c9c969301b41e0458d83da163259fcf5f1e2212f47b94aa9889a1ae2531ca6318d2316c1fe8c7e94c7298c98d83ff1a11298e9788cd894bf323464c48d199022342482c5fb11c3026457f48d199b63172445c209120921ae68c840f1115215e211840b10d51a7e6f094228853215c210841b17f1084e2148b4908522344611869f0852084c16f8aa8842710a461188e114c6188434f8a5f04262aa63d1841717c92996232910107a62aa252fc4291aa6238453180cb28f217fc3a68721175e2cfc1468a6f14be29aca5a8a64967f2cfca294bafa202548c5d7833320220a34a364d538c4e238259fcb3b066a2d02531c69f08522cfc1468a630802298259fcb3d08022cfa611c0cb0852308c4704ce5969e31ee1468a729847407c31090b72cae2d3a5f2d5c316791a7e34f842911c223442fe8fd71fcd234650d88d091c323842148be5051a33925f2c8e11fae10a41468a63080e299a470c4291686104c59e8fd7080e2cfa44cc70d0dd2150625483d98b820f62214c54108524bca2a0c5410852217a2a0c4290a82238434f8621188e3f5c5ff88991886177c0658be50bfe1d4c3a586331f3e105c5ec82131876) (ReplayFast.packedGroup 6 0x28d651a908318212e66028907c971b3b9c6e581871e2d2d6e399862515fe03e25abc577009a3eca056cd7316ae02b405c8d7f031a35f25abc0ad017236125a8d63d2552071a58ad5bf04fd2bfeac088ce836306c406e8cb695a336a47664a35841628d255cce271b1e02ac72a4ab7801a004c6df4a5f86e20dbc7ad486390c60e3c1c88a4690c7218c50e498186f216421b6cf0706da3c324bec25b0589076e00881da92df11d42c48a410e5a3dc2487c90f040a3f72487c90f041226ca3f4c7f30fd208243f648ef930225f4477896e83b705540ed85928003000473d80011bfa388a52ed1cd2b5609f22bac5e10ae9292e2508c2294930e9c1ad4a318a5652f2507c55b1aad27064da852d1da5215610e89c10a663b4a34bc0d70506215434b417582ea0fe24f8c15f02ba272a4efc623039e27760e68df9018d26ae9c189d8922b082c10289dc92270f140af8912856326ac1588914935705740b0893292270f140b08912931305f412b47fd8ffa1fa40af87f48e7713cc39d91b28ab315646eb4975a03a375a4a8d3f71605253e61f828d16292516ae48c0291eb31241468b1e90fb08bc15c91348ffb0584a77457d867e21321dac5f5076915362ec93b6898f129c8314423941e153218cd345078902567e8809504ae55f406242bf857e3f3a165c7190ec2131a09dc213084604ec1659289042e16c430f887d0ba21eca165c13b084615f41098423027617f40e785b51b560d6c1a0833f04ce0b84969831906163f24165413b8846189c17082eb0275108e81790810ffa40bc47a869d05ba108a163d16f05260b1a3fec7fd05c240fa3fed02f0d3a23d2211c4a70556108c2058fd72a9a1ff249fcc6d205123d62fe84a714ba40bc84088f4885310a414688c291632d6c5cc46138c2622c247ac5fd04ce129c4648fd705ba0aac2998ae1083a50bc77048e991d223c62098ba111e22f12474d323263e2f12470c0a9051a337a464d3c508265232458c8c90b9e22c2309c0d70c25237e6499488917b128c50788bc91930d04a9f48c39572106c2108ad0917b15342a596171dd122c61a08d6f2cc2035c06c8e4291473ddc2628f188d9f06acaf29135050216c436745af86820f4c34b9143023a0d6c2d7893f074d21f60d58cec90db111c6ed485586664faa427c4a30afe599c182963d260520ae2a995fe8d6735c435991f4802b0d040108e710b9e00523fcc1ab2bfe160c67646b1a2d623d4385468782da2c1a28ac51512a11a16342803720ce00dc82d868591761ac414682910d0a22fc343840710651a1e310840125f6189c9aa88c925e612649c285571146455446046858d620a3414888c90ff24bfc117803710fa21b44198687079e483441594390d0a4c6434984a490574e141ee828d0522232497f822f04b6215425b884e8d634bfc45386b120960acc4588407105522c683d840125f6189c9aa92f30932155c451915511bd228e22a94dc90fb3c6c20b8fd725f51ac697f88a70ff221b4415841325f60f3c159887d270a50e420e8f1b0d0a1ac498c869290fb4bcc12d965690db4bfc45387f904b60acc31092f32cae4e12430c74917bd213e46188bf118e10843d287dc8ff7156c2f847f98426229c97f9289035607f494089c72cce59a411093850aa64d542ec95f08fb7113c973949a89c7138c1984687882622f2331cb0508262b72263d37107c2131a30cccd72aa117c627c86868bd3148c69745a987ba17a200ace99002a38ba0b5cf8d02d511ae0af953088cf177c5b5443790fa101c210886c877356ec23e43b18ab647a2163c2c70a0e2182163c90f0a2a293a158c15f13b906a6521814782ba057ca8d413b8bfa5022045c7db052e228a01bc2ef01160ac42fe8467027641e44ef849f276618842bf96650cc647ec9758037039e41f41a2403787a611bc0e785f1088237e401b413b88ce0ac483c846701160ac44ef849f096a04ec1d885fd0c3211ac0e6901f03520b1c1368867190634ac0a38345228a154c2699315058a111c14c91f8858f0264ae283f50ba610dc1dc82c688d74ecc4ef8619093e12d42fc85fd07a616a4641910122c62d5c57f87fb12ea441c0d4846a8c3323a41438ba308022e922d4c5fd11c218a2235c0f921c2073a233c08b093e0ac44ef813b27660ec42fe822f230a0acc0e681cf034e07f46fc8223008e119ca1c862108d6482c975446b81f20372233c04b2bae18642fc80c7017e02641268a48876b0ae455b42b185de0ac404589df207d0ac615888a70fde1a740e0439d8c42361a158c8a70276022c2fc93b3076217f489b89df073a2ebc1da82b119a24bac6a995472a9617640a08209247a1a8c2a98eea856344dc789822f05610ed64ef9137175e17e424f857f1dd608bc7c69276873b022c4ef913702764ecc2fe9409013217e43108aff203e4dbcafa846b2c5231e40298145017d022e173808a858f02641fa82c7293d022e233839d0b520ed4045813b20f250dc0e78df901f116a630f808a873b0ed41ce8d86876b022c2fe904f226d022e2fe808b073b188417782e7128a0ed409d839d08ce22c469543b5876a17f4313846701ee07340e780f918ba034c0d390e0876b189c1ce8467076203e40a0884f207a2f3c433942d0ff10e7625091370bfa0ed46e685fd08ce0e7409d898905ce1284634894f0b51)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x199c31b86390c7e1c24321862d1d82428c0e1812918da083a1b8d64307ba0ca40378efd03b23694703802300da3a6c05d83712192398c4d9836b1e120d647d59649084e39fc85d8e30936703fc02a8c6d010d0dc66d2806d1d3602ec1ee806f1dfa07640068e07004601540238f0d09060dc40818ff928760384072842701ba39fa4d8d1f7071218aa4d4c5891ee5269e2b493251905263e06b81ab131d269612d875c9343184c0e04577822e15da440c1212b710aa610e8ed284d30aa41348d92825704ac4404437886e33624cfc323213d267607c907f0c9b188c3264999ab6607224c7c8c5257d261e9b980f89307069c0e54977a26a06ac2e88c228dd71794225955887b312bc37583d892e726a44ce83fd080a263c1728976921f178c2ab943c91df017c7fc473da15e0fd2358c5e70bc22e22356ca9b09e62a822e5c40307fa204a2c6c42708e915c62fe863525b11466091919089cb17aca244431879a115487c434b8bca08f43568fda84d32e642c641f18ac61ac20f5c0cb2609071e06594c8836354ec0f540a5814a3e1497f40a58c4a09a4311963f079e0f442e985cb014a098c30e86050d06277c0d881c705d60eec5fc9491190d071e10e84750e5a3cdc76f8573098d06c60e081b0814b09a431283cf07a2174c2e7861d014a071c4878b150192044406e80e10ae20bac1a58bbb00a2188c5cc81f08697173c2e583030a4a13920f8c2690c4658fc1e885cb0696189405383cf0b9e0f1c0bd85192a020eec0da847503e223bc39e8c57086123be23a872d1b6e1d6470741f188ea07c43968969130623bc4b94983971a0b345e58a8f13e22f424b4d493155d07c639e81f112d2082c7ea49699a8634a44b48cb08e87342c105899a83e31cf41dd8475080a07c43a1820b195634044f88ae88e87267c4c189992b1e3e2a39ec743080a2f8c603873d15291d0e5f38c2912d2305a28cc3bb08ea1464a6d8431202a261c3a184051849261e4db8987136226cc4d4944d13491d0e10584051a6d15c69c587432c2e15c2487c1c7014a189430e83cf0ba6173c0e08d111f361d0c7e68cec838f029430e85cf0f660bac0e383d10b9e14949ac83fb2221071e31286230776071ca6c44c7921e269a0e3c3cf07a228bc10e84750862071c81444319e860c8c6db41c7946a071c4318dd503223bca0e3c207040a101461540a5ac7e187405282e505d6188c1e885d3078e536c6c494d9038e2c543fc8aa7155a03245ed83c4838f188c1e885d3078e3624a6c828d162a1fe45e58bd117b203245ed40a585d609a418983cf287e1894311963f0c3a0f442e783bb0e6613c482a84c7014a10140e3956b0b0616049c588a6838f154caea95d7029607040e3819f14024052052c3132c7e0f3ca1f86230c4a0eec39990550aa618741e885d313421fe458a81c70192067c0528519195e349c2188d34814b58fc31283cf062650fc31183bb13421ccc82a81c7033e18742e987f909e2154c05294ff1a11268652184c6814b188c312831307760f3ca1f85530c3a5754aeb80a502960704399905509e2134c0e3819f134253fc4d64a01a9fe0f140af899e898f366c19183151b3109a61348625029109a613485210ba6131c5cc8df921ca09f47c244c784d2149426383cf06121894ac044c7879e58fc13483d1078e073c26349f1851a1cf24b4c3351c8e3e8a39ec73d02be25b44b3900312d11cf625893ef0e16467462344c78a421494a6c861d09e21cf426349a7986a258c1038a00898f3f4c81493fd28b603dc26380c909621c2c37789a7040e28d4a5789fc934f365418e8ecc8e7b4234146840d28c90ebe51f8205134d09a6b1f84b7079e0f44312958102923ef430e86231f0a03dc06980c90aee09a494489f10aa60bac1a282e506122d6c396873d0ae6322c63983af18cd1cf677a8eed1b3a3bc439e8ed093e30f442e7935922220bac1fd4269839e0702121c24304d126ee0d590d89203573c54748f7a12a22720c6c18d032e063c77f418d9b6206346d3487b83aa061492f47e38bf637c225dc599097606344dd4747898e5a0c54d815b140113761fc83f507a61d1a21bc0a70fc621ec0968c26825723dc096812b185504de09284f10196096c09b915502760a72092d15509ba10dc313821312023e1430f8fd708ea049412a81cf2bc6050c2dc8387060627c43888753206e13b221bc4dd086d27c62588903a41220061e2828d02be259a21bc61f1fae189c5ac9657086d15ce4f8890289bb128c2b985f91f0a08bc26e8c3f05c2200261fcf85094615cc31394230c6a2bbe1468f948ae7128c2b995ef23d658f409d915507f604dc27748018a460a742fc8fa48a33200428c8d1885a72bbc16982cd1d692bbe75282cf1e8128be5778293145d2f768a385d10041122e1a0966109160d6a5edc4991f4614e437986f50e1e1b64254859727ad2f3e285862a978b13e424b84ca975f187c1e04ba587e245ea568c27701bd200628c8c9c8fef2b4440087f6934326845d28baf030a36a41f28d7c975f36641f28d7a974b3b0c0c8818b1cb52e8eac0833b263a164249dc04d127520061058205100128a6514820b040e27e2514ca29040a3002411c88310460a8c41a4ad1840e081441e49a195a20f9472e8d911afd24ee0238222927324e449d4909946a24244ae82091341) (ReplayFast.packedGroup 6 0x28240164007800e01bc785804b069e0d441a28f08801f0104786804900d6381c77e8e31001e19b400e81b50376010c77c8e7f021206bc07480752169007600786450096381c6d2800700de3c2c02a8b1d005e3c241a78344801f38c47038da5136618ec05c87bc800f010400e85d3084e110400e800701c22d4c782804701b609ec77c80411e1a043c0378f0b06c601540078efd00d63a6c6d2800d016a5ac2007c01d000e038402380db04f63be40138b531e0a07840208f0d021e07f46d2806f1e1601047868363136631b49b0400780de3c2c0208f0d0902016c74d806b1c0e0104786809f007e003c4f88f07000e3c2204fc05500de3c2c4d980411e1a0d8c703805b1d3636940358efd013e007422d83dd01ca398c5158f0503ae03aa04fc6fd0df61bfc31d86430dc635640158207073d016e0378f0b00823c341b1801d00aa011c2428103013e3c1402d8e6301ca116c3818679016204d2072c04107c63c3204fc0411e1a381c04f96071b49027e0208f0d020601bc785848500460d8c4d980550ce219e40a786e708be3edc1cc86070c1216541a88f112bae3c242a381e1001e1c240098f0680b7040c515824f07ba027422d80a70e0619e409a40419b4a016c74d806f1e16027c0208e6301fe121c072863d0cee42b40c1ce0701da38c2063c4911cfd010602d8041018e5a9204fc05b0082011c053809f0ad5016e02080471b4a016c025804923623bf47038da5136601bc7858183069e0d4478496491cfe07143ac80e91c61060e4d9834680b7029c04f8c5a808700742e885cd0ba601240da81bb037d01061ee806f1e16016c021804106ca0d841af8f111e0e3c24a4883f11cc6369462d8f0f003a17442e685d3136601bc7858055009601246d281831d3646c47038efd1b1616745ea924300ee06d40dd8e7f037f374c77c41839b4a01bc785848701ca18dc31e865d0cee1a6c8568d631cfd03966d289b30f7a381a02dcda5037e016c00e8da501ca060c731824f21fd060e0378f0b01ca3a6c243805501fe193c0728e9b07ba0074423869b0472463473f40e587ba00744d980470092381c3de86370d8619740728e630d3639fc13b8ad108de4ca2072c3dd003a17444d9804b049e0fc48738f07028a04fcb0682c12a7641cc7848275253e060a02dc3dd136601bc785804b00923c1470380e51d3646c46d28efd03ae03ac083810b1cfe398c1f88f07037e1ef431b86c32c1a3c24b24834f00b503ae6d2802313660154636906a81cb3c146d281011c0e008c1ee801d136601bc7858055001a121c05d80e50cce18dc31e865d0e1219dc0f082a10d7a42b48dc8e7f01c2398c13d910681cb121c05d90250ccd007670380eb0096007402480e51d3646c477e8da5136607fc1a3d1d1038b070c76040eb8096007402480e51d3646c477e8da5136601bc785834f06a23c24b248e7f03fe0714075875883ff36940dfc0b91c6103966d2801d136601bc78584870cce02ec31c863d0c8619dc35e8e7f01ca0d3c1a881be81cb49a4718405b9dfa3b04072904d00b5074e73f81bfac923c2200ec06f1e163c34240801c81df1204786401d9e1a00747838e0701de3a6c035800713e23c22003cda500d6001c0378f0b06c626cc4ef806b1dfa01bc785804b069e06fc77c83470a6a07fc0e9869483ff460476040ef81de36920dfc34f16fd03be003806f1e160d8c4d98055016a19143708399069e0d447848b7f1df206fc077802a816b26cc31d8666800f01bc78583631366015478881ff1dfa01ac74d8da5000e3c241a880b50731001e78881ff1dfa36940358e9b002626cc0378f0b000e10f47db80b5816a1b8221ec1ff1dfa01ac74d81031b4a01bc7858363136601540258561016a1b8437e839908be0d3c1d6c427068902d64d9863b0f7a02d471840079b4a3a6c011806f1e1626cc00386370ccd07fe0378f0b136607f464b86e103a718ec072cda518da115a00ece071e1a1b74784806f1e160d8c07286450c9218ec373801d1dfa01ac5008da481cb3c341d68da50dba3c240378f0b06c6074c77e806b01c9074e4d981d903a600747888ef90dc22dfc31d834f1ab207fc96540e58dba3c2401f806f1e160d8c4d980551d36280431b863d0c82053c33b86e707320e7c1a783fb084e116c22f83dd0ac258dc78884d9087a581c0728e7e94033a6c4d986668dbb01bc785836313661b7437086df0c76190c5008efd00d63a6c3338da4940301bc7858e0706a2016c76046dd936601bc78580550cab0e642f9c3511c0d0eb60078e06803b26cc0378f0b00aa0e641a783fb136601bc7858055073e325cb4b85951e223c3c26885432c6e17cc19d400f80de3c2c786836313660154011801d1cc6003c08687090caa1b743818399069e0d4478483fb084e0f8c22d401d80de3c2c7868363136601540258049075a3a6c8108da51dfa31b400e86410dce325cb4b8f1129223c3a4f8cda500de3c2c1b189b306a2277e636909e875b008c0378f0b1e1a0eb44ef8006875b26cc02a8637075a36924efc00d1b4926ce037820f9e1604a61918da480df01546d281291e22083c037801b06e30c9c18e8f0f29223c1a037c6390c8601b474d8e0700de3bf4718926f1d81083e6d2806d01763a6a094c06f1dfa07646d2800d1c0e008c0368e9b00aa0dc4783836f063a)) (q (ReplayFast.packedGroup 6 0x3a6c00c8f0903fe0d7c031832500361904373800f1cc6044c86480ef01b5003e0ff8da51e1e0c947188063003618dc32e863b071200740048e9b000e02145b2869b021a39fc78683812b524c44061800e803b007478380191e1207fc6d280411c0d00760048e9b0056044c003801d02963c1c1f08f0d00123a6c00c8f0906ce11fc2468f0b062a369401ac0191e1207fc03180e4803b0f740048e9b00563c1c1f08f0d2d4a050478383e11e1a369418e80e107ba002474d802b022607fc0038e07003a02c41bb95b9069e2eba019c0071f7e00648bc91ee8057398c78380191e1238c40ff8da500b600cc015960c8067369418e8f0680571b243668fc70c8200cc5b24009813e00240818e3103fe060c0158e6300ae577c8058fc70cea18f402c81d1006a04cc6d28ab504023bf42dc936280b300240158e6300ae38c403980191e120da4081802903fe402402f8da480af0f741f480568057060c6d2802b1cfe046402f800d00323c240048369020600a40ff80070906042403388ee8057369402f8e31001a060c00c8f0900120da4081802903fe10ac631876b200219a432380450ce2074409982011dfa4f2c0da802b1c0d015eb218f06801300647848e311e1a00241b3835f06d63c1c7858f1100ae369433386370cba0ca48648e6300de577a004c0591e22002402bc3711b49002602c8f11016a3c146d286670c7218f432186771c0e040471881ff01da015c88a81af036a002477e4059816a3c1408080191e1200a40f28e0700b2033c6d2800d018d033e7188e0701da016405a8f0503ca040478680191e1200a41898da5001a0c7480b8f070eb6432473140c79f42199a05acda51e1a048c003809f06ee464477c80191e1200a471881ff00be02d418e83711e0e3c44b21960b03be0f744a18e62816b017c7188f0d0246001c04f83772322199c31c86431c0e03b458c802a813f381c02bce3101da0072021c0070b3a165c77e84631e2100b6213834c801f01347858da500c60034003802d1e0a042c021800f210e5ac477c40439e1e3c2c0ff8efd1b161674ae887f2805b3c3c78581ff03f2439478885bb1b16165c3f940199c0e38c400c8e9b01da00b400e8f0d008649ac73f404380323a6c71880ed003a01d407e81bb0ce63eac3358dea803338c40ff8da500ae3c1c18e87bd003239fc07480b501d6007200cc33300323c3421d8fab0085015e19980191e1a045c6d280571cfe10ec04f801d01c2037204fc43b091a11dc061881880af38c407480cf037d010e71880f1003900b619980199b4a015c7848da5001a07fc00c8f0b064612041b1801b1e7218dc31e86ed005a053c361836309023c240ff837b06fe3c1c78883e10b2e359c261855b1bda10942af85ff08b20b645b98630805b006478584811b4a0c8c1b181ff003619043738399069e18f43768f390b2a0d14213915500860bc40168f07006e0f8421240439b4a3c2c1918e3103fe006c31b865d0eea398c02186410dce053c361848106c63ce404f8f0706620f842788ded05fa116c22c82db021e15d204fc0db013d010e71881130232031c74d4019888e38c46d281ff000e0dcc00c8359077a0f04189801b0c6e1b0c32e87751cc63f2c360832f1e0e0db478783e100860bf407d811f097a192c782854703c100661ac8e311b4a07fc09480190c6e19740a787751cc611fc6d28fab1f96455409a83b3020e59fc25082f0826b3eac213844703fe001c3aa851d1e1e0ca4783836d07c2288c22d8f11021e42c47824129800e04a43aa8d968253041c6cb410983fe0dcc1ba8f091e0e0c741f0908f0035041e6d28ec103fe16542db85ab1dfa31b478881d91ffe18fc316867f1c0d007600e81071b4a07fc1078758820f06d40038107043e2c62016c34f1b120bc47e1839307ba00dc212401d8b2a3c2c0168f0906a20d7c094801c805b165478581ff005a3c342408363026900b608480cf1e16070c74d8487005a36920e1c109019e36940dfc1ff0f7a02c41a783fb2c92109c05a8e7e82131654785805d03fe3c1c18a8361003a0d3c1a88f0902123a6c0df96492c5239fc2138da5016a48c20dfcf0b1e0e0d842ca81ff1e1a120409acf391b4904261b08315003a0d44784834f00ba07fc24388450dc619dc09a86bd020639fcb248f0c820f369476081ff1dfa31b48c940cf86263f147e18007019e04a4785851d27663f5c17840cf86b2083a05ace3101d201d431b86390cd2190c0678e3101d2001c08481071e1a3c141be920321ca02d20ddce3101c6369471880fd09aa3c2c0dd96071e1a582c7d58f07084e0c7424841bb81fa38c403a8e631b4a017c3ad866d01d6033a0d7c065212103ae2138faa81cb006c32086e70ca9036e003839f2d2e165c77e831b1e2100b602b81ff0f7a00b431e8f0d0cee379205acef90d323bf2058c7bd00ae43a2033c1d100a500b603381ff0f7a18e431e86430cee00b48cb86bd069e074a04fc32b1e1d01be1ee83e306120e04786405b95ae398a021c5950a6a3c1c00380530436074478884bd06de504a01fcec103fe369401f85b71dfa31b40e19046807f36947878d97007d010618e908f0f7900fe19380cb12fd00be3118d88803b017474b802c801f0d941b18f112a923c32003ce071c6201bc78580411e1a003c74d848506c626cc02a80ed000e) (q (ReplayFast.packedGroup 6 0x204c1c9881d0a0e201c10d8201104a57fc846421b8aa615fc1e284991c41083e30e881d0403188410988131186516434f882483ff207406dc5d901d5033e40e8807019e4a0440b40cf8356207411096691036154c28380da816b033c05a881a819f1fac40a850b100e082c06783c50aae1684074caf90e6d033e3f588150a16201c1058595019e28842d088130aa6189407440cf8e6e1cd43868f9f211a06ac0678537095102d605a880901ca20541a78417101a04dc34240b58a4602d407241e18be2459c92241c5838a0b8c40441df85c6230a0e9d1d7078907160e987530c6607120e9c513062615c43109037103d071640583910a26169c047880683870ba430c41bf933a02c20ddc2df101506be2b18ac32c424c1a0c4c1891ad506a67028e09030e35b20d2cf231dbd067679d8ee30322371a0c9d2dd0fb9060e8348dbc82c312f457940198c4e00644d088a682b3061c6ef414f93d2246c47f8161128103664ed89b714a2056c587403f8ffa00fa00cc0d9067a053c21d83410c46073c2d88217028616d409195bb08e248a414084e704ce58f410996370032001a0a7c01504aa036606c835b2b6a260c1d3414781ae155c2279537033e0ccc09ace59050504ce23691aa825329bc0b68932821b03bc5dc410985be00da078c0f128b64d54083c99d006d03c60778ad91a722c2c0838d8901e22c4c9d88b0b19aa041c6c480f11626125c908410781de105c56c40f181de2b64078841b103503c618285f701e22c040838af507a61192083c5fd161603c45808cd5060a00d4550810714de2e1c10986210bfe2c843a6874b05461c347cf84a9202206ac29b410781de2b649b795c5088e11a42e98b21206e1d74a86829f151103c655880ef9fae0b94aab40eb92ae0f12074d5ff00690396311881c819f0a6415180ce81b7207416295530532033e14f88032bd2201205ac0b5078a4ecc40a80cb0c3e595c40f40c78c3e207a05ac5fd04da1fac40393b3102a143c77087fd044223ca058d08d100d027e8a98285100a184c832408f84161faa046d5fd0d95003e00789be810f371c0c58f3a80df57ac6e34067853e25f202cc555041627da02bc32b061900d610e945b00ae0164149805b1d9609b410e805728b60164a4780351fa60a4c02d885506263b4c81880a7235a4a5ca74832b0bba0d947668d9505fa018c886405b8412081c48f405980ae516ca478035043a40a402d806700b23b2c4e088551da6099c037828d13aa101c2a287a513a101be4ff88a5080e3f5c4fd4059841627fc20380591149019e02d948f28b6015c814821d04da3b2c10587f7084227fa02dd48f00ae40a410e805b00ce09b47658a2908361fda033c05728b63f4ca478067051a18849848a0a80cf016ca47803528b63f4c02b9029206208744e489d9139e2454765885504ce188420089e113a24104a2283050132059c2a991c12a89016ea47945b1fa6015c814805b13922454172885480b70a343108fd70a9a46b202ccfd71469015ea2d874700ae082c814405780b2516c7e9948f006a016c021902900ae35742ef85d913d2276c3f7869f0c4206a202bc389291e00d4a2d8fd300b2016c814815d0086019c521862113b640dca2294c90ab61d4c2a9891314221a34251954502ce067402b94a5064615ca02bca430e8e3f4ca2d8035291e087402b853280cf3f4c814815d291e516c02d8397072615cc4e682dd028d016e146874680b31d1c146902900b6016202bc4d700ad016e7e9815d291e100417289ce80b3523c7e9840b0ae5015e47e820b00ae35742ec862113b5015e47e838900ae40bc4e296550e963e7c02c95930c42111c96689da80af23f43bd877d00ae01663fe840f083653f402140578bf2056410584b70626029c31089db206e5114a64874d0ea6154c1b2856112261c3434684a309520a14277849b02ce0674031801b0c6e1a443618709034a0be41528f251e6237fc79e4043924e05744e8403f8ffe20540ad87f0806b0b1ca4740198032253a019c033006a37640c88ef6806b065c0c98da080673d246dd81951da900ae5848d46803b176c3584019ac362cfa007c55b0aae26e2004c99718e22daa003c0191e12007400383291e1617cc0ff8da5000e0c4c00e83291e16018c00d86410dce0064784835f06563c3c0048e9b07320e6c2408f0d022e010a003cda5003a002474d81ff000e0f74b218309287e3c2c028835d07023c4478684811e7216542cd8fb31df9001e0038f0b00323c2400e800f29223c441b58da5064600ac7868481006900ae0038f0b1b4a0c8c0158033003a006478481ff07e2030c2f988428067001c7858da506462172015c00700320d6a003c00f003a001c1ba802b020e0efa015c007003a381c23c83750032003ca4880091d360d3c888825f0a4200fa007cda5003a3c3c0078f0b08f200ac7318e07064e38c40398da5003207fc00387bd0c6e1974046808f0d3659ac08682391cfe3c147868fbf21ae00cc6c5911112f500ae00e84792c860dd47878da500123a6c00c8f09005207fc003811321920c9c84e8f0d2c5607441b4802b1e0a043c02b82451dfa362c030808680af3c14786801d1f923c44a3f861b0c12128c0058213193d00ae00e837500123a6c00c80072162480c872947f23de362c251897a801f3c3c6d2801d0012) (ReplayFast.packedGroup 6 0x105462c40438342010c57141a182be0682106c30d0e65066e11485e70d561c5c9f1824109960f1c04282f282ef05b411485e7092e057c8ec870b0e2a1aac38b868f0d5208f412084c9178a06640cd8891021607942ae820d015605da0dcc1b907e910ee14a8924884b13cc27b8d88881f0a7c59a408f881e18840478425081e1164205845708761a749c2445785ca536221dc4250386023c212840f08760f6c31391550ba6032c2ee85ff08ae0f141468c1d1735115e06585dd0bfe255c22b8b9702d234b221dc43b120d116621e85d916da11644ab901488b3070c212443dab2e305221dc40f0c424bcc20780cb270a40ec3139354884b109421d843d052a0a3446e443d884a10ec45f8291152910ee20092fb084b1094207808f0c4e032c21d83c515ce115c078443b884a103c313808f019610f421d828d199d10f6146902a8877115c1468b2e884b1884207c0b511c106860ad8a3282a7536c20e8424816b06840a982e3016906865778ae082a7054c644841d05ca21720a9c4070bba019c1468957185102d666384072029023e22c808f02a6116c05a84590196068417482e3087a124c21d83a1206e469485f41bfa8ca0a4ca8741a1811e116c43581a104260b6480a8b97081e06fa22dc08f08b218840a9c1c310f1023e04780b5878a0a3441d840f181d023e05a84990342032cb2b808f15da0a3422d408f881e177404788770bfe3e9c1e68f00816b188422f945d0bfa084c05a815288bf032cb2b8b5888b721042078c1488b356245af41a1a2aa17f40d086210c5e116c0658459206e1d2c7cf85d90bfa53248b082cd107d116e8aa954e88b3189c44a4457a16640da21ed5ad081e217221dc62710a11096a0e94da87d3336c6708cee8783141c4a743bf840e082c50243bd83223b621dad24d1b810ec61058205148d0e9ea55890c873f0a34033439989422664525413581ae04d21bdd3491a790dc661b8b0c84d7092c135436f84b617fa1b6c20b1441016627f805886d71c5c5e243698162057c07243658416071a1afcc0112b6142c81b874d0e961c343788f9f15264c8497d91d9131e12542e086b317ed0d1e20f841901cd039607280b0868b0a144a44341852a247a0ffc62503fd06ee0dd8fb4838f14d40e3432589fa377218dc48b0c250bf60788b1e85b7125c7f742d984b640da165c28d12c10b1e5d0806685830a3461342a5893a476a10dc6330db21c44254849510e507860f0821a85432ddcaf4429ba97e4c1c06dc82b0789019e0338a99278a42044194067a78a019c57e80db044235820e9c4a30a35036e06d862325b2188c0e9907115f5074e3118b0300ce2bf454c81371065036e1738afb0c3e2c1431180db1605019e03381d3160624ac27f86231601074e281892a80cf12dc54c829b160a074c58194830e963e7c0338a67260e4b342a9844705420a1410742a1a78a084c0d58a872bca1ecc57d8bbb0b9e40bc09d913f1af1019e25b81d305362c0ca41874d0e422c1454c8067078a358415993c480cf12742b1853b00ce0b140cf9171041d074e14d8b05096e2a643118b01054a4974abc931314ce083c150822f078a512c3908737059a074a152c7650c66188c580829b160a2a649e2897515f60a9455783b11582267499742a58c462c044ba82e715f50a869e282992bd23f8a14dc29b0c3e2c0214dc61d1606358414d8afb0bb62a649e2892b0416379c35183c50aa62a1a14dc61d25022c0a13ac61d1351097e10b898284ab295c4e1424f840e08244b640af815e092c5df42498fee1fa2122cb77204d087e12086ab0e15086e6eb870d0e6e1c2c7cf855b262616b49b8925d2c3e1682107ca81051a2e520ffc61d0535074ea7885a0838b2bdc57581d31591070e1748036837f08bc0b48874837700647e040e5851a1fb2067c28d106d031e14680b0816b09b41da40b18162201c05a881d011e20540df9064816b187404f40b1813e02c40638814816302c4072881a8163027c058809f0c420714461409f813e207405a81bb013f027c7eb809f01ca206c067862510260e5c1c9880905ba202a067c09f019e205417181fe819f039440d881f019e16b440b40cf819e14940ff40cf81ca206c3f5850b103e203c2f1809f0c4a590465e85532ab20f14251935922220b947e140b5811e205404f80e5038a206a04fc0cf102a023c40e8625019e205404f880b01ca206c40f8813072616b440b80b51049033e1738619019e289a04fc09f03862d7c40e41c3841e027e072881b103e06ec2f6821b03860b7c40a87eb0c4a204c4038825013e204422586b9102e0c1429286f9094613ac1328249051e57a43fa41c38fd6086c072881b05ce205428581c284373af40dd41c3903e039440d89b1078906ee1a7881d011e20540dd81c2841f189410741df8c4656f2072c1df1012039420e86271025077e311881d011e205431381de841f20342e5880e8403125c2798dd70e1a0b2a0ffc62528c6204a067c6251039031e04780b18c3a2072047c5fd011e07fc107881e811f02c4047881b018e17f4067408f8402207c04780b110fa2092047c5fd042604ec047880a840317f4100408f811e207c100c0b1019f033c412408f903a141c4038201102e18842ed88130726023c6ae4201903a201c1008811104a419484680d72872263c10942018c42)))) (q (q (ReplayFast.packedGroup 6 0xa401392c50fad00e6018878f0916009c3e88c770c3e1f4a018c0050e9a139c01884eb0916084c01e80932872122c2738213045e46141e386f1004a00a401c8447087210d427740398916084c39086f126f6154c0d180d705de00e20d1d0850f21024e24f848b09ce084c2fa85fd0052024c97681b326ea188402681e728564c0c30d826d28ee15742378cb48127122c2fe826d0046009c705403d8916084c2fe8023004e0ae415e803d230a06cc1218e0a807b122c10982b90126157c1e9803c8127070c245403d811e122a018c48b0062023a01dc53709cd00e6273828d0a7900c6310848b042600ec7eb848b09ce17f4ad040058916139c10985fd06de176c047878f0c4200c4002822f007200ec01e90932b4100f6273848b1d7e10743e5403b89160b9c3d287cb08261f1201cc48b00720b9c210403998aa424c42540318bfa4c942b489a705de212a002c48b04260dbc2ed85dd0bfa00c4002803d007200ec01280270ac2068c049834d03723a14743824d04da0bfc72780a7249106e624581b9011d0d3624580cb0052009c65a966d1e55024e2458213011e0dbc2ed85dd047200a401387690ebe06e465a8e6701263bea0d1c48b04260dbc2ed878f0bea00940148027009a014415e817903460d3474445618916084c2fa92ed0ac206cc02682bd03451586976848b04260dbc2ed878f011e15843308b11196a498c9d245618916084c1b785db0f1e023c2ee8239006200f401c803b004a00a402882bd03ce161c893834d1cfa3a2c7408093030a394447c83f11d2506e63af81b888431db421087ca8abf1bc401280290a7a1584143855e8ac31bc43cf82870a79157e89487a08a7b0094014853c873306ac1cc453d8f1244a43c544e78f0e4acc273856a8a67122c0148027225a0b62273c5610a661edc2458029004e15c43a6874b0e423e7c2b987bb0a7a1ed427395e9053225f4989855e8ae715c43a687210de21584012802909ce21f47c687b50f5644bc89487b105de1e9a2b8c48b0ac2096c16c85ff0f7617743d486211fae1eb420987a68ac31e1c959848b042615843d88571052a1dc22b8d0db25691586245879b0bbe084c29987b7004a00a481785070bfe1d3437884e7131e1eac89484330f4e0f347eb87a88a67189c3d685330916104c0478fd70f4d14ce3d685610ee2122c29987b101a212343bf8787050e1e74117861f131e44d43dd87ab0532112c4d245338f0e15843b882870f3a436c959448b8a66122c2b5c7710ac30a543c3448b8a660a34245455f90561e3a299c5330f2e14cc14687b88abb3d3475582d11e65151e03e80e68a67146c2998537851e4acc3be45338a364acc3c3451b8c46420227bd2b70f0e0a143c144ef851a1e2a275c28d0f19139e3ce82870f0d0ab63db828d0f250aae14687988463134ca6b413781fa040c74740d1842602a409b82b325a61074109813705664a0410780d1050a309a068c0a9042604dc264902f02763f5c26c82b325a61434a2885ff0e9a1c34902849501a208c209bc48d205e1324054813b055627fc4f38a130bbe14342ff92810ea629143198137148e218c2d3820b074d0aae24684c90152238c81784a7055a10743a482ab13ea286409b82a3142a13d43ae42ad888e40bc273841d25a60ab450c44e7883a1d22130c1ab1ce22f74130854e89b3173c1e884cbaad634aa264c4c901ce02a4109848d094e4a0420b8a13055631f411092d28993104c20e80a90426123425382ab25a62834940822118b10d7e1438a92821b0a1c54a40a98582043417280a8868b0a3455f410d85ca0b041af85070a1e13d408684c908020d12264c10d050a252a086c4c90fbe0a34200810d0826341a264c213091a039c20384c8821b084c110810c899333246668221143d0d7e160828d0276019c464835f080e2afa1afc28d28d217fc3a58f9f0426104c566932114c250c456e8e030c3e132a160c213091a0b041af8fd7250213242f484d509b240dc3a5828d1f3e136c08689cf26420a6c53044db8826019a26cc213250213242f484c289ab0a3433144c99fae0d7c1cf828d08262b521afcfd705820d7c617841318090d7e109848d0992039c4fc835f0992176410985e917fa125c54990a11779132610992810992104c61385e9185513262838413206e1d34472806689370a145d643e9850a2c9a160c213109e0fa4033928105810fa6109849b0c3e0b9442784c909960a1c30f84d50826084c25385fd16ce30041f48b8f072631d46ae44d58c3e0a34265c2130bfa136c17e95410726104c6ae8a9303fa0a149448a7a8993084c09d849b0c3e40bc2fe84a7109e32cc2648a9109b60bf42ff87530c660a1453c949503564a240fe85a10aa62e646bc44c985ca04ec146841317c1126e109884f25022842246c48d1fae126a261c50f0a0e3fca25ec28d1855126e0da82932a16019a248c0510af912360da88c889170a443b744859b062ae223bc61f21010d9e16b836705fd11a669f816d16e9119681788ea88c70a8c759445f8562293a22dc99d25fd11662e9954288772dbc2d48d2487b30f6427c84ff110d0f66442850b111906a66ea8f1d03163d0a0c4c1a9031235a40c78e00831306540c443478092415a179c43b113d04a60948b1284830f4c06e423782be08dc35286a70e220f620d0c34718fa) (ReplayFast.packedGroup 6 0xacc109439d873a05dc10987ef0c4210841f5439d8c4205dc2648b9682ef187c0bb85fd073a21f414e80348843104c163439da6421884478417782ee041c1ce41778c4223a4a1b8f8d033e10840bb8cc70826404a0bbc0230e9a1c84310842901aa0a341e2849902ed10a626d80230e9a096c47244218c420b843a48109882e04221f6d4ed01e10f9e2099320842308441468aaa836f21f497f40939d92024c0db8e0c83d707ac6f443af894241e21b7c22f14b90dae8368d8c86bf0dbc48f434b8e963e7c3a68721138e4e14a2592f284e33e6c688931102963ebc58a4255981a0a34572421b8eca18cc8ba41eb9656228a0efc2e703bd05de55e83c523aa2b3a0a1c28d01ab4beca5980d5210100ee034836304a900ae015803b17f500ae0158bcd01aa05dc600407f81aa30040a18bfb00562f3403f8c0302ef144c59e85df02762f842ff87530436084a0a1c07f0076300a03fd4b32c7e2fec31280e70c3a301403f8bff167a17940158bcd01aa30041cb850902ee050c1784177ac7e2fec31280e70c3a301403f8bff167a17940158bcd01aa30041cb850917ee112c65e85532bfe56320a1c01514da2edc6f1407f967a17940158bcd01aa30041cb8509093254642ab86eb26f2111c2268bf7066644245fa402b85ce00aa01dc21315260a1c5c783af291900ae5fd802b1806084c01d8c0500fe2ff4251902f02762a4c14989f9050e2e3c4c7956a80ff03546008507167a177c2ff87530e3a1fec4ad403b8056300c0de8bfa8057187459e8c050bca2fec06a8c0112b6142c01d8bfd0c4a039c29285eb02862a4c1af815f171e523497d802b060a22bc64d8f9d0ff22fdc5ff82e100fe47fa015cc0501aa300428580e717ea11349858bff09462c943d9898f0b064e2c2a9847500560e2465e41438c4a039c417814308122fd20a1c5250df2301431280e7167a0c140a18177171e0b0c11681eb088e08fc1a5808502ce4704a5041eb8e7a3e0c2418eb482ef17ac22c8cf30d0247041fa83d326b256ec81641438bd60a645db845919e609fc13e91c107ea137408e92bb26b100ee5fd8313167a03546008a9312b608a427985e702da05dc0af8a2d203600ec38583e706d5035630f94b30c4e039c60283ed089a2fd42258bf70c46300c06a814317f6193401b414383d6301446c8bff0c46300c3138bfd01a213d49d8874d0e961c847cf94f5058a09c44f98b8e81ab16bc34281cf01aa216c0a143ed8c46300c60281eb17fa256c28193150eba154c46c82992bca56321f5d321075f436c97d41eb8c3e2a4c0f58bff2b1a08849e341eb8a6a301454983eb17f6126431183af03d6300a1f5c623053a300a1d7c15f12b50dbe8378a5a86ab189c01a434d88b61fba108c92314f1008e1aa836f0bba008c047834d04210d561088023011e0dbc2ee8293051a0a1c4fd887d17210d3654a9465050a21f453e42ff946e0a4c57642118046096c81b836f0bba2bb4146854c80473f5c17f84290422008c17f8ff7013211cc1a6806708264c841aa92fa869b02642398295050e0a344d7834d06ab05e49c580be869b4c84209820e85ff1884011421180461884011836f0bb6084446888b082131074073402386de176c12d903700463104146834c8047096c81b81090046549c20b8954853b0bb401b410986de096c08483eb206e0ebc1aa955d05fe0a742df842105c21a141f684a309951086182936f091e03e4170868487db106c44b898b112621649cb8bda87d7096c81b8add04b640dc9c943af84b640dc2fe84d5240d0d5612d9037120a33fc43342ff85fe096c81b93fc869b096ca4142ff8c420a742fe834d05260bfa1a6c9e305ce00d20bcc22f056a05e4a4f429d8c4e187c12d834d011e0dbc2ed85dd0bae40dc2768b331a36455429182eb05390d3630f8fd704b60dbc2ed90370bfa522c46f84fb0132148c182869326de0f4c1f683ea85ff06d401a862100ce107414782e7151d0016002925a85b3001450b42bd800a50ea156c0051fc90116002804485570014384426d800a405a12ac0050ca5093e12a824f1416082c48c424d867616244c083790a3a245a121d4732acd08de0af82370b86171438984ae843f0e14abf41e787a60c0423683f283c33d1c57841c38c4a019a0dcc3af183d02d6aae81c303c202d401b81b9133a4d4205ad55d0386078431081b91e8e1d240dc80a903ce087c05a887d051a2e4a05ac28d08262fdc7eb80b4843f4fcc0dc41e7850e06e20f0d55d0c3a347a0e1d55d03860a4c0dc41c3aaba50440dcc61d037106f631080d083732bdc0dc8413080e2b3c7eb8ade8373188403341a3a99a242c4fe40939d9211740de8eca807b0c4cb64403ba59e05b410f4039a2b24daa018c00503c100a690991d4804f13fca33402595861c6438e87210eca512a011d5771575001627b8005056600ea002c0050916032c011939d225d0016002802390be139a002c0050916084c01280290046009c39187270e9e1b6c37b82d906de1f542df85db011e1e3c01887c327663e8c3ec87c906aa29943e7403189160b7c17487bf082e1f1a013c0050916139c10980270a660aaa013c4e7004e1e3c15693b309d5009e01480272589001601c80310f1e00143a687210daa122c2738027007a0a3c63b87810c421f3414891310ee626743e0403d8c3e)) (q (ReplayFast.packedGroup 6 0x2d3a20fc02f083e105c06a441f82a60344817869d005e3f5c8194153920e107c7eb802f10ae1a740a9441f805e105c8094419931e02d21e0c419005d0916208802e816b5014122851b01690ade0d5827d19da2eec0fc8d788437155c1e241d384364c1a0d7c4f9035d05ce27e802e820f107c01740b5820e557430f80b4820f0adc05a8d1f020e084c0b981b520be4fe20b9c2b708b63d1c21083c1016a347c0838213048a436c250826703a62cb44a68173104e001a22dc42107820adc68f81070426091457890db14fd108614282b71a3e041c10980b518322d044af81d32cbe306a1e0c2b71a3e041c10980b520be28ea15bcd1f020e108405a4107816a077c08341e184be08bcada8a490396034c15b9052820f07840838d1f00461d3438681a384b64822083c1071a3e02d4313848d13a5041e0838fd703460acc0478d1e834711bc0838d1f016a3f5c6038627080e305a083cd1f016a189c083936701a9041e0d181071a3e008c3a6825b08ea116c15983c10789116e53f88e51761068e1438756816b02d422d81079a3e041c12240b5a7fe068caae80b51a3e107414986211471068e23294cb1a3e28f406581a329911196232847303c111d61468af088e70914a0290db111211be142828d14fd1196253845b806a4204122445989b20f6a212c0230e9a1c3412d84b087832394669429b82ce3eb20dcc391005d068e0d181b884eb13fc0124245848a0a549ae4245a6a2230210ac4f3078107b666e8cf483432fe4017416b842a066206dc06b029500e601c85630aaa356a03fcd4d13ae353a01cca0f1aa900a601491d2805f1164312807f12d2036ca3180db10ba25a4017807f08b2187455d844d0c463624547803904c64554ad3847504163cdc1428b99153e24ec53b8f69045e121c122806b1d59036e7eb803880ff07b40d095a7005e036c01c816b12d20a343a4845917be2f4422580391fae2174311807e82d73c6c9698fd702d5036e3a4803908b20f3c1e8885d0e5a036c29095a700ff0a3421294db1b121d2403f802f17be178c9858bd929b2122c96940db80720f3c42e896908b200bca5e845a80ff1164b1f80da807325a43a4923900720a6cab282750996362414d95a700fe536c01c828d0a1611cc232427588b2188c22594d904ea11bc2a995ff25a511be03f94db005e4b4c6c4846f035657a40e5829909c10a6ea6c827500fe536c01c802f08b22ab42258a8f050a29dc14d86230917128c3d981ab2bd2072c6c485532b4e0a640fe850b0a510a6e22c8623078a00e4556807f29b63624a268aa708de26c20d0c28d17ad01fe0f6842500fe0684ad6407f83da10945598fa908b200bc131803903da109455986230e920a1c5d483991c6a09744b7403988b2187422c80392c7e09d201cc03901c23c6a01cd4db2b4e00bc22c80391576019c45c86231b12142c547828514ee08bc06b8283033e0a3c4e5898f078a26c43ed8aa68073132c6c4828d17be235ca6c92d3131e132401c8bd8805f00bc7bc827508b201fcb1f94da80ff4b4c13a802f053601fc59c8a8f04521d245ef85e517a611643118d8909162f6424c85571fae2174226882924021d841998745223a42e2245c275005e0a6c03f8a8f0e92509ca8e87f888b71024ad6429b805e2a3c59c8bd30e922f7c13a829b08b6536ca1382290bca123c245872309922f441e585c70e164e7c25744c988b2188c4c78d89028e2f62247c5e5284e122c3879503273e47f2245c49509322f644c795ff00422f442a98333271d11ce4d88bd888b709d4212d63f08b10a6e0178dac8487112c264402f805e1d24a3d40dba73e536a017d5a7051a167c2f282a304ea1164a6c92d31e36090ca6d802f051a0a6c28587650c662e2c06d917484871164311899d21b6362412183c504161a2213ad68103db3c6c265845b29b22d546c495a7091e0a3422c84b729b207b43a4858914823624ad384ff04ea18945ec8425077611cc3018f9084eb11643128d8904ea14bc4ce83bb1eda090c146847288b71e8c2658d8903da2d5422d842509162f6222dc4590c4a116a26dc72309ab0f2ca81446597b22f445e9944d1795116e26583bb1b1207b422d847308ca31fc64a8c5088b711643a481ed096e132c52085891eda180c22d8f9088cb1e8c2658d8900b2569a22dc4cb08ca3622212cd8916aa53644ce94db084a26c20f6c74903da2aec22d81ed899636242ad94d903da4b4c78d90db29b631d439d41ed899653643a484b705324b4c4bb95e503da4a22265c62308b113261e591ce891f2a3c2ad88ed04160a6448095e9045e009c1e2448b854637d4ad3447397960e4c5e9446f8a16569a232c4ff2b4d117680c9042834b06947714459a9b2116415992d288b70a344304459ab62116410980230e9a1c340659209286a0f1222ccf1b2b62116422d810729b5090e121806688b722a44f7445988b256c41e286271b121884ad38abb06ca2a3a22cd4db284e3c6c08395b0886b155c21a44399f861b1c251830c886b1c8c3b1952c8843189c06843eb843a3b2a1cec1770c3a339a1a0d3af07890bb61488340836f04bc44d4177853a05dc0db82130196008c3a6870d25e6482448341b782ee0bb40db88a685db17f4232817782ee187c1ce83eb084217f41768034884305dc30f839d07d617f401b803487d7) (q (ReplayFast.packedGroup 6 0x263c05a83cb04c20ccc0da841b02721d3436a86f111ca22641ab83530866017456240c180d640bc06884a701de17f407581bf08024a0420d8287050a02a445880b119fe050406086b4837f03ac0358285005503ae03580d10c4e05dc25380eb00562ca45da8091129104ee03580d10c4e130a075c06b205e034494084010c4e129c07781770bfa24a480888b10bb2141c2ff841b0e9a2094472814114fa03cc67f80c18ebe0302035c133006a129c12d80230e9a1c34374813b037e03ac2a084010962106c11a82b3104a01ac53e423d82660842075c0eb027508b62ec843481e355a407841e790be2fb2075c0230e9a1c3412d84a90b7a03aa0dfc5fd027604cc253840108360a14054806b253903ae011874d04b62394075413b827634c497d9321034606fc05a80d510be03540bb80230e9a1c840a39524837f4c840d181bf00461d3412d8af9068106fe09d9321034608bc01187530c661d34386825b02ee129c2fe91df095645ac6758cf7092a16f40b48ccb132603546f9829b048d068e15980348277189c01a81330d0a008c3a788e9045e0acc09d81a300ce0f140df841303ce541c05a41e7845e008c3a687210d2e4caa0dfc74d0e422af4af983fd016a1a5c55f413b8276068e146842901a904ee0bb866282670bac170802f0266105c0a1407d80fa050a099c133034604ec0df92fe826700d40998627210104ce01a81a30276019c0f38133053257a417583e683cf019c20981e705d62b720f3c17705ba18d20d1c13b00461d3438681a3078906fe01a81ab28164b8c00a887d137504ce011874b1f3e096c4be8fe12672154c0994179887e02d2092ca4707620e9a01ac035094e17f41aa4035919200d412d81e701a100d63f784a702f203bc011874d0e1a00d409288d3284500d60bc802f006a102c0df41798626115a01ac8a70fde1884a918035016904960df8407278900d69fe817903ce40dc453817903ce129c2fe874d0e1a491450881250069079e283862728b505e63f780d1278a096c011822f08961d3496d870d1e0504fe253813f047217f4143822d0bbe143c2ff874b0d56099c1618285154a4af411e81671fcd04fe11c80d10c4e04fc5ce8145851a03c209fc5df0a1e08e406886270bfe1d34048846b14e90246b2a874f028a17f401a8091027d05164a985070a2904fe11c85fd04ce0b0c7a98928812308e42fe8739042613c4296828d05fa04fcb1e8090827f08e413382c3151a24741518fe6827b33c40b68996827305dc2ff90370bbe31ec2104109960e03761468c3080d701ac07c868480d7042409c8099027e01ac09e8145120a02d401192ff270a3f5c11792fb2a1a111c06e96270046229c97f914704fe2ddc183834a80d7042497f8139045e0424688806b01323f5c09f8271008e11ca035c13f0272008c08481791a22079c117841f00d64a241a541e782124bfa0bccfd7021212340bc8c6b0826236a0bcc8ab082622b209fcfd702ed04e68178109821203bc0a082c104263f4c1598b96826721b405a410982823f5c09f81390266104c9908fd701aa0424017809902f211cc20f4179845e008c04c85fb02ee59cca7081e7078e111c05a92db2a4904ce7eb814101ce05e423381330602105c017413382f205047eb80e700ce02640bb8133016a0f2c237844707e911be117802325b64fb20bcc46f08ce05e49c5447382ee04240178693060a3512237c141027e107c163446782820b1a232d1ab01690ffe1ff802e883348f405a43bf83760782010c1ab0042153c0e584a32c650c964628bdd228e0fec5cf431b85de34c209ac28d003104361df8a54803302a4311904b152a0a1c5c88135181604346078c1100322f8c4ae850b26d61c2c38f8465182a155c0a38eb90169043684d80a90c4a30240868b9103562a5409a8c0b1822426c00c8be312ba072420c850b03fa1cdc5104135a13604d482590db1f7504d682582e71f7600645f18c11063630241c98c0f015200bcb1f8255093a13f419285551c761cdc9bc80b50e420ccc29d819f0269006684d801918162674825401992ba2a542328c1501520a1c149829508322e444fd88dd0e6e18943118c091822142c4d88019181e511c0d592890d7207f412a85a10aa659a2232c61d01510c6e31280a9952a412460980a9063620c4017841d0d3a3022054c2e51826119460580a9152a03540bb8c15152e40da232c29d182510663868419145a095218dc0a70bfa119441f401980320c6c60889b1181d119614e8c0b0bfa2a5460984670426032c60780230e9a1c3423291de88cf412c14989fb07b60bac26c40a984b6141c0548627182110662338c130832142c3118c10883311bc604815f050e2e44378870d23be0a4c60789fb044206ac2518e031822154460a91d90666170414a91f508322372237c4670c4a304a233c15f050e2e44386850f23be0a4c60789fb044206ac70195ff182215342a993bf0d4511960af895c885f0f1c217445b9b8602ec75642a1abd206ac1508fbf1931107e5bb871a8743166c6e341bd82ee40dc23385fe82a708141058a1c81df054c077813b05e103be0a980d1205e1a74077815302763f5c1d040ef805e054c28681bd08b640dc3a6870d0ea618cc36a841f01a212a424a8213051a189c43980ee837b06f40a9445b9fae124a210c5d90bbe) (ReplayFast.packedGroup 6 0x16cc15181bc84870adc15781330b2a0e640b480f10ab616540de826100b2009c11781a2846712742f082a5066a0f2c39194df26fa23ea10cc4f109fe48fc15b406b8c3e189c035416b933a05aa0f0d16f136100a612381bd0c3e04cc054862700ce08cc0bb81bb1cc202d4014828104fa03241179563034500a605481bb1cc202d430f81bd0c4e08cc0bb806702d2077c16284990266067cb0b8029034617941518243206a089c0649052805302a40dd8e61016a187c313823302ee019c0b481df058a1264099922903c2032401481e6842f111c2258464835b14241c8813323d21cd47cf862b02d2085c0de8299053e4c1c0d695e90345085e28483912c4616f42d9420d8032268c151893c83e30834017416b824a0a440de412789ae31b2054c0a90399036e1c7802e815309e405480f5048d02a608a82890152187ca9940a98c4e02a408a8289042e0864157822f057207f4093829901b6077c15982c5026606f4033816900d60b5413881770d7607841fe86f10e42079c1168697267e02d2054c1150512085c10c82af00a60ae40fe82990c4e036c0ef82c5056601ac0b584f1051a086c07780d507fa144427c80a9005e0adc1d594a482d7077c162816900d60a3409f821b01de03541fe815f02d602a40f88167056e505c2bd943285130abc0e5827901ee091a0e2c1c5038d09c60fd872e8467091c035c2eb055e08cc03581c5851a079a035c23300d63f5c0ef82c502d212640e2828d04590716160915102d202d413883cd066a43e41468227038908ce7eb806b058205a40ef82c5093204fc0de8145003208a40f680b5051210c20f6c0d71fd501ae15781df02d20b1424c81ed1fae08bc03580b504e20f340e2828d027e071c14485e323ae43e437982330e1e12ba0e2c0b502d2071409981e70dea1bdc2f183350e4a1d9c30791730a7d07b67eb822d051a02a20b4c85f02d1008e01181ec858b008c1b842c1804610ea0e2c02303890ade011894e855f008c5be42ad804623d214ec02312890a6e01189508513008c610427180460c5a130c0232ac1096e011948e848f008c475423d80461e5211ac0231a1908b60118aea8437008c616421380463122101c02316c5079e0118ac883af008c65641c780462fc20dfc023197d06f60118aa2835b008c54541a3804629c20bbc02315b505a60118c44828b008c5a6414180462da209fc023189904ee0118cc28273008c67e413380462c8a092c023119903c6011893481df008c4b540eb80462652068c02319f103360118b2304360bf2065c279268101fe01c807e80770f4405a4023804600ea060c44b01cd024609289fe811f023c529820b1405023e1028207187901761028b4a8057128c024804d035a108a011c023056600ac14e8b9680770a740484037a6762c5a011c29d0046017201acdef0169008e047802b29f600d401b802300560fb41b2885e8047176401b821300461d2c7cf87530c6608e401580cb006a30cc3d78c35038e52648b0944f0406043c01d86b7055e0a140159006806f189c01b409180563f4a01bc213011e030401b8091019a008c117874b1f3e03ac06880b5249e035c14c9149150503ae01594fa81a31d3c015844b02d24dfca8680d11fae32a419a8d1281a3338c19a8ca0819b0efc10940c180560a22048c02b198d023e0bb8fd7011d01760158906806f00ac5cb4035806e00d402e841d05be00ba01bc037006902262b780b480bb0bb447b802b2d0a3f543138ff300ba40a40da86212ae6436c044805d00461d2c7cf828d126e0f142ec9161059a071a044c0230e963e7c3a9863304b61ddc4b689670bb2513c8b081c72932043c0eb82ac80bb084c01a902900ba247cab9829521b6227202ed029042600d483b90db2ae500d6b42802b806a04cc01580910b9e0f4402e80890182033202ec035039a067c068805d019a008c015809107a202d401a813309b21d34390874b079e0f1c0758499100103ae8ea83c5051a08cc00c85dd0b8d034621280cd8056024409980350426136481740c1884a008c3a6870d04b6240a048c3db00550226ab592fe80bb08f4099802b006a3f5c02e85070346084c011822f0e9a1d4c3a786f1012208b434293f128723e3406480b51d8a154c9bd84471fb20222048c1330346079a044c34517c5017602e813317de00ac7eb805d0266189c5f384070031017602e81330c3e03c202ec05d02665672035c3d10111017611e802b1fae023c02e802b006a01acaf48299058a154c6f087b280d70344313814480bb00ac253825b05ca03ba015c06b01a2189c261805d00d60344313813301e200ac02e806b205e00d41098177026602445f990370e9a1bc4060898f04c202d41fd82b70666033487b84550ba6111c1f98be281830174099806b01222cec0bb813f12b1024602e817702665674015805d00d6084c8178035026640dc3a686f10122263c13080b5066643dc894845501920a341928abe81230174035813307d201ac02e813301a2189c0bb84a7050a02444a3402b80ba01ac01a80d10426189c0bb813300562d846528ca72aa6156c2a98ca32bfe126a02ec06b205e00d410980d10c4e05dc09980c1131e0adc2e887b30aa60174015813b037a1d4c3a586331f3e34c4146936d15ba0b34306405d80d6034431384c300d640bc10980350182))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc162819f035605a424c82eb00d61c9c39286f70eca3e8c0eb813b121e06fa010c0f701ae007431380ef058a008489a827d02d2067c0d38023015303bc162849901ee035c06980c9003a189c00a829d051a068c29c94df038e0ccc1d2402382d20f2c09c80d501a2008c22787210e6e45d4075402181ee035c18a801d002a03dc13d822f01ae032431380a90de61d8c0668169004257941998553225204e406a9307028103363b187390de63e8c0a281cb03fa0ab40d18433019a168a0a2c13b03d6071c9838202815303bc00a822f058a0acc0b48499051a04fca81814480d714ec8ea81ea803b079c07782c500d605a400e80d703be18a40548281245209fc0cf81a70ba617342e881dd016a0ccc9d48447278244ac0d682b70e4a0514a0687650bca453a035c01d01ae06ac14080a90c51007600e81bb00d606ac14080a9055901ae0f3801d03be03bc1628169043602a400a806b04420cd417e4221802a0a040cf9229093206b4895814509b6035210dc2ad03771654314401d8c5203240dd83130152077c07782c5035a086c00e8169093208cc37986f50e4a47540cf827d002a01ac117829d09aa051200ec44b0152088473895e52bd20adc1998553003a4e3489e4233866a44f49d1949d046a3f5c073405382ee014c05a421982760bdc09c421383564efc51041e7837618a20efc13f035b0a3400a40ef854a079c0ef90db02d2267407741a3855a0a342ab813e81df005417e82ad051a04fc07782e7043206e41384053834606b402940c1866a08cc06093c083cf188400a81df133a436c152829b03ce08bc9bd82bb04260adc4c38584842705a414681c726d2097a0f3c26703be079c5cc81ce83cf079c0e7418d831a3d820f3c1df054a436c4ce81e70c4200540b491c5038a0a3419a82131d3e086a14dc1df088e188400a90db02d2267417782fd066a0ab414e90f70dea0a6c36c8730862b0f2c14e4313802a0bf614681c6854b035c07b425f84be0a943908737055a530414d425f8aaa0ab20f0c0d703c106ee31180a90d9e06ec12f8a4901a603da17dc303244509c69eb92ab293105e60bb8178845b08b477741eb837e155c09d418d9ed210ac74640dd831a037418b89b4831b188c17d80dd062e06340b98ff304e2353a0c6c0dd062e0bf411c82fb08f213c416e8f93191e18744c082c9031a353c61a8d5b054606040f5418d8c3a08e47c98c8f059208e47f99363030213e40c68d5f054630f217ec0dd0626188c18a82fd062f0b8c5f2431585f613c4a5e8fd70c460c4c06e81731fe60b8c27c83d91a2a102469b431385f60c4c3118b80862713c406e82fb297a3f5c12a86231a7e102444642fb85f6142c183c4f31f610bee17d82e3021213fcb4242fb8b2a037410a83bb05d20bea17cc03b07b5037617c82e301ba0c1c1898b0709fe24b2189c50b09e624ba183c3b316163fcc27c8b1281bb0ecc18394ed01ba13fc4f24307860e0a34279850b12c90c1e1468c3d09f23fca180c0d705050bf617e84ff09f22dea17ecff309e6250217cc62505f105ce0b982791fe50be615b817304f2189c7f942f787962f6a17ac3130735007e189801e80370c4c00d42ed86260be2166c31305ed00be1c6802e857f0c5401742bd863a00ba15cc31f005d0a26190802e802f005c01742798a0a00ba138c511005d09ae1cb802e84c30c8c0174243864e00ba11ec40d005d08b617a802e842b145c0174201884e0f520f6c42708f5079e213834881bf109c06f40b5888202d20f0c4430169077622280b4837b0cf405a41ad88da02d20d1c4710169035e06b80b482ef0f4c05a4095857e02520b7ce030ff105ae05e826a82670e746744125858a187469d400f8c0e003a014cdfb2101005600a80290c42049417092d8824b0054014862100ce3f5c16e947080530acc0b480150c3e0bf40f38133058a00a4033839302d604942a981a3016a05dc7eb822d089205ba0bbc1e702d202d419a82fd072605dc1e5841107fa4f5c017822d0dae1b4c38786ef241210b427886a0834700540d19495048d068e116802900ce068c1fe817683470acc0f68246824b005430f82fd03ce00a403382b302d204cc16281252a6e1c9c36d8730824b00540f382b302d20ccc19a80b5037a0a440928e610c2e4b020b5c0150c3e0bf40f3802900ce0e4c159816902660b1415b855502e104ce099802900cd04ce0998fd705c651c20a3c405005d04ce0bb80f185ce0912014c621002b005417e82af00520acc15740cd8712317a00ac2af01e2079c00a80b50b2a05ac16282b302d203348b78eb881e304cc2ca816b058a0abc1598146802b03c40f381a3002a0aba0d1c0f103ce04cc2ca816b058a051e0f0816881e3109c1a7814701e20aba0a3c2af02660adc2ad816b058a08540f3823d056605a410085ad0d8a1564a7f839307160e5408781dd057903c60f380f102d60b142ca81a3035a0b9401740f1826605ac16281e7056605a42ca81a3035a00bc0a38cff00ce0e4c5e780f0828f05dc11685e30792091c24c81470e461c943948765044e37bc8b041a38aa657fc066416b826605ac0f382af03be0bf4121849f056605a40668261034608bc177817704e202d490582e707fe08b2138c0f1066a0b9c10c802f23d24aac9634261893e12d42f282fd03ce13c428f802f0722) (ReplayFast.packedGroup 6 0x9042ea8495008a01942298451000b120c7518e9d000a363a032ceb7035206dc48f4045802a45ec22383f1048a0b9c31183310a4a13c40e18fdb0ec21c3425489068023007c303824b2a7605ac161826f0b1607e40fa81d11776047c8c89533010a0a640088065008a111c8af8227047e296c48d812f116501965158282808b05dc05a401188fe181c22581ed1d2a3adc7258f431e3a3cb47c780fd00ca038c85580750022055433790010aca0112055c01f00f6181c125953b02d6162c0fa8bbb023e54cc161829902a202ac079847f0c0e032406b844b206a07b40d4891a8157007c03d860704960b0c08f953b02d6162c0fa8bbb232254cc042829902a211fc530892502e2120c0d4823f01de089c180407b82a203dc03d80bf0156035c99040ab802a054423f80f700f602fc00f810504c602c411a80aa820b0054064829908fe181c1618bbb14c2035c22580ef2bb2506c3b08acd0de217b421783f6817f005408d86070196032414c847f003e0ff405f80a704c60b0c5dd82c904de035c0e881f5089603bc81a8e4b1cee3c747968a5b2ce20a3c0aa845d0cbd02fe20a80b080f7054423f92f9017e02c40a4807b116e4bbc55c40bf802a181c00f826308fe54ec3f280be81ef054407b92f9025a0ff400a847f0c0e007c131953b0fca0b0c1378bbb014e0a6412d8291116622fc0829189179208fc73b82270a320a0a082c299003e40d412296630209096e00088b6825b03dc0a8847f0292096a03dc12d00f6389a12dc485016102ae23f8607089603bc0554235ab021212055ce4b1cee02ac6ea412f825e05c2082c01502ee188c34981051136231c45b88ed1195041600a801f0162098c11a80771cf6041474142359caa3994082c12f06bd01de082869b00ee4162119c97901a9089600a862315b203540538265124a0b9c1058ad30a16520499095e92452169c1e280c901ae1cd42ab85268433099400f4191876e247a0c2c603002905966e48165048505c674e8d8f03163a8a0b2cdc902c700547728191030e065479f8f151efe149495441518276019a09fca592579037e06a82a314c1007e00a80df044a14ac29281a71dba187400f813f02a23db40b2815f1ab630e403f820b02c5059600a81511eda037c112861d027e007c29281a7162e2c84552855504160f140b1c1651e6904fe00f8edd027e057c0b1801501be089429581a71dba08743a389151e69058e00f8233002a037c11285251c6904fe00a801f01be1874112852b0a4a069c76e81511eda01fc0b18665161630d452781711e6a4a240c2813f000e0a7cad58f4e82e3005406f82250a4a0596942823282c700547b680df044a14ac2928edd0ab62c1c0ad8a4d050e0acc5e04151802a007c06f861d044a14940d38edd2c663cd40c28231000d007e00a80df044a149481481b51c6a001c11a80151eb23b740a881a71fe6037c11285250432370400f86370c723ff433d922502c605940b88920846b089419580de844b00540d380df1ed61894b1582350d06181411282478b9212d211acedd032a3702112cff3060e25ca0c6cff5003d05e630e8f8881bf005406f86f91b820af47ac84d7000e52447b684b704323b741da92271c263ff431b891081bf08940b78fc506160c34025804f070205e40c680150c461894b2380df06b60bc46409081038108961128f5884670ed40034225857a3702110c44b1f11086e1e0810701cd08666e080b91c7d081e6818fd7028e10f2101c26b2b0507ee00a8623049e0faa0b7cfd7061900c600a861d270a00543128fd702de00c40a38066838729a453785ad14d500c67eb803103f60a4400a862305c63f5c00c8aa1123e2a6c54e8aa9038507ee00a86250a4a019ca5e80b1081205be148801880630b747eb829100322a4452d81a7154200c454e828b14ea0f6c2e9803b044a0f140b788a680632a841718a9b0f0a1ab42ad8297006104ae41c8aa9106901e603c812a83d717842f1825483bb035c13f85d303b9079e0c0800683bf151c03341d78c3a00520b3c015050e083c4b085ed2c560b9c2928cc7184e057cb0e91690532059c0b692ad168504ae0a4812b1c49072e73a83e31ee1071e003924107c6352a0a2c1452b22220a0a2c4550289071635c840f169506fe3048f36837736046df806f035b0f9412a405d840e01720d3c6230029068e00a85250a0105a6204840301cd0516225886881b7036c1358bee82833e1c15e8dd4827f3fcc0af8bc28277189400a413983f6048e0268fde802b005412340ef824607b2044c44708960222075c3c905b5034e38083ba804300840ee40d19aee090c72640cd9aee393415c8e488153019c45b8463116501ae08b81ec805b09846df40239aca09840004015802a0aba010d485016900762e785d10a92077200ac25b08ee033407b80210196034c00a95330395005629a80f70042007406580d701a6189c15a80151fae00b401180d1079602a2016c62703960e945cc802c804700547eb80ef058a126407b80d7019208642ab81c5066a537c14e4015802a04d4010829901ee035c064828d283604fa010c0211fae03dc06b8023079a06b400c4023803a00847eb80f701ae032431380ef058a008c13e8227045e0b04175806b019b0acc0b4406b89321ca437987631f460512011c01d1fae03dc06b80c90c4e)) (q (ReplayFast.packedGroup 6 0x4840f288491cd1039e05d804101de069c0eb83e104aa034c79980dd003e323c1b9898116923cec75084831a16156c68740dd803212041cf40d3808203bc05d83e104aa00640d3890901a6007c240874281a703bc0d381d7191e26045ae832f02c102ee02080ef034e075c79880d3003e471c6478f931eb626047af8a5f03b203747ab900f00aa01b455b8dbf1d52040c05d801b0c7609b206ec1a701de075c64789811ebe471c7ad80dd09063aa4a68832f1eba03b425d81e681bb069c1998c8f03ae26047af832f00ee3d742e485990a962eaa069cf310082069c0eb806901ba16742cd8f5d1ebe02041188179000e3d6c1b1848101a652ac07385890a6a1de4b3b8f271e96043c0ed40dd9e6201a402081a703ae037424384811d523d6c2bc858d2afe087c09c835d1ebe3d5c07780e705ea32ec36f86d10672158c66040e79eae0d4470840dd80ce069c25e40d3996226141058be68083069c069802d8082007c01681f08083075c6a883bb06b20374073821b034609540b980410a5e12cc126854b14c615547af82bd1b8d01067b28e171eba01046e240dd85d203742978f5d057a37120d1c0e7199a091468540d383ae068c7f98127003e2cc406995b903a1049e06681270285068e06681a309a2034c00f816b04c20e820d1c1d70286007c59895b9034607460e781d11b7e0ef479841d1857a370c6d781c387c224220d1c1d70286007c59895b91f12073c0e182bd1b86068c6d741c39e62068c7ad41b78562131a0d4c28d0631068e484844d2959065e05484dd1f720fd20c8cd03048a33ea018c0311195063e1518b8082f3048c8ae402d857e015c016406b81520fe41fa806b02ed05c613082bf061636fa0b5c01f04c236ba073c3ff028e039a0b2c1051dad058e07283c105e5050e13082bf1b7d04160828245176d05061018d02827f050413082bf1ba104be11e814710fd017e02f9075123d04b67eb83108237105406a4107849200fc7674015a98a0052082c1ff00290296052801481fb139400a40fb9462005207bcbc7002903be341801481db52f400a40e3ac7e005206fd62b002903469b28014819b1be400a40bf84c6005205ac601002902ae2f78014815317b400a40858bd60052040c525002901ee295801480ef181400a4061834e0872022c68714d100f60c58061007a21ea008c015008a005430e80150c4a069c03d801100ee0f747268f89010a02fc71b8e27010224ec23e8e4b090602a203dc015002239345cc8e37010a05e2008c0150c460054312801080bf0a347f4401180be004403b8e4d00f6392c22680ab1c6e020416593f50a1612f2055c07700f6392c226805f0022393404282ca80f7181c02f807500ee0f7472681230af2088c71b808507fa3f5203bc0151c9a017c03b8e4b00f6021471b80810156004405a86250aee389c06680f90fc103360af8e2c815702ac05ac0151c9a01ec0428e37003e098c81c80b481570054726807b010a38dc03b8e4b0c4a15dc30e8e2701f21f9a03dc01500ee069c7f9805f00f618747c48011026a0b9c14689632ca252944b24077802a188c726807b00ee021471b808101564b5405fc0851c6e3ecc0f480b59aee063c71940ab815613e4285813b1a7e529468540ab802a02ac3128d3709fe529469940ab8276341203bc0150c3a3e2403b813b1fa901de02f801100ea007c20a848308960a1c0728e27017a387c03b82951c460a34ab980d71139017e00a807b1fae0b8c17c862300be3934312861d0b1a392c05580b5016e142c110899a816f078c69140b59a32112c68240ab88aa11247c480a99a76142c6a4407b802a007c03d84f101a1020600a8623010102160cb8d76810348fc17380cd17320c2a03ac1430023005400f81510022000413180b100ea4be4112810680eb005400f800104c602c4032c41502a1003606491d301ad00060a880110002003406f83fd2abe0054122813f05ce188c03a806480f7180c7264075802a068c182852519362632032c1c305462a8454e85ad1535003600a8151001a24941fe8245124e0b9c311892d1fe616b4372892e801b0044006805f802a0116301801e801b05947bf4001803e42bc000400582260272000c00101c200440a8847f003e001400680df214a001423f80e1001a03cc09f84190192474c37887050912040412280e1008a375402f801b0c7a19dc8284045802a091431182e7010a2e9415183310a4a070a006c6071c8a3ac47be8121016e3724006805f00ca3a4407e8075008a02040f6858d0cae196c1ae8381070a0df41ee86c304da3dd47c08f7b0ace0d9a032d17b174a4a2c1ee8f7523463dea022c0751d8e1daa002c4470896106409f8eb2800300440a8847f003e289497c8219014e000402380fb024204640548eb3032201ec228804500ca001203dceb71c96038c74a4001800201ec148801f08fe28940428eb71c9603b470c4085802a09141fe801907e20b9c311833115362a842929651153901ee45b88b311360a8c6e481630489000600a845108a6111c23f801f144a181c05380a91d660644022800500ca00048bd8241048a3aec31193d3067501962418ebb1d3a363c19b923a808b091475d962f08c2138a008c01502a2181c00f829900f6092c08f858b058654eca9981f502d602ac97c8011174e45ec13b80a70bda) (q (ReplayFast.packedGroup 6 0x3d7c7988ed90b3606da011c00d01be38d404081a7008e008c00681cf00f32e646fb81a0809300340f481ef039200340f7940b0fdd011e00680df0152135c023825107de05f42ea80510999011e06f800d09ae56ac4c4805121e1008e00680df009e58540238023015224c40ba4047809a05ec0064023809a003404d817a801b011c0d3800d1276037c09d804901022cc4011801e809301240eb800d009e069c026859100d201e404b898900a6045c088962704fe24e47aa40978276025c089811901ca03cc4508eae80f3011c004855b1f6101a608a811f00a7387406280e4809300340d3893b18d9011e0d3800d1276037c09d8ff3000e011c024836b00d2007c196893100a6060a034c4871989014e0eb800d009e069c0268ff3009203bc2c8893b0012039c029818f1879014e498809b0fc501260d3800d1276013c09d8b31003e049c0b84047834e3fcc006893b1fae075c08b811502260444b13825704fe0594006804d008e04ec0eb811100a6045c0899627022a09fc12b81a71fe6001c49d800901de03dc2348183089627b4432823b03890116022810902da0a345a2402f80ce1054569400d801a31b40e790288047037c1c48261028605aca4883a0801b04ec0d3800d153e007c017804904d6008a017c1a713ba0872011c1d7004654cc0d3813b001a3f5c5ab809d01f238740b188231fcd008e01781a70276003454f801f043a02a40eb8069039a4ab45ab804901f2032c1358023277900be0d3813b001a2a7c00f8b9902e203f40eb9045005e01a45ab804901f209ac46a402f834e3f5c178834f03ae01e47f9893904d600bc4cf8dbc80f33f5c0eb81051fcd01260d3813b1fae2d5c07c8078801b069c077800701a200340768049202103b61468128809303440d3821d027602a47eb81d700d24ab45ab807901e6032c0e6400d821a03440768049000e05b407b81a703ae04ec7eb8009186a2d2c06a8aa1145a01a43858b5700f203cc80886ef0019043606881a702763312068c0ed009207f406f813b001245b439a8f9f26e20344033828d02cd0346223844b090205dc00f832d01a103b602481fd01be13c40d3813b00123fcc2ad85a10e6a3e7cab9805f1faa085c9b8404981de3ec407b80ef0212069c0778c911fae069c0eb80ef2c66087409d80090092019c54e8ad5050a2a1420a809f00d254cc53595e50632074a024c0ef027600240af828d1162059c7eb80d5034e075cb19821d01be13c40048415107201a4a998b472bca179461d930b09025892004c1d71f12012407681a701de24ec10e80091c6a001c01b813b1fae340c0b68ce500d2556c20a952682170a3404f4069ab360974822400981da069c02481d701de58cc5cc8f8900d201dc09d80ab2552001c085816102da04b45b88b7907fa0022085cd4104aa2e0c1fe82e5027901a607680ef03ae00dc0d381d72a5603b40d381d7027613c402481fd1f120434085806715da0ff456e82dd00d20e4c565410d827603b403d81a703ae049468c83fd02660b7403483931971042e0af92cf0e1a1cdc2d3828d021503b602481d7034e04ec6818a9f028e007c13581911fae348a024c1d700920334040813b00823f5c68182452a4d017615e8dae8093075c01b804900ee172425a81d7009201dc0558f8900ba2d44003816d19c901260eb8f8918da069c07691cd00a2012409d810d078605c400f410d80f6072402e40ed82fa03b2085c019185e0ff41c980d505ba2fca081c28d169d03fe09d804081db075c6368f8881cf001c076808680d3075c7c4801f1b660eec64780ef130201a402e8b5d000e039c1968087006e03b603784c52469004e1dd80ef1b6602ec00184c50666004c1f0825481cf075c6d983bb01de323c7c4806900ba2d746c5406981de01ec03b80ab0302362a02ec1d701b207ea02ac25506f60ff447340398aa60ccc02080ef034e3cdc02a8039000d01562cd8ff30316370a009c04101de069c0eb91c7191e3cdc4c08f710072004c00340399ee23cdc0eb91cd16ba49d42a7824f1dbe0c64007815b0219004e25d832f1edd000e05d8013008203bc0d381d701ce03b401c91c7191e3e4c7b18003201e297c0ec805500da385422d8dc3021e006c31b869105560b6407f81371ea239cc06593290592094c794826f10a6001a01cc1d70082069c07780bb01ce03b400f806906c200e4081800703aa0174001857902f23d9c09c837d021e11f442481211ce9000e7b88f630a861de4001405d83ae01040d380ef01da040c00381d50026048c7b88f630b121de4b3b85351e523d440aa86511d1e05cc8bd8e730476042c1f2893d00ba164a0b9c0ab255a07243f7410383ae03ec09181f71ee103ee077817c8073007c0eb8041034e03bc05d80e701da166c7f980fb000e2d7401c808e81f7166c2628c9080730104077801f00d20d84081810f0b36154c0d381d70972131400391cd02e6068c2bc8123022e04e40a681811db6153c07d82b10071068e7b7807b098e0ac476f4173808203bc5ae410f83ae3ab4755812306fa4a2c038847d1cf23a9c09089891ca606041f28dcf000d040e0d3859b1fe603bc0eb848700ce35246858c2b1a7e2eac0f583df05a20ec425f84c5239e001c113822b2b5644d410740ed9e663cdc1be8579238e04e40bc807108fa007c7508f3b1e5e) (ReplayFast.packedGroup 6 0x40a405695e10066008c62980b9016605a44848e1a8047069ca2d4021882a4c8200fc2650005007611485e509f228b424b816d01d61c2c00c80a90335004e09d93c5114e3f5c23f83db0076075c2c682eb05ca03e410383bb014a112c0b7813e801f0814007400d80320ff406a400b861e012c02784388013035c010400789d226f42c0858e800704ec01681a703ae004c0018007001a007403d832d003e08c4814800b033a00240118ed907ca0f8472f88811dbd008e332845e8013010400380090ab6284200fc007002624fa00ec077015601040bf8013000e362c8144013800e0182007c2091fe5000e003800d0006069c0668081043a03fa001c02d0276000a005c007043a003402189091d95000e00f8003001e002c03d83308017003c00381a7001640a4003945b000e3f4c003821d00121ae40478ecb02ba26aa007c00d06220e0c1c081d71776003c03d824700ed003e0038009034a053c3a38a43054612047a84003834e000c09d8007001a08746c38e57239a24fa001c007015601dc03d84f10276069c10e801f0006002c0098f370346003c76f94ad05ba1d1c1c981531115003e003800d121202ac03b800f07fa4f9c2a24013827600340eb812308fa01c40908988801f001c0eb813b001a0b1c521822f07723b7a005c007001a08742408a431db2070c76540038276001c6c38007034e0874001800b001e02ac0d380770462001c10e893e801f08bc02880ab027600340eb817d04b20e1c2a5854f0b1a032c00e400b82760034029400380a204ec003821d001a002c42684910666000a005c1d70d5e02ac03b800704620dfc00581f2800f003400481d70046011c11c80ab0276001c03b81a709e200b4077807b03d60124027835d1732003c2a9837907060e142c4801f0026000c05d82d70072182c79b87610ec60754386803d07be4a2430a8259044e1ca42608157011a0bb201ec2d704aa0b3426086cb1fda21ec256901480730f8406e4013801e01241bf837906b5003e02380ab034e01245cc8077005a01ec07784f1001a04ec00481d7001e111c00982dd0746007c2408057070e0cfc0de805508aa2c6c05b91f71359004e0078447034e01245cc800d0276008c00380390006034c1998f3b00260e1a01cc047015600b41958076801f011c055802d00ee0cac01682e5008e012402581d700ba1abc0078f7105420ddc01c801f008e02ac0d3804917323cec02e82990012003401680ef03d601dc03d84f10046001c09d823900aa371c01e806e80730b84016400f808e02ac004800d005a03bc0f5805d0532183c3b081d700921abc025807700f613c40d380390746003c1508b848073011c05581a700922e640258077005a01ec07784f1001a04ec01180070012075c0098003003e00e4150800f801e01fc235831880bb011c05581a700922e64028813b00460034956800b039206cc2a5805386660cfc0014049808e04ec011800d03ae014c02e8049024611f403880950a61017601680ef034e075c30881c88093014c0118049039206ac63695728093014c02e8047015601dc016807b01de069c09d8023001a002403492c3053201e401d80551fe625cc024855904a9015601680ef034e003409d8023000e075c04380e700a901e6023800d015600b4077807700f601a4172820080df3fcc4b989eb04e501a605584a50b4a41e202ec02d01de00341884053805a03bc006831103ae069c01680ef2c66008c003805300ba0564037405d801a011c01680ef04aa002401180ab11624ab414c90e5138e03d4064941b01ad014e02380ab00ee00b403d813b004600344b9805305324ab4ab94053834e3fcc01680ef001215647d84049827600b40778023000e00247ea844d07fa49044c84047801a011c050800d166d011e0d380410046075c0238bbb2a7642f40d88049018601a4029813b02990126003800d0622039c0dd825503163482023c1a70046001c020800d03ae011cb19813b02f2030c5d180531c3a56541b581830906208a023c047001a01041888047034e008c025804f17320dd41c0801f02760124061814c8093001c00681d70146014c70e9595030612044114047805a069c01180070082003402380492bca01e4045805d0375022e049804f009601e40118041005a012400681d706fa04ec2c681dd000e00340a580a300a6022c1b54093827601e40118041005a0124af28007008e069c00681d70376017423e957f023a014c062836b01e6022e073843680bb002402e8087031606fa03cc023008200b402495e5000e011c0d3800d0012075c49d8b99027611f40dd805d030e069202ec00d0012075c00781cb041901260d38007001a00240eb8047054e27b449c8161038e05b403d8447038a2192023c00d1cde57ec0d68f4a805b010400681a7027600b2020c00d034e0334040813b00822e6454f801f0612050a020c13b019a020400680408047003433e80ab027601dc0d381cd239a020426b8041127601e2006c00d004619f400680232c7a037c09d81a7043a011c02482450116024c048805d1e61022e26b817e80933f5ca46404780460034077817e8047003402480fb004601240be800c8047008c023800d01be04ec0d38fd70012075c07e84d3099e025c00f819704a602641288aff068603e40d2808b1c79025e07e821d057e)))) (q (q (ReplayFast.packedGroup 6 0x75c00b8b2100223e240138b0f0a162a9400d83c5001e29cc02c8b1700020b4c81c8c65059e35d2013c01703ae00447c48b21154a006c1e2800f14e6016491f8b16803744dc0eb8017154a39040eb801716423e24587850b0566008200bc1d72456075c00b8037000203e49a740178036005c0eb8f8909fe0084013815f26ad009e7c4816d09fe009c3458719033215b40fe820b188e4a2449440278e1a4b3c9ab402183ae093c016401b8276075c7c480e300360a34abd8c4a80370b9c00d801701c60044007817f004e26740104027800e075c681814107763c7c122813c8043075c9c2401b83ae4fea00bc01103ae003c0814011800602c414680170036075c0018011107a2094420882101ca08bc159883b0aae48fc173836f1072162410a801f9e42009c0c58dd88037000c8544011800642a400d80290021006e00380030036075c05880e5003e03544208837105a142c4728737104a42a4010813b10690086a4d82131075007e00180c68037000c8114011800602c414a81930007001c001807d0021000e003813b003e019c00d829903ae019456c8add006a000c1c982e11579007e003813b003e019a00dc0070276019c00d8030803f105497c401b800e075c09d80670092001c008813b007200cc10d802f04662494000850b0035004609d80070042029c00f8047008200ec0088067007a57a414c8415046500fe4968b0711da2a6a01ec0070022019c021800700220104033803d082a2b5201ec03d00220f14020804706320084053801f045e009c105803e808f001c02381d70022012620a8adc808f00440a84041800e004409d80670082010e20a89248083004401e8035007e04ec0338131000238a4285802f800e0b9c0174021802204ec003802100cd00fe00380110276046c033403d800e00440328ad88077001ca46813b0022105403340358276001c10d401387fa0062008c13b000e0a3406a8415278a001c14680d512c2004411b8c2480230a34987899d05ce004c1dd8010805b03641544023888e112c0f040178472007a009c0db17ce06e4615400785ca005c0028007034e3f5c00980231bc219f4a20402380463f5c00281f08047069c09d82eb0775005e1758023002e069c7eb89708047008c0d38017027600b42048c2a805b00ec011c017001e08e40eb81a7013e0a3401e40178276008c01a840900ce0a3401a80230276005c2048960802f005c0eb813b1fae0ea200bc0170a16008c0168035000a04ec204806702be0be422a8ef4805b00d401181d7027600b201dc13b051a10240334035801e075c04f8d17002e003c072850b06d2008c09d85e3006a20d4416812b089a0e4c65e930b104a42a42a995ff107500d600780c68047003c0eb8fd7003200d4011810a806b00640eb959680473f5c00c80170276008c0338927157e04c4285820b07260db414882850e821cfc45f8a7d0d7e1c1c11782d5091200d2011cfd70269005e1778fd7202a003c0eb8017019e027a00bc13b0812331a005c005034e04ec2ad803b0046485401d839f001e156c0058607002e027c018c41515b1005e146803a8017156c01d84b70082002c0d48017051a00c200bc2dd08b1002e01f800f1fae156c7f984b70c0e09e402180470016005c443809f10de057c11640179fe609e409d8fd7002e04bc5748d1502be367a023c55b0ac600fc0078fd7111e08f468e404387ae156c18d40418ab6516a01fc0230ab6485401d403d9696003c41e403b8ab600ec007813b034e20f4615803d1fae102400c403d827630ac007811b107900ee011855b034e2d2a011c023007a156c0d38aa0804700f42b1855b0aa608e430383c50046069c01d900c807b0a3414985630ab6181c2a98239034e310c503901100774a24af287b3035654cc2e88da28073029c00f4033882a077a016c4091a05000e1128002803702bc001400f817e000a003c0b5000500160c280028003000c0c2813b0002069c0028751039d00160d390810003069c009948d03ae04ec00080072b0200b40028039001e006c1fe90a68037001c00784152111003e09d93c4800f04ec9e280030276075c0008007294a0cc4181957f017a029c0d380332786000c0eb81a70276000400394a50662003c181957f017a029c00d400f92120ff406a800f2cb9006e0d3821d03ae006c21e83fd2a09006e01d844d1b6e39b471c83fd00c601cc0418659003500ee00c84811b6e39b471c806300e63fc400d4033843a075c008803300ea0ff44848e6b1b6a3d0c01d818d0ee900ee7a28db5032a3b3a019c21d049e39ac7a183e305fd001e0d3813b00da001c0268f9b191e00cc3f74039860a01aa019c8bd0381001e000802d000e0c14b214007834e075c042817b000d0006016813b034e0004467834706f20dd40bd84e8800300b40d3813b043a00cc000803b1fe628a4122803900cd00ee13594ac8003075c10e8033049e000403a824500730a4c048403380663d141218db4806709841448db8805b04ec016948d048a4f12016c003027602fcac081d7005a0c14a52806b00da137a016c003027602fc0d3802d06620b84a68402d800604ec0eb80bf2b0255fc0a4800305ce0ca40d3821d017e04ec0eb8bb3005a03943fb803f020e39747688e2b090205141b183e30e5500b600180bf02762ecc19481a7043a) (ReplayFast.packedGroup 4 0x3c06a800d094e142c001821d0fde229c00d8293002a004c09d93c507fa091400c80890d72280c015817b0041004e00384a70e8e0a4c45387ef001e238c06a801d0962280c38582f1010a000417d86ef027610641d693c501e60f2c01193d48007004c016800d0a1600440078003039258f46c9400381c206d4008800f0006075c0d8867d039a37e46ba8c65031204048694013801a00b400b92ff00260acc97940138a16155c90494ff0e1a067c39b9060801b00b400b8011001e075c009800d0052009448388bb226e038c25a82df25e605fc4e385890ba208542ab801e80532e5c1a68210804b004c006802d002e0044007802500522fa2012d13701c6267425a8bed17d62cec2e8827480273f4c3f788a7226e0052006c00d172e0ebc25a400d805a003400984ff0276309c0718cc6802700b400b8011001e04ec6638b43226e038c25a8c29184e1744012400d800e0d3c1c9802f00260bc40088017005a00bc23f800f03ae003433e8021021201140058f211e3e323c4c0400d800e0032009c007002200b4017847f01aa003c10a84ff186219f40108012805f001c07880d4805b40a4840805e804f000407c4021860a0cc46c982e11b65006e3a389c900b63b4a00bc02703ae005c59080111f122c3c2858021001e006c0d881ce8037)) (q (ReplayFast.packedGroup 3 0x4044159801729da0a3407184b50276310c5f78c3d0b9e002c004c0c100110006003800326aa516c80882b300223fcc6988017001e00340af828d1696310c2f28229093200748cd8c3d0e1600046468418801b000c9aa945b20220acc0088ff3002e003c5378aa1078a06bc0138b128007005c0168003051a00341e285570026142c07491748027000c146800d078a00b4008800f0026241c50d80e300b2271a009c01700060a3400683c50aae00b4008800f0026038c0bf82688027004400b8003051a003c53482a3004e00fa006c003116a00b484088b5002e004400788e3054623b40138a108007001c01680170022) (q (ReplayFast.packedGroup 1 0x516c9aa8001000e26744384007800e0004001935528b64044159801700162c2c1e28ac701c612d409d8b130632173c004400b800e0004001935528b6) (ReplayFast.packedGroup 0 0xd380050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33600 : (runProg 6 (evenMask 217) (s33600,get4 s33600 0) p33600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h64 h66 h69 h84 h90 h96 h98 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s33600 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4781,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1187,(R Z5241 u96 96),Z1187,Z1187⟩,⟨(R u44 Z2245 44),(R Z5614 u96 96),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u128 Z3104 128),(R (R Z6946 u70 70) u82 82),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R Z461 u2 2),Z4887,(R Z461 u2 2),(R Z461 u2 2)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5333 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u44 Z2459 44),Z5690,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3500,Z7326,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5060 u84 84) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1796,(R Z5400 u90 90),Z1796,Z1796⟩,⟨Z2674,Z5793,Z2674,Z2674⟩,⟨Z3756,Z7581,Z3756,Z3756⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5137 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u71 Z2021 71),Z5500,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2863,(R (R Z6754 u28 28) u68 68),Z2863,Z2863⟩,⟨Z4239,Z7790,Z4239,Z4239⟩⟩⟩,⟨⟨⟨Z166,(R Z4800 u96 96),Z166,Z166⟩,⟨(R Z1232 u96 96),Z5269,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u44 Z2261 44),(R Z5630 u96 96),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z7051 u74 74),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R Z4914 u84 84),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨Z1558,(R (R Z5349 u90 90) u96 96),Z1558,Z1558⟩,⟨(R u121 Z2538 121),Z5711,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3550,(R Z7434 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5076 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 Z1835 44),(R Z5416 u90 90),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2697,Z5814,Z2697,Z2697⟩,⟨Z3803,Z7632,Z3803,Z3803⟩⟩,⟨⟨Z1044,(R Z5162 u84 84),Z1044,Z1044⟩,⟨Z2056,(R Z5520 u96 96),Z2056,Z2056⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z6805 u68 68) u82 82),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4391⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4837 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1365 u28 28),Z5291,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5646 u96 96),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3359,(R (R Z7134 u28 28) u74 74),Z3359,Z3359⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R Z4944 u90 90),(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨(R Z1600 u96 96),(R Z5366 u90 90),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2629,Z5751,Z2629,Z2629⟩,⟨Z3620,(R (R Z7491 u28 28) u82 82),Z3620,Z3620⟩⟩,⟨⟨Z797,(R Z5096 u84 84),Z797,Z797⟩,⟨Z1905,(R Z5435 u96 96),Z1905,Z1905⟩,⟨(R Z2745 u61 61),Z5846,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3832,Z7703,Z3832,Z3832⟩⟩,⟨⟨(R u30 Z1087 30),(R Z5190 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2080,Z5572,Z2080,Z2080⟩,⟨(R u57 Z2945 57),(R (R Z6843 u28 28) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4539⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4864,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1393,(R Z5317 u90 90),Z1393,Z1393⟩,⟨Z2426,Z5671,Z2426,Z2426⟩,⟨Z3425,Z7216,Z3425,Z3425⟩⟩,⟨⟨Z652,(R Z4984 u96 96),Z652,Z652⟩,⟨(R u98 (R u66 Z1751 66) 98),(R Z5383 u90 90),(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,⟨Z2657,Z5774,Z2657,Z2657⟩,⟨Z3691,(R (R Z7529 u28 28) u82 82),Z3691,Z3691⟩⟩,⟨⟨Z882,(R (R Z5120 u84 84) u96 96),Z882,Z882⟩,⟨(R u7 Z1984 7),Z5454,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2834,Z5871,Z2834,Z2834⟩,⟨Z3882,(R Z7754 u28 28),Z3882,Z3882⟩⟩,⟨⟨(R u7 Z1146 7),(R Z5207 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2194 44),(R Z5598 u96 96),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z3029 57),(R (R (R Z6887 u70 70) u74 74) u82 82),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4787 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1197,(R Z5245 u96 96),Z1197,Z1197⟩,⟨(R u44 Z2249 44),(R Z5618 u96 96),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3231,(R Z6969 u70 70),Z3231,Z3231⟩⟩,⟨⟨Z503,Z4892,Z503,Z503⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5337 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5696,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3506,Z7337,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z720 7),(R Z5064 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z5404 u90 90),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2678,Z5798,Z2678,Z2678⟩,⟨Z3763,(R Z7591 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z974,(R Z5144 u84 84),Z974,Z974⟩,⟨Z2030,Z5508,Z2030,Z2030⟩,⟨Z2872,(R (R Z6779 u68 68) u82 82),Z2872,Z2872⟩,⟨(R Z4275 u90 90),Z7825,(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4819,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1239 57),Z5274,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2306,(R Z5634 u96 96),Z2306,Z2306⟩,⟨(R u128 (R Z3315 u96 96) 128),(R Z7080 u74 74),(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨Z547,Z4925,Z547,Z547⟩,⟨Z1569,(R Z5353 u90 90),Z1569,Z1569⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),Z5719,(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,⟨Z3570,(R Z7446 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z761,(R (R Z5080 u84 84) u90 90),Z761,Z761⟩,⟨(R u98 Z1845 98),Z5421,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2704,Z5820,Z2704,Z2704⟩,⟨Z3818,(R Z7649 u28 28),Z3818,Z3818⟩⟩,⟨⟨Z1053,(R Z5172 u84 84),Z1053,Z1053⟩,⟨Z2061,Z5527,Z2061,Z2061⟩,⟨(R u128 Z2909 128),(R Z6811 u68 68),(R u128 Z2909 128),(R u128 Z2909 128)⟩,(R Z4435 u96 96)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4842,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1372,Z5296,Z1372,Z1372⟩,⟨Z2402,(R Z5650 u96 96),Z2402,Z2402⟩,⟨Z3380,(R Z7153 u74 74),Z3380,Z3380⟩⟩,⟨⟨Z599,(R Z4948 u90 90),Z599,Z599⟩,⟨(R Z1604 u96 96),(R Z5371 u90 90),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2635,Z5756,Z2635,Z2635⟩,⟨Z3647,(R (R Z7502 u28 28) u82 82),Z3647,Z3647⟩⟩,⟨⟨(R Z807 u96 96),(R Z5105 u84 84),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R Z1921 u69 69),(R Z5439 u96 96),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2764,Z5851,Z2764,Z2764⟩,⟨Z3854,Z7732,Z3854,Z3854⟩⟩,⟨⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z5195 u90 90) u96 96),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R u57 Z2086 57),Z5586,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),(R Z6851 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4647⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4869,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5321 u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2433,Z5676,Z2433,Z2433⟩,⟨Z3441,(R Z7238 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z657,(R Z4988 u96 96),Z657,Z657⟩,⟨(R u98 Z1755 98),(R Z5387 u90 90),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2662,Z5778,Z2662,Z2662⟩,⟨Z3708,(R Z7537 u82 82),Z3708,Z3708⟩⟩,⟨⟨Z922,(R (R Z5124 u84 84) u96 96),Z922,Z922⟩,⟨(R u7 Z1992 7),Z5471,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2847,(R (R (R Z6717 u68 68) u70 70) u82 82),Z2847,Z2847⟩,⟨Z3886,(R Z7760 u28 28),Z3886,Z3886⟩⟩,⟨⟨(R u71 Z1161 71),Z5216,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,(R Z5602 u96 96),Z2207,Z2207⟩,⟨(R u57 Z3034 57),(R (R (R Z6891 u28 28) u70 70) u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4751 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4791 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1205,Z5250,Z1205,Z1205⟩,⟨(R u44 Z2253 44),(R Z5622 u96 96),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6994 u28 28) u70 70),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z518,Z4899,Z518,Z518⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5341 u90 90) u96 96),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u128 Z2500 128),Z5700,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3517,Z7365,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z733 71),(R Z5068 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z5408 u90 90),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2682,Z5802,Z2682,Z2682⟩,⟨Z3780,(R Z7596 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z982,(R Z5152 u84 84),Z982,Z982⟩,⟨Z2042,(R Z5512 u96 96),Z2042,Z2042⟩,⟨Z2876,(R Z6791 u68 68),Z2876,Z2876⟩,⟨(R Z4299 u90 90),Z7848,(R Z4299 u90 90),(R Z4299 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4829 u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),Z5278,(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R (R Z1282 u73 73) u81 81) u90 90)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5638 u96 96),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3333,(R (R Z7097 u28 28) u74 74),Z3333,Z3333⟩⟩,⟨⟨(R u44 Z553 44),Z4932,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1578,(R Z5357 u90 90),Z1578,Z1578⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),Z5735,(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,⟨Z3606,Z7456,Z3606,Z3606⟩⟩,⟨⟨Z777,(R (R Z5084 u84 84) u90 90),Z777,Z777⟩,⟨(R (R Z1869 u68 68) u108 108),Z5425,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2717 u84 84),Z5837,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3824,(R Z7690 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R (R Z1072 u69 69) u81 81),(R Z5179 u84 84),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z2072,Z5543,Z2072,Z2072⟩,⟨(R u128 Z2913 128),(R Z6830 u68 68),(R u128 Z2913 128),(R u128 Z2913 128)⟩,(R Z4447 u96 96)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4846,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1381,Z5302,Z1381,Z1381⟩,⟨Z2409,Z5659,Z2409,Z2409⟩,⟨Z3386,Z7182,Z3386,Z3386⟩⟩,⟨⟨Z625,(R Z4953 u96 96),Z625,Z625⟩,⟨Z1614,(R Z5375 u90 90),Z1614,Z1614⟩,⟨Z2645,Z5760,Z2645,Z2645⟩,⟨Z3663,(R Z7519 u82 82),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z814 1),(R Z5109 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1928,Z5444,Z1928,Z1928⟩,⟨(R (R Z2770 u118 118) u125 125),Z5855,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3861,(R Z7738 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z1129,(R Z5199 u90 90),Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R Z5590 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2962 121),(R Z6866 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4679⟩⟩,⟨⟨⟨(R (R Z386 u68 68) u70 70),Z4874,(R (R Z386 u68 68) u70 70),(R (R Z386 u68 68) u70 70)⟩,⟨(R u30 Z1449 30),(R Z5325 u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2440,Z5680,Z2440,Z2440⟩,⟨Z3469,(R Z7250 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u30 Z669 30),Z5033,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z5391 u90 90),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2666,Z5782,Z2666,Z2666⟩,⟨Z3735,(R Z7554 u82 82),Z3735,Z3735⟩⟩,⟨⟨Z938,(R Z5128 u84 84),Z938,Z938⟩,⟨(R u7 Z1997 7),Z5480,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2851,(R (R Z6733 u68 68) u74 74),Z2851,Z2851⟩,⟨(R Z4071 u96 96),(R Z7767 u28 28),(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩,⟨⟨(R u71 Z1169 71),Z5229,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2233,(R Z5606 u96 96),Z2233,Z2233⟩,⟨(R u121 Z3055 121),(R (R Z6896 u70 70) u74 74),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4762 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),(R Z4795 u90 90),(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1224,Z5257,Z1224,Z1224⟩,⟨(R u44 Z2257 44),(R Z5626 u96 96),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3257,(R Z7028 u70 70),Z3257,Z3257⟩⟩,⟨⟨Z529,(R Z4904 u84 84),Z529,Z529⟩,⟨Z1553,(R (R Z5345 u90 90) u96 96),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z5704,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,(R Z7409 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z742 71),(R Z5072 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,(R Z5412 u90 90),Z1825,Z1825⟩,⟨Z2686,Z5806,Z2686,Z2686⟩,⟨Z3786,Z7603,Z3786,Z3786⟩⟩,⟨⟨(R Z992 u28 28),(R Z5157 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2052,(R Z5516 u96 96),Z2052,Z2052⟩,⟨Z2885,(R (R Z6799 u68 68) u82 82),Z2885,Z2885⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4833 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1341,Z5285,Z1341,Z1341⟩,⟨Z2334,(R Z5642 u96 96),Z2334,Z2334⟩,⟨Z3352,(R Z7125 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u44 Z561 44),(R Z4940 u90 90),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1592,(R Z5361 u90 90),Z1592,Z1592⟩,⟨Z2619,Z5742,Z2619,Z2619⟩,⟨Z3613,Z7481,Z3613,Z3613⟩⟩,⟨⟨Z785,(R Z5088 u84 84),Z785,Z785⟩,⟨Z1895,(R Z5431 u96 96),Z1895,Z1895⟩,⟨(R (R Z2740 u54 54) u61 61),Z5841,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3828,(R Z7695 u28 28),Z3828,Z3828⟩⟩,⟨⟨(R u30 Z1078 30),(R Z5183 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2076,Z5552,Z2076,Z2076⟩,⟨(R u128 Z2924 128),(R Z6837 u68 68),(R u128 Z2924 128),(R u128 Z2924 128)⟩,(R Z4463 u96 96)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4858,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1389,(R Z5313 u90 90),Z1389,Z1389⟩,⟨Z2422,Z5667,Z2422,Z2422⟩,⟨Z3413,Z7200,Z3413,Z3413⟩⟩,⟨⟨Z641,(R Z4980 u96 96),Z641,Z641⟩,⟨(R u1 Z1674 1),(R Z5379 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2651,Z5770,Z2651,Z2651⟩,⟨Z3675,(R (R Z7524 u28 28) u82 82),Z3675,Z3675⟩⟩,⟨⟨Z868,(R (R Z5116 u84 84) u96 96),Z868,Z868⟩,⟨(R u98 Z1951 98),Z5450,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2828,Z5860,Z2828,Z2828⟩,⟨Z3868,(R Z7749 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u7 Z1139 7),(R Z5203 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z5594 u96 96),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨(R u57 Z3019 57),(R Z6883 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4727⟩⟩,⟨⟨⟨Z452,Z4883,Z452,Z452⟩,⟨Z1487,(R Z5329 u90 90),Z1487,Z1487⟩,⟨Z2450,Z5686,Z2450,Z2450⟩,⟨Z3475,(R Z7297 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),Z5041,(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110)⟩,⟨Z1788,(R Z5396 u90 90),Z1788,Z1788⟩,⟨Z2670,Z5786,Z2670,Z2670⟩,⟨Z3750,(R Z7568 u28 28),Z3750,Z3750⟩⟩,⟨⟨Z961,(R Z5133 u84 84),Z961,Z961⟩,⟨(R u71 Z2013 71),Z5493,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2856,(R (R Z6746 u68 68) u74 74),Z2856,Z2856⟩,⟨(R Z4187 u84 84),Z7781,(R Z4187 u84 84),(R Z4187 u84 84)⟩⟩,⟨⟨(R u71 Z1175 71),(R Z5237 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2239 u108 108),(R Z5610 u96 96),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u121 Z3059 121),(R Z6920 u70 70),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4772⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4784 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1189,(R Z5242 u96 96),Z1189,Z1189⟩,⟨(R u44 Z2246 44),(R Z5615 u96 96),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u128 Z3115 128),(R (R (R Z6949 u28 28) u70 70) u82 82),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R Z462 u2 2),Z4888,(R Z462 u2 2),(R Z462 u2 2)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5334 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u44 Z2461 44),Z5691,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3501,Z7327,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z714 7),(R Z5061 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1797,(R Z5401 u90 90),Z1797,Z1797⟩,⟨Z2675,Z5794,Z2675,Z2675⟩,⟨Z3757,Z7586,Z3757,Z3757⟩⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R Z5139 u84 84),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R u71 Z2022 71),Z5502,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2864,(R Z6759 u68 68),Z2864,Z2864⟩,⟨(R Z4259 u90 90),Z7794,(R Z4259 u90 90),(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4806,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5270,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u44 Z2262 44),(R Z5631 u96 96),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7063 u74 74),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R Z544 u67 67),(R Z4915 u84 84),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1560,(R (R Z5350 u90 90) u96 96),Z1560,Z1560⟩,⟨(R u121 Z2544 121),Z5712,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3551,Z7439,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5077 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1836 44),(R Z5417 u90 90),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2698,Z5815,Z2698,Z2698⟩,⟨Z3805,(R Z7633 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z1046,(R Z5164 u84 84),Z1046,Z1046⟩,⟨Z2057,Z5522,Z2057,Z2057⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6807 u68 68),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4421 u96 96)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4838,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1368,Z5292,Z1368,Z1368⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5647 u96 96),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3373,(R (R Z7136 u28 28) u74 74),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z596 u68 68) u74 74) u108 108),(R Z4945 u90 90),(R (R (R Z596 u68 68) u74 74) u108 108),(R (R (R Z596 u68 68) u74 74) u108 108)⟩,⟨(R Z1601 u96 96),(R Z5367 u90 90),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2630,Z5752,Z2630,Z2630⟩,⟨Z3642,(R Z7494 u82 82),Z3642,Z3642⟩⟩,⟨⟨Z799,(R Z5101 u84 84),Z799,Z799⟩,⟨Z1911,(R Z5436 u96 96),Z1911,Z1911⟩,⟨Z2757,Z5847,Z2757,Z2757⟩,⟨Z3833,Z7724,Z3833,Z3833⟩⟩,⟨⟨Z1088,(R Z5191 u84 84),Z1088,Z1088⟩,⟨Z2081,Z5574,Z2081,Z2081⟩,⟨(R u57 Z2946 57),(R (R Z6845 u28 28) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4551⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4865,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1430,(R Z5318 u90 90),Z1430,Z1430⟩,⟨Z2427,Z5672,Z2427,Z2427⟩,⟨Z3427,(R Z7217 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z653,(R Z4985 u96 96),Z653,Z653⟩,⟨(R u98 Z1752 98),(R Z5384 u90 90),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2658,Z5775,Z2658,Z2658⟩,⟨Z3692,(R (R Z7530 u28 28) u82 82),Z3692,Z3692⟩⟩,⟨⟨(R Z885 u2 2),(R (R Z5121 u84 84) u96 96),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u7 Z1986 7),Z5462,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2836,(R (R (R Z6713 u68 68) u70 70) u74 74),Z2836,Z2836⟩,⟨Z3883,(R Z7756 u28 28),Z3883,Z3883⟩⟩,⟨⟨(R u7 Z1148 7),(R Z5209 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2196 44),(R Z5599 u96 96),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u57 Z3030 57),(R (R Z6888 u70 70) u74 74),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4788 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1200,(R Z5246 u96 96),Z1200,Z1200⟩,⟨(R u44 Z2250 44),(R Z5619 u96 96),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6972 u28 28) u70 70),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z514,Z4893,Z514,Z514⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5338 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u128 Z2488 128),Z5697,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3509,Z7347,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z722 7),(R Z5065 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z5405 u90 90),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2679,Z5799,Z2679,Z2679⟩,⟨Z3775,(R Z7592 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z976,(R Z5148 u84 84),Z976,Z976⟩,⟨Z2033,(R Z5509 u96 96),Z2033,Z2033⟩,⟨Z2873,(R Z6780 u68 68),Z2873,Z2873⟩,⟨(R Z4283 u90 90),Z7834,(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z4826 u96 96),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u57 Z1242 57),Z5275,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,(R Z5635 u96 96),Z2310,Z2310⟩,⟨Z3318,(R (R Z7084 u74 74) u82 82),Z3318,Z3318⟩⟩,⟨⟨Z548,Z4927,Z548,Z548⟩,⟨Z1571,(R Z5354 u90 90),Z1571,Z1571⟩,⟨(R (R Z2582 u54 54) u58 58),Z5722,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3572,(R Z7447 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z770,(R (R Z5081 u84 84) u90 90),Z770,Z770⟩,⟨(R u98 Z1847 98),Z5422,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2706,Z5821,Z2706,Z2706⟩,⟨Z3821,Z7676,Z3821,Z3821⟩⟩,⟨⟨Z1058,(R Z5173 u84 84),Z1058,Z1058⟩,⟨Z2062,Z5531,Z2062,Z2062⟩,⟨Z2910,(R Z6816 u68 68),Z2910,Z2910⟩,(R Z4439 u96 96)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4843,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1373,Z5297,Z1373,Z1373⟩,⟨Z2404,(R Z5651 u96 96),Z2404,Z2404⟩,⟨Z3382,(R Z7164 u74 74),Z3382,Z3382⟩⟩,⟨⟨Z615,(R Z4949 u90 90),Z615,Z615⟩,⟨Z1605,(R Z5372 u90 90),Z1605,Z1605⟩,⟨Z2637,Z5757,Z2637,Z2637⟩,⟨Z3649,(R (R Z7512 u28 28) u82 82),Z3649,Z3649⟩⟩,⟨⟨(R Z808 u96 96),(R Z5106 u84 84),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z5440 u96 96),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R Z2766 u118 118) u125 125),Z5852,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3858,(R Z7734 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R (R (R Z1126 u70 70) u94 94) u118 118),(R Z5196 u90 90),(R (R (R Z1126 u70 70) u94 94) u118 118),(R (R (R Z1126 u70 70) u94 94) u118 118)⟩,⟨(R u57 Z2089 57),(R Z5587 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),(R Z6853 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4651⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4870,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5322 u90 90),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2434,Z5677,Z2434,Z2434⟩,⟨Z3443,Z7243,Z3443,Z3443⟩⟩,⟨⟨(R u30 Z660 30),(R Z4989 u96 96),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u98 (R u66 Z1756 66) 98),(R Z5388 u90 90),(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,⟨Z2663,Z5779,Z2663,Z2663⟩,⟨Z3713,(R Z7547 u82 82),Z3713,Z3713⟩⟩,⟨⟨Z924,(R (R Z5125 u84 84) u96 96),Z924,Z924⟩,⟨(R u7 Z1993 7),Z5472,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2848,(R (R Z6718 u68 68) u70 70),Z2848,Z2848⟩,⟨(R Z3979 u84 84),(R Z7761 u28 28),(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩,⟨⟨(R u71 Z1163 71),Z5218,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2226,(R Z5603 u96 96),Z2226,Z2226⟩,⟨(R u121 Z3046 121),(R (R Z6892 u70 70) u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4752 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4792 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1206,Z5251,Z1206,Z1206⟩,⟨(R u44 Z2254 44),(R Z5623 u96 96),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u128 Z3245 128),(R (R Z6996 u28 28) u70 70),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z519,Z4900,Z519,Z519⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5342 u90 90) u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2502 u108 108) u110 110),Z5701,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3519,Z7377,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z736 71),(R Z5069 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1818,(R Z5409 u90 90),Z1818,Z1818⟩,⟨Z2683,Z5803,Z2683,Z2683⟩,⟨Z3782,Z7598,Z3782,Z3782⟩⟩,⟨⟨Z983,(R Z5153 u84 84),Z983,Z983⟩,⟨Z2044,(R Z5513 u96 96),Z2044,Z2044⟩,⟨Z2877,(R (R Z6793 u68 68) u82 82),Z2877,Z2877⟩,(R Z4303 u90 90)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4830 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 Z1293 30),Z5279,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5639 u96 96),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3335,(R Z7102 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R u44 Z555 44),(R Z4937 u90 90),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1579,(R Z5358 u90 90),Z1579,Z1579⟩,⟨(R u98 Z2589 98),Z5738,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3609,Z7458,Z3609,Z3609⟩⟩,⟨⟨Z779,(R (R Z5085 u84 84) u90 90),Z779,Z779⟩,⟨Z1871,Z5426,Z1871,Z1871⟩,⟨(R Z2718 u84 84),Z5838,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3825,(R Z7691 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R Z5180 u84 84),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z2073,Z5544,Z2073,Z2073⟩,⟨Z2914,(R Z6832 u68 68),Z2914,Z2914⟩,(R Z4451 u96 96)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4847,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1384,Z5304,Z1384,Z1384⟩,⟨Z2411,Z5663,Z2411,Z2411⟩,⟨Z3388,(R Z7192 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z628,(R Z4966 u96 96),Z628,Z628⟩,⟨(R u30 Z1620 30),(R Z5376 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2646,Z5764,Z2646,Z2646⟩,⟨Z3671,(R Z7520 u82 82),Z3671,Z3671⟩⟩,⟨⟨(R u1 Z817 1),(R Z5112 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z5447,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z2825,Z5856,Z2825,Z2825⟩,⟨Z3862,(R Z7739 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R u7 Z1132 7),(R Z5200 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),(R Z5591 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2963 121),(R Z6867 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4683⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4875,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,(R Z5326 u90 90),Z1461,Z1461⟩,⟨Z2444,Z5681,Z2444,Z2444⟩,⟨Z3470,(R Z7254 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z5036,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1765,(R Z5393 u90 90),Z1765,Z1765⟩,⟨Z2667,Z5783,Z2667,Z2667⟩,⟨Z3737,(R Z7558 u82 82),Z3737,Z3737⟩⟩,⟨⟨Z940,(R Z5130 u84 84),Z940,Z940⟩,⟨(R u71 Z2007 71),Z5489,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2852,(R (R Z6735 u68 68) u74 74),Z2852,Z2852⟩,⟨Z4107,(R Z7768 u28 28),Z4107,Z4107⟩⟩,⟨⟨(R u71 Z1171 71),Z5230,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2236 u108 108),(R Z5607 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 Z3056 121),(R (R Z6898 u70 70) u74 74),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4765 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u2 2),(R Z4796 u90 90),(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5261,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u44 Z2258 44),(R Z5627 u96 96),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R Z3263 u125 125),(R Z7042 u74 74),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z538,(R (R Z4905 u84 84) u90 90),Z538,Z538⟩,⟨Z1554,(R (R Z5346 u90 90) u96 96),Z1554,Z1554⟩,⟨(R u57 Z2515 57),Z5705,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3545,(R Z7413 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5073 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u44 Z1826 44),(R Z5413 u90 90),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2693,Z5810,Z2693,Z2693⟩,⟨Z3787,Z7604,Z3787,Z3787⟩⟩,⟨⟨(R Z994 u28 28),(R Z5158 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2053,(R Z5517 u96 96),Z2053,Z2053⟩,⟨Z2888,(R (R Z6801 u68 68) u82 82),Z2888,Z2888⟩,(R Z4319 u96 96)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4834 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1358,Z5286,Z1358,Z1358⟩,⟨Z2336,(R Z5643 u96 96),Z2336,Z2336⟩,⟨Z3353,(R Z7126 u74 74),Z3353,Z3353⟩⟩,⟨⟨(R u44 Z564 44),(R Z4941 u90 90),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1595,(R Z5362 u90 90),Z1595,Z1595⟩,⟨Z2620,Z5744,Z2620,Z2620⟩,⟨Z3615,Z7482,Z3615,Z3615⟩⟩,⟨⟨Z788,(R (R Z5089 u84 84) u96 96),Z788,Z788⟩,⟨Z1897,(R Z5432 u96 96),Z1897,Z1897⟩,⟨(R (R Z2741 u54 54) u61 61),Z5842,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3829,(R Z7696 u28 28),Z3829,Z3829⟩⟩,⟨⟨Z1079,(R Z5184 u84 84),Z1079,Z1079⟩,⟨Z2077,Z5558,Z2077,Z2077⟩,⟨(R Z2927 u118 118),(R Z6838 u68 68),(R Z2927 u118 118),(R Z2927 u118 118)⟩,(R Z4467 u96 96)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4859,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1390,(R (R Z5314 u90 90) u96 96),Z1390,Z1390⟩,⟨Z2423,Z5668,Z2423,Z2423⟩,⟨Z3415,(R Z7202 u82 82),Z3415,Z3415⟩⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z4981 u96 96),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R u1 Z1675 1),(R Z5380 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2652,Z5771,Z2652,Z2652⟩,⟨Z3677,(R (R Z7525 u28 28) u82 82),Z3677,Z3677⟩⟩,⟨⟨Z875,(R (R Z5117 u84 84) u96 96),Z875,Z875⟩,⟨(R (R (R Z1974 u70 70) u110 110) u118 118),Z5451,(R (R (R Z1974 u70 70) u110 110) u118 118),(R (R (R Z1974 u70 70) u110 110) u118 118)⟩,⟨Z2830,Z5861,Z2830,Z2830⟩,⟨Z3875,(R Z7751 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u7 Z1141 7),(R Z5204 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R (R Z2185 u74 74) u108 108) u110 110) u122 122),(R Z5595 u96 96),(R (R (R (R Z2185 u74 74) u108 108) u110 110) u122 122),(R (R (R (R Z2185 u74 74) u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3020 57),(R (R Z6884 u70 70) u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4734⟩⟩,⟨⟨⟨Z453,Z4884,Z453,Z453⟩,⟨Z1490,(R Z5330 u90 90),Z1490,Z1490⟩,⟨Z2451,Z5687,Z2451,Z2451⟩,⟨Z3489,Z7302,Z3489,Z3489⟩⟩,⟨⟨Z705,Z5044,Z705,Z705⟩,⟨Z1789,(R Z5397 u90 90),Z1789,Z1789⟩,⟨Z2671,Z5787,Z2671,Z2671⟩,⟨Z3752,Z7572,Z3752,Z3752⟩⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R Z5134 u84 84),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,⟨(R u71 Z2016 71),Z5496,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2857,(R (R Z6750 u68 68) u82 82),Z2857,Z2857⟩,⟨(R Z4189 u90 90),Z7782,(R Z4189 u90 90),(R Z4189 u90 90)⟩⟩,⟨⟨Z1177,(R Z5238 u96 96),Z1177,Z1177⟩,⟨(R Z2240 u108 108),(R Z5611 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u121 Z3060 121),(R Z6926 u70 70),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4785 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1193,(R Z5243 u96 96),Z1193,Z1193⟩,⟨(R u44 Z2247 44),(R Z5616 u96 96),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z6957 u70 70) u82 82),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z493,Z4889,Z493,Z493⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5335 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2463,Z5692,Z2463,Z2463⟩,⟨Z3503,(R Z7333 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R Z5062 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1799,(R Z5402 u90 90),Z1799,Z1799⟩,⟨Z2676,Z5796,Z2676,Z2676⟩,⟨Z3759,(R Z7588 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z971,(R Z5141 u84 84),Z971,Z971⟩,⟨(R u71 Z2023 71),Z5504,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2868,(R Z6762 u68 68),Z2868,Z2868⟩,⟨(R (R Z4261 u90 90) u96 96),Z7796,(R (R Z4261 u90 90) u96 96),(R (R Z4261 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4813 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5271,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u44 Z2267 44),(R Z5632 u96 96),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R u128 (R u126 Z3302 126) 128),(R (R Z7072 u28 28) u74 74),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R (R Z545 u67 67) u73 73),(R Z4921 u90 90),(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨Z1563,(R (R Z5351 u90 90) u96 96),Z1563,Z1563⟩,⟨(R (R Z2556 u81 81) u97 97),Z5714,(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨Z3568,Z7442,Z3568,Z3568⟩⟩,⟨⟨Z754,(R (R Z5078 u84 84) u90 90),Z754,Z754⟩,⟨Z1837,Z5419,Z1837,Z1837⟩,⟨Z2700,Z5816,Z2700,Z2700⟩,⟨Z3806,Z7636,Z3806,Z3806⟩⟩,⟨⟨Z1049,(R Z5166 u84 84),Z1049,Z1049⟩,⟨Z2058,Z5523,Z2058,Z2058⟩,⟨(R Z2903 u64 64),(R (R Z6808 u28 28) u68 68),(R Z2903 u64 64),(R Z2903 u64 64)⟩,(R Z4423 u96 96)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4839,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1369,Z5293,Z1369,Z1369⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5648 u96 96),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3375,(R Z7140 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R (R Z597 u68 68) u108 108),(R Z4946 u90 90),(R (R Z597 u68 68) u108 108),(R (R Z597 u68 68) u108 108)⟩,⟨(R Z1602 u96 96),(R Z5369 u90 90),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2632,Z5754,Z2632,Z2632⟩,⟨Z3644,(R Z7499 u82 82),Z3644,Z3644⟩⟩,⟨⟨Z802,(R (R Z5102 u84 84) u96 96),Z802,Z802⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z5437 u96 96),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2758,Z5848,Z2758,Z2758⟩,⟨Z3835,Z7725,Z3835,Z3835⟩⟩,⟨⟨(R u30 Z1090 30),(R Z5193 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2082,Z5576,Z2082,Z2082⟩,⟨(R u57 Z2947 57),(R (R Z6846 u28 28) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4567⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4866,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5319 u90 90),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2428,Z5673,Z2428,Z2428⟩,⟨Z3428,Z7222,Z3428,Z3428⟩⟩,⟨⟨Z654,(R Z4986 u96 96),Z654,Z654⟩,⟨(R u98 (R u66 Z1753 66) 98),(R Z5385 u90 90),(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,⟨Z2660,Z5776,Z2660,Z2660⟩,⟨Z3694,(R Z7534 u82 82),Z3694,Z3694⟩⟩,⟨⟨(R Z887 u2 2),(R (R Z5122 u84 84) u96 96),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u7 Z1987 7),Z5466,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2839,(R (R Z6715 u68 68) u70 70),Z2839,Z2839⟩,⟨Z3884,(R Z7757 u28 28),Z3884,Z3884⟩⟩,⟨⟨(R u7 Z1149 7),Z5210,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2198 44),(R Z5600 u96 96),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u57 Z3031 57),(R (R Z6889 u70 70) u74 74),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4748⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4789 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1201,Z5248,Z1201,Z1201⟩,⟨(R u44 Z2251 44),(R Z5620 u96 96),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6982 u28 28) u70 70),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z515,Z4895,Z515,Z515⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5339 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2489,Z5698,Z2489,Z2489⟩,⟨Z3512,(R Z7357 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z723 7),(R Z5066 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z5406 u90 90),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2680,Z5800,Z2680,Z2680⟩,⟨Z3776,(R Z7594 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z977,(R Z5150 u84 84),Z977,Z977⟩,⟨Z2036,(R Z5510 u96 96),Z2036,Z2036⟩,⟨Z2874,(R (R Z6783 u28 28) u68 68),Z2874,Z2874⟩,⟨(R Z4291 u90 90),Z7846,(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z4827 u96 96),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u57 Z1248 57),Z5276,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5636 u96 96),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3326,(R (R Z7090 u74 74) u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u44 Z550 44),Z4930,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1572,(R Z5355 u90 90),Z1572,Z1572⟩,⟨(R (R Z2584 u34 34) u58 58),Z5723,(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,⟨Z3575,(R Z7450 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z771,(R (R Z5082 u84 84) u90 90),Z771,Z771⟩,⟨Z1850,Z5423,Z1850,Z1850⟩,⟨(R Z2714 u84 84),Z5825,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3822,Z7679,Z3822,Z3822⟩⟩,⟨⟨Z1064,(R Z5174 u84 84),Z1064,Z1064⟩,⟨Z2070,Z5532,Z2070,Z2070⟩,⟨Z2911,(R Z6817 u68 68),Z2911,Z2911⟩,(R Z4443 u96 96)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4844,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1375,Z5298,Z1375,Z1375⟩,⟨Z2407,(R Z5652 u96 96),Z2407,Z2407⟩,⟨Z3384,(R Z7165 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z620,(R Z4950 u90 90),Z620,Z620⟩,⟨(R u30 Z1608 30),(R Z5373 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2642,Z5758,Z2642,Z2642⟩,⟨Z3651,(R Z7515 u82 82),Z3651,Z3651⟩⟩,⟨⟨(R Z809 u96 96),(R Z5107 u84 84),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z5441 u96 96),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R Z2767 u118 118) u125 125),Z5853,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3859,(R Z7735 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),(R Z5197 u90 90),(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R Z5588 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),(R Z6854 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4659⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4872,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5323 u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2438,Z5678,Z2438,Z2438⟩,⟨Z3445,Z7245,Z3445,Z3445⟩⟩,⟨⟨Z663,(R Z4990 u96 96),Z663,Z663⟩,⟨(R u98 (R u66 Z1757 66) 98),(R Z5389 u90 90),(R u98 (R u66 Z1757 66) 98),(R u98 (R u66 Z1757 66) 98)⟩,⟨Z2664,Z5780,Z2664,Z2664⟩,⟨Z3729,(R Z7549 u82 82),Z3729,Z3729⟩⟩,⟨⟨Z926,(R (R Z5126 u84 84) u96 96),Z926,Z926⟩,⟨(R u7 Z1995 7),Z5474,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2849,(R (R Z6729 u68 68) u70 70),Z2849,Z2849⟩,⟨Z4027,(R Z7762 u28 28),Z4027,Z4027⟩⟩,⟨⟨(R u71 Z1165 71),(R Z5222 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2228,(R Z5604 u96 96),Z2228,Z2228⟩,⟨(R u121 Z3047 121),(R (R Z6894 u70 70) u74 74),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4755 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z4793 u90 90),Z160,Z160⟩,⟨Z1207,Z5253,Z1207,Z1207⟩,⟨(R u44 Z2255 44),(R Z5624 u96 96),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u128 Z3246 128),(R (R Z6998 u28 28) u70 70),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z525,Z4901,Z525,Z525⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5343 u90 90) u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2507,Z5702,Z2507,Z2507⟩,⟨Z3521,Z7389,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z739 71),(R Z5070 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u44 Z1823 44),(R Z5410 u90 90),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2684,Z5804,Z2684,Z2684⟩,⟨Z3783,Z7600,Z3783,Z3783⟩⟩,⟨⟨Z986,(R Z5155 u84 84),Z986,Z986⟩,⟨Z2046,(R Z5514 u96 96),Z2046,Z2046⟩,⟨Z2878,(R (R Z6795 u68 68) u82 82),Z2878,Z2878⟩,(R Z4305 u90 90)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4831 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u30 Z1305 30),Z5282,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2321 u61 61),(R Z5640 u96 96),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3339,(R Z7105 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z557,(R Z4938 u90 90),Z557,Z557⟩,⟨Z1590,(R Z5359 u90 90),Z1590,Z1590⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),Z5740,(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩,⟨Z3610,Z7459,Z3610,Z3610⟩⟩,⟨⟨Z780,(R (R Z5086 u84 84) u90 90),Z780,Z780⟩,⟨Z1879,Z5428,Z1879,Z1879⟩,⟨Z2719,Z5839,Z2719,Z2719⟩,⟨Z3826,(R Z7692 u28 28),Z3826,Z3826⟩⟩,⟨⟨Z1076,(R Z5181 u84 84),Z1076,Z1076⟩,⟨Z2074,Z5548,Z2074,Z2074⟩,⟨(R u128 Z2922 128),(R Z6834 u68 68),(R u128 Z2922 128),(R u128 Z2922 128)⟩,(R Z4455 u96 96)⟩⟩,⟨⟨⟨Z334,Z4848,Z334,Z334⟩,⟨Z1387,Z5307,Z1387,Z1387⟩,⟨Z2413,Z5665,Z2413,Z2413⟩,⟨Z3390,Z7197,Z3390,Z3390⟩⟩,⟨⟨Z629,Z4972,Z629,Z629⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5377 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2647,Z5768,Z2647,Z2647⟩,⟨Z3672,(R Z7521 u82 82),Z3672,Z3672⟩⟩,⟨⟨(R u1 Z823 1),(R Z5114 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5448,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2826,Z5857,Z2826,Z2826⟩,⟨Z3864,(R Z7740 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R u7 Z1135 7),(R Z5201 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z5592 u96 96),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6875 u68 68),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4691⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4877,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1484,(R (R Z5327 u90 90) u96 96),Z1484,Z1484⟩,⟨Z2448,Z5683,Z2448,Z2448⟩,⟨Z3471,(R Z7256 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z702 u70 70) u94 94) u110 110),Z5037,(R (R (R Z702 u70 70) u94 94) u110 110),(R (R (R Z702 u70 70) u94 94) u110 110)⟩,⟨Z1773,(R Z5394 u90 90),Z1773,Z1773⟩,⟨Z2668,Z5784,Z2668,Z2668⟩,⟨Z3738,(R Z7564 u82 82),Z3738,Z3738⟩⟩,⟨⟨Z942,(R Z5131 u84 84),Z942,Z942⟩,⟨(R u71 Z2010 71),Z5491,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2854,(R (R Z6737 u68 68) u74 74),Z2854,Z2854⟩,⟨(R Z4131 u84 84),Z7777,(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩,⟨⟨(R u71 Z1172 71),(R Z5235 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2237 u108 108),(R Z5608 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 Z3057 121),(R (R Z6899 u70 70) u74 74),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4768 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),(R Z4797 u90 90),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5265,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u44 Z2259 44),(R Z5628 u96 96),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u128 (R u126 Z3291 126) 128),(R (R Z7043 u28 28) u74 74),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R (R Z4908 u84 84) u96 96),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨Z1556,(R (R Z5347 u90 90) u96 96),Z1556,Z1556⟩,⟨(R u57 Z2518 57),Z5706,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,Z7418,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5074 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 Z1827 44),(R Z5414 u90 90),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2694,Z5811,Z2694,Z2694⟩,⟨Z3789,Z7624,Z3789,Z3789⟩⟩,⟨⟨(R Z995 u28 28),(R Z5159 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2054,(R Z5518 u96 96),Z2054,Z2054⟩,⟨Z2897,(R (R Z6803 u68 68) u82 82),Z2897,Z2897⟩,(R Z4371 u96 96)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z4835 u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1363 u28 28),Z5288,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,(R Z5644 u96 96),Z2339,Z2339⟩,⟨Z3355,(R (R Z7128 u28 28) u74 74),Z3355,Z3355⟩⟩,⟨⟨Z578,(R Z4942 u90 90),Z578,Z578⟩,⟨Z1597,(R Z5363 u90 90),Z1597,Z1597⟩,⟨Z2623,Z5745,Z2623,Z2623⟩,⟨Z3617,Z7486,Z3617,Z3617⟩⟩,⟨⟨Z791,(R Z5093 u84 84),Z791,Z791⟩,⟨Z1899,(R Z5433 u96 96),Z1899,Z1899⟩,⟨(R (R Z2743 u54 54) u61 61),Z5843,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3830,Z7698,Z3830,Z3830⟩⟩,⟨⟨Z1082,(R Z5185 u84 84),Z1082,Z1082⟩,⟨Z2078,Z5561,Z2078,Z2078⟩,⟨(R u57 Z2939 57),(R (R Z6839 u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4487⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4861,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1391,(R Z5315 u90 90),Z1391,Z1391⟩,⟨Z2424,Z5669,Z2424,Z2424⟩,⟨Z3422,(R Z7204 u82 82),Z3422,Z3422⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z4982 u96 96),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R u98 Z1749 98),(R Z5381 u90 90),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2655,Z5772,Z2655,Z2655⟩,⟨Z3689,(R (R Z7526 u28 28) u82 82),Z3689,Z3689⟩⟩,⟨⟨Z877,(R (R Z5118 u84 84) u96 96),Z877,Z877⟩,⟨Z1977,Z5452,Z1977,Z1977⟩,⟨Z2831,Z5866,Z2831,Z2831⟩,⟨Z3880,(R Z7752 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R u7 Z1143 7),(R Z5205 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,(R Z5596 u96 96),Z2189,Z2189⟩,⟨(R u57 Z3021 57),(R (R Z6885 u70 70) u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4735 u90 90)⟩⟩,⟨⟨⟨Z456,Z4885,Z456,Z456⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5331 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2452,Z5688,Z2452,Z2452⟩,⟨Z3495,(R Z7314 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5057 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1790,(R Z5398 u90 90),Z1790,Z1790⟩,⟨Z2672,Z5788,Z2672,Z2672⟩,⟨Z3753,(R Z7578 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R Z5135 u84 84),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨(R u71 Z2018 71),Z5497,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2858,(R Z6751 u68 68),Z2858,Z2858⟩,⟨(R Z4191 u90 90),Z7788,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨Z1182,(R Z5239 u96 96),Z1182,Z1182⟩,⟨(R u44 Z2243 44),(R Z5612 u96 96),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3071,(R Z6927 u70 70),Z3071,Z3071⟩,Z4775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4786 u90 90) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1195,(R Z5244 u96 96),Z1195,Z1195⟩,⟨(R u44 Z2248 44),(R Z5617 u96 96),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3211,(R (R Z6961 u28 28) u70 70),Z3211,Z3211⟩⟩,⟨⟨Z499,Z4891,Z499,Z499⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5336 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u44 Z2472 44),Z5695,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3505,Z7336,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),(R Z5063 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1808,(R Z5403 u90 90),Z1808,Z1808⟩,⟨Z2677,Z5797,Z2677,Z2677⟩,⟨Z3762,(R Z7590 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z973,(R Z5142 u84 84),Z973,Z973⟩,⟨Z2024,Z5507,Z2024,Z2024⟩,⟨Z2869,(R Z6764 u68 68),Z2869,Z2869⟩,⟨(R (R Z4263 u90 90) u96 96),Z7824,(R (R Z4263 u90 90) u96 96),(R (R Z4263 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4817,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,Z5272,Z1235,Z1235⟩,⟨Z2295,(R Z5633 u96 96),Z2295,Z2295⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7077 u74 74),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z546,(R Z4924 u96 96),Z546,Z546⟩,⟨Z1566,(R Z5352 u90 90),Z1566,Z1566⟩,⟨Z2560,Z5716,Z2560,Z2560⟩,⟨Z3569,(R Z7444 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z758,(R (R Z5079 u84 84) u90 90),Z758,Z758⟩,⟨(R u44 Z1838 44),Z5420,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2703,Z5817,Z2703,Z2703⟩,⟨Z3808,(R Z7645 u28 28),Z3808,Z3808⟩⟩,⟨⟨Z1051,(R Z5169 u84 84),Z1051,Z1051⟩,⟨Z2059,Z5525,Z2059,Z2059⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6809 u68 68),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4431 u96 96)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4840,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1370,Z5295,Z1370,Z1370⟩,⟨Z2401,(R Z5649 u96 96),Z2401,Z2401⟩,⟨Z3376,(R Z7143 u74 74),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z598 u68 68) u74 74) u108 108),(R Z4947 u90 90),(R (R (R Z598 u68 68) u74 74) u108 108),(R (R (R Z598 u68 68) u74 74) u108 108)⟩,⟨(R Z1603 u96 96),(R Z5370 u90 90),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2634,Z5755,Z2634,Z2634⟩,⟨Z3645,(R Z7500 u82 82),Z3645,Z3645⟩⟩,⟨⟨(R Z805 u96 96),(R Z5104 u84 84),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z5438 u96 96),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2761,Z5850,Z2761,Z2761⟩,⟨Z3837,Z7730,Z3837,Z3837⟩⟩,⟨⟨(R (R (R Z1123 u70 70) u82 82) u94 94),(R Z5194 u90 90),(R (R (R Z1123 u70 70) u82 82) u94 94),(R (R (R Z1123 u70 70) u82 82) u94 94)⟩,⟨Z2083,Z5580,Z2083,Z2083⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6847 u28 28) u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4587⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4867,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5320 u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2432,Z5674,Z2432,Z2432⟩,⟨Z3430,Z7232,Z3430,Z3430⟩⟩,⟨⟨(R u30 Z655 30),(R Z4987 u96 96),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u98 (R u66 Z1754 66) 98),(R Z5386 u90 90),(R u98 (R u66 Z1754 66) 98),(R u98 (R u66 Z1754 66) 98)⟩,⟨Z2661,Z5777,Z2661,Z2661⟩,⟨Z3696,(R Z7536 u82 82),Z3696,Z3696⟩⟩,⟨⟨Z917,(R (R Z5123 u84 84) u96 96),Z917,Z917⟩,⟨(R u7 Z1990 7),Z5468,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2843,(R (R Z6716 u68 68) u70 70),Z2843,Z2843⟩,⟨Z3885,(R Z7758 u28 28),Z3885,Z3885⟩⟩,⟨⟨(R u71 Z1158 71),Z5215,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2204,(R Z5601 u96 96),Z2204,Z2204⟩,⟨(R u57 Z3033 57),(R (R Z6890 u70 70) u74 74),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4750⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4790 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1203,Z5249,Z1203,Z1203⟩,⟨(R u44 Z2252 44),(R Z5621 u96 96),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6989 u70 70),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z517,Z4898,Z517,Z517⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5340 u90 90) u96 96),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u128 Z2490 128),Z5699,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3515,(R Z7359 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z725 7),(R Z5067 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1816 u67 67),(R Z5407 u90 90),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2681,Z5801,Z2681,Z2681⟩,⟨Z3778,(R Z7595 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z980,(R Z5151 u84 84),Z980,Z980⟩,⟨Z2041,(R Z5511 u96 96),Z2041,Z2041⟩,⟨Z2875,(R Z6788 u68 68),Z2875,Z2875⟩,⟨(R Z4295 u90 90),Z7847,(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4828 u96 96),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u121 Z1274 121),Z5277,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5637 u96 96),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3328,(R Z7096 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z551,Z4931,Z551,Z551⟩,⟨Z1574,(R Z5356 u90 90),Z1574,Z1574⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z5732,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3579,(R Z7452 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z774,(R (R Z5083 u84 84) u90 90),Z774,Z774⟩,⟨(R u98 Z1856 98),Z5424,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z2715 u84 84),Z5827,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3823,(R Z7688 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R (R Z1070 u69 69) u81 81),(R Z5178 u84 84),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z2071,Z5542,Z2071,Z2071⟩,⟨(R u128 Z2912 128),(R (R Z6829 u28 28) u68 68),(R u128 Z2912 128),(R u128 Z2912 128)⟩,(R Z4445 u96 96)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4845,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1379,Z5300,Z1379,Z1379⟩,⟨Z2408,Z5654,Z2408,Z2408⟩,⟨Z3385,Z7176,Z3385,Z3385⟩⟩,⟨⟨Z621,(R Z4951 u90 90),Z621,Z621⟩,⟨(R u30 Z1609 30),(R Z5374 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2643,Z5759,Z2643,Z2643⟩,⟨Z3661,(R Z7517 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R Z810 u96 96),(R Z5108 u84 84),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1924,(R Z5442 u96 96),Z1924,Z1924⟩,⟨(R (R Z2769 u118 118) u125 125),Z5854,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3860,(R Z7736 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118),(R Z5198 u90 90),(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118)⟩,⟨(R u121 Z2112 121),(R Z5589 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2961 121),(R Z6864 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4671⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4873,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1447,(R Z5324 u90 90),Z1447,Z1447⟩,⟨Z2439,Z5679,Z2439,Z2439⟩,⟨Z3446,(R Z7248 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u30 Z666 30),Z5018,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u98 (R u66 Z1758 66) 98),(R Z5390 u90 90),(R u98 (R u66 Z1758 66) 98),(R u98 (R u66 Z1758 66) 98)⟩,⟨Z2665,Z5781,Z2665,Z2665⟩,⟨Z3733,(R Z7550 u82 82),Z3733,Z3733⟩⟩,⟨⟨Z935,(R Z5127 u84 84),Z935,Z935⟩,⟨(R u7 Z1996 7),Z5479,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2850,(R (R Z6732 u68 68) u74 74),Z2850,Z2850⟩,⟨(R Z4059 u90 90),(R Z7766 u28 28),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩,⟨⟨(R u71 Z1167 71),Z5223,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2230,(R Z5605 u96 96),Z2230,Z2230⟩,⟨(R u121 Z3048 121),(R (R Z6895 u70 70) u74 74),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4759 u84 84)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z4794 u90 90),Z161,Z161⟩,⟨Z1212,Z5256,Z1212,Z1212⟩,⟨(R u44 Z2256 44),(R Z5625 u96 96),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u128 Z3247 128),(R (R Z6999 u28 28) u70 70),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z526,Z4902,Z526,Z526⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5344 u90 90) u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2509 57),Z5703,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,(R Z7398 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z740 71),(R Z5071 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1824,(R Z5411 u90 90),Z1824,Z1824⟩,⟨Z2685,Z5805,Z2685,Z2685⟩,⟨Z3784,Z7602,Z3784,Z3784⟩⟩,⟨⟨Z989,(R Z5156 u84 84),Z989,Z989⟩,⟨Z2047,(R Z5515 u96 96),Z2047,Z2047⟩,⟨Z2884,(R (R (R Z6796 u28 28) u68 68) u82 82),Z2884,Z2884⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4832 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5284,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2332,(R Z5641 u96 96),Z2332,Z2332⟩,⟨Z3351,(R Z7123 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u44 Z559 44),(R (R Z4939 u90 90) u96 96),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1591,(R Z5360 u90 90),Z1591,Z1591⟩,⟨Z2613,Z5741,Z2613,Z2613⟩,⟨Z3611,Z7480,Z3611,Z3611⟩⟩,⟨⟨Z783,(R (R Z5087 u84 84) u90 90),Z783,Z783⟩,⟨Z1894,Z5429,Z1894,Z1894⟩,⟨Z2735,Z5840,Z2735,Z2735⟩,⟨Z3827,(R Z7694 u28 28),Z3827,Z3827⟩⟩,⟨⟨Z1077,(R Z5182 u84 84),Z1077,Z1077⟩,⟨Z2075,Z5550,Z2075,Z2075⟩,⟨Z2923,(R Z6836 u68 68),Z2923,Z2923⟩,(R Z4459 u96 96)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4850,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1388,Z5311,Z1388,Z1388⟩,⟨Z2417,Z5666,Z2417,Z2417⟩,⟨Z3412,Z7199,Z3412,Z3412⟩⟩,⟨⟨Z635,(R Z4979 u96 96),Z635,Z635⟩,⟨(R u1 Z1672 1),(R Z5378 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2649,Z5769,Z2649,Z2649⟩,⟨Z3674,(R (R Z7522 u28 28) u82 82),Z3674,Z3674⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5115 u84 84) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z5449,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨Z2827,Z5859,Z2827,Z2827⟩,⟨Z3866,(R Z7748 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u7 Z1137 7),(R Z5202 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R Z5593 u96 96),Z2136,Z2136⟩,⟨Z3018,(R Z6876 u68 68),Z3018,Z3018⟩,Z4711⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4882,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1485,(R Z5328 u90 90),Z1485,Z1485⟩,⟨Z2449,Z5684,Z2449,Z2449⟩,⟨Z3472,Z7284,Z3472,Z3472⟩⟩,⟨⟨(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),Z5039,(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110)⟩,⟨Z1787,(R Z5395 u90 90),Z1787,Z1787⟩,⟨Z2669,Z5785,Z2669,Z2669⟩,⟨Z3739,(R Z7566 u82 82),Z3739,Z3739⟩⟩,⟨⟨Z943,(R Z5132 u84 84),Z943,Z943⟩,⟨(R u71 Z2012 71),Z5492,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2855,(R (R Z6743 u68 68) u74 74),Z2855,Z2855⟩,⟨(R (R Z4137 u84 84) u96 96),Z7780,(R (R Z4137 u84 84) u96 96),(R (R Z4137 u84 84) u96 96)⟩⟩,⟨⟨(R u71 Z1174 71),(R Z5236 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2238 u108 108),(R Z5609 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u121 Z3058 121),(R (R Z6900 u70 70) u74 74),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4771 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),(R Z4798 u90 90),(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R Z1231 u84 84),Z5268,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u44 Z2260 44),(R Z5629 u96 96),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z7048 u74 74),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R Z4911 u84 84),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨Z1557,(R (R Z5348 u90 90) u96 96),Z1557,Z1557⟩,⟨(R u121 Z2535 121),Z5707,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3547,Z7421,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1828,(R Z5415 u90 90),Z1828,Z1828⟩,⟨Z2695,Z5812,Z2695,Z2695⟩,⟨Z3801,Z7625,Z3801,Z3801⟩⟩,⟨⟨Z1023,(R Z5161 u84 84),Z1023,Z1023⟩,⟨Z2055,(R Z5519 u96 96),Z2055,Z2055⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z6804 u68 68) u82 82),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4383⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4836 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1364 u28 28),Z5289,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5645 u96 96),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3357,(R (R Z7132 u28 28) u74 74),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z594 u68 68) u74 74) u108 108),(R Z4943 u90 90),(R (R (R Z594 u68 68) u74 74) u108 108),(R (R (R Z594 u68 68) u74 74) u108 108)⟩,⟨Z1598,(R Z5364 u90 90),Z1598,Z1598⟩,⟨Z2625,Z5750,Z2625,Z2625⟩,⟨Z3619,(R Z7490 u82 82),Z3619,Z3619⟩⟩,⟨⟨Z795,(R Z5095 u84 84),Z795,Z795⟩,⟨Z1900,(R Z5434 u96 96),Z1900,Z1900⟩,⟨(R (R Z2744 u54 54) u61 61),Z5844,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3831,Z7700,Z3831,Z3831⟩⟩,⟨⟨(R u30 Z1084 30),(R Z5187 u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2079,Z5571,Z2079,Z2079⟩,⟨(R u57 Z2940 57),(R (R Z6841 u28 28) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4511⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4863,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1392,(R Z5316 u90 90),Z1392,Z1392⟩,⟨Z2425,Z5670,Z2425,Z2425⟩,⟨Z3424,(R (R Z7205 u28 28) u82 82),Z3424,Z3424⟩⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R Z4983 u96 96),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R u98 Z1750 98),(R Z5382 u90 90),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2656,Z5773,Z2656,Z2656⟩,⟨Z3690,(R (R Z7528 u28 28) u82 82),Z3690,Z3690⟩⟩,⟨⟨Z879,(R (R Z5119 u84 84) u96 96),Z879,Z879⟩,⟨(R u7 Z1981 7),Z5453,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2832,Z5867,Z2832,Z2832⟩,⟨Z3881,(R Z7753 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R u7 Z1145 7),(R Z5206 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2191 44),(R Z5597 u96 96),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u57 Z3022 57),(R (R Z6886 u70 70) u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4738 u96 96)⟩⟩,⟨⟨⟨Z459,Z4886,Z459,Z459⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5332 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2454,Z5689,Z2454,Z2454⟩,⟨Z3498,(R Z7322 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),(R Z5058 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1791,(R Z5399 u90 90),Z1791,Z1791⟩,⟨Z2673,Z5790,Z2673,Z2673⟩,⟨Z3754,Z7579,Z3754,Z3754⟩⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R Z5136 u84 84),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨(R u71 Z2019 71),Z5498,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2862,(R Z6753 u68 68),Z2862,Z2862⟩,⟨(R Z4203 u96 96),Z7789,(R Z4203 u96 96),(R Z4203 u96 96)⟩⟩,⟨⟨Z1183,(R Z5240 u96 96),Z1183,Z1183⟩,⟨(R u44 Z2244 44),(R Z5613 u96 96),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6941 u70 70),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33600 ok33600)
