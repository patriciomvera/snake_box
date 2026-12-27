import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s26251 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 11879637129) (lf 8486313016404165951532) (lf 11879637129) (lf 11879637129)) (node (lf 48933703852041) (lf 1035944470984310868) (lf 48933703852041) (lf 48933703852041)) (node (lf 129207851638955) (lf 5906153492) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 106507) (lf 98960341893131) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 8265060178308352278580) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 134700241453078) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 7231979450987862016036) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 1035944471588290644) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669463) (lf 8855464076158700388406) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 738665111585325064) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162383) (lf 999900278654812216) (lf 3162383) (lf 3162383))) (node (node (lf 156132597465100) (lf 1035911484024553496) (lf 156132597465100) (lf 156132597465100)) (node (lf 69823216705591) (lf 1053965465221333056) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913040483) (lf 6789149493632830849036) (lf 6913040483) (lf 6913040483)) (lf 3244351))) (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 90068884532267570048622602) (lf 8412616112101741101100) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206375243971) (lf 1026943868799320160) (lf 129206375243971) (lf 129206375243971)) (node (lf 8855504637150434525356) (lf 792716003695263766) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552868493) (lf 102258876825611) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681342992) (lf 8486529193584326639668) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132506252353737) (lf 1103483075587145776) (lf 132506252353737) (lf 132506252353737)) (node (lf 1117028512710705334) (lf 7453313359374526644262) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 30238650343447) (lf 1053965465221333003) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813337) (lf 1053944574500143162) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769417) (lf 828737104132898824) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 936853182003937342) (lf 3326231) (lf 3326231))) (node (node (lf 15100747921) (lf 8855464059666025971736) (lf 15100747921) (lf 15100747921)) (node (lf 5570617411) (lf 1117024657037197376) (lf 5570617411) (lf 5570617411)) (node (lf 15369543845) (lf 792710506137124876) (lf 15369543845) (lf 15369543845)) (lf 3490121))) (node (node (node (lf 2483134469) (lf 1080947480969019403) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 9150611975841031946284) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 9150639029324633423974) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913600174) (lf 936831191771381782) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 385055) (lf 131948912050183) (lf 385055) (lf 385055)) (node (lf 12282405043) (lf 900819985864589366) (lf 12282405043) (lf 12282405043)) (node (lf 1761491) (lf 134706147213400) (lf 1761491) (lf 1761491)) (node (lf 69826438225983) (lf 792726997603581994) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 963870385950048390) (lf 136347898544139) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136901614280857) (lf 963880277192015936) (lf 136901614280857) (lf 136901614280857)) (node (lf 120960373571738) (lf 999873890375893000) (lf 120960373571738) (lf 120960373571738)) (node (lf 3260711) (lf 1071971067906162768) (lf 3260711) (lf 3260711))) (node (node (lf 15235080355) (lf 9150404801462079504412) (lf 15235080355) (lf 15235080355)) (node (lf 112713432342661) (lf 9150611991234194735176) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365720846502) (lf 8191264172823892541452) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424597))) (node (node (node (lf 1122439) (lf 954857688062918700) (lf 1122439) (lf 1122439)) (node (lf 103915460010125) (lf 954862082686713908) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 134699301928968) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 909811792090808346) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 1080973870792310856) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995749) (lf 918834387998048310) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775721031) (lf 74772696432648) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293443) (lf 936845484885590064) (lf 3293443) (lf 3293443))) (node (node (lf 12416393353) (lf 6863008534118911098904) (lf 12416393353) (lf 12416393353)) (node (lf 855787295844221082) (lf 963886874261880896) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12913288357932668928030) (lf 6051207673089068548108) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3326257)) (node (node (lf 1368103) (lf 8265096193911231774748) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 9150639015030982262860) (lf 56630687948871) (lf 56630687948871)) (node (lf 2040049) (lf 792726996127137812) (lf 2040049) (lf 2040049)) (lf 3424613)))) (node (node (node (node (lf 155659) (lf 3473779) (lf 155659) (lf 155659)) (node (lf 12416589989) (lf 9150404810258172526636) (lf 12416589989) (lf 12416589989)) (node (lf 14027399365) (lf 9150666041026793046100) (lf 14027399365) (lf 14027399365)) (node (lf 1062978719843958954) (lf 122052099637268) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1155211) (lf 963869285364187188) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 918833288486420532) (lf 12819243183) (lf 12819243183)) (node (lf 44535388905489) (lf 1103489671851704356) (lf 44535388905489) (lf 44535388905489)) (node (lf 8121147479) (lf 882795692824231972) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 1117009264881107028) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 9150620988537844842550) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348809) (lf 6494019600652427411464) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293455) (lf 936849883469054008) (lf 3293455) (lf 3293455))) (node (node (lf 12684861581) (lf 83571339952152) (lf 12684861581) (lf 12684861581)) (node (lf 105015911309487) (lf 1035953265466703936) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772459235) (lf 7010528436916257636364) (lf 15772459235) (lf 15772459235)) (lf 3547567))) (node (node (node (lf 1335435) (lf 702645114081869848) (lf 1335435) (lf 1335435)) (node (lf 102815948431523) (lf 8486421102795223040044) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634004080183119200394) (lf 1080987064327864416) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574823) (lf 828744800714293270) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7526974222789667537028) (lf 102263037575179) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702701) (lf 9150620987438333214772) (lf 11879702701) (lf 11879702701)) (node (lf 8855378520966094717072) (lf 134701986283568) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1693419988264353848) (lf 8781478932684030279718) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 84022336846697872777953286) (lf 1053967664244621323) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 66524279136281) (lf 900822188511789114) (lf 66524279136281) (lf 66524279136281)) (node (lf 103972048137830297584173080) (lf 7674701293364533772296) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3244315) (lf 107758045675588) (lf 3244315) (lf 3244315))) (node (node (lf 15033663632) (lf 1035911485635477528) (lf 15033663632) (lf 15033663632)) (node (lf 14161633475) (lf 9150503904843137646664) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 855760899712466956) (lf 61029808136231) (lf 61029808136231)) (lf 3293515))) (node (node (node (lf 4630814725) (lf 810733704162213916) (lf 4630814725) (lf 4630814725)) (node (lf 1351106279510458380) (lf 819754092523339828) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130306155323589) (lf 1117021358905032810) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856716849) (lf 8781650060673777647638) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187979) (lf 136348502523968) (lf 1187979) (lf 1187979)) (node (lf 12550856883) (lf 1026920777310011446) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 6789032397843495747592) (lf 1728659) (lf 1728659)) (node (lf 1040449) (lf 828755795830571050) (lf 1040449) (lf 1040449))) (node (node (lf 48929945346069) (lf 702645113209454616) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576050203) (lf 1080973869248479296) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810637) (lf 747674506507747340) (lf 1810637) (lf 1810637)) (lf 3195179)) (node (node (lf 1351717) (lf 954848888547180572) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 8855392030659290234956) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712081639) (lf 82468069883924) (lf 16712081639) (lf 16712081639)) (lf 3359063))) (node (node (node (lf 40133852209157) (lf 963864887586111532) (lf 40133852209157) (lf 40133852209157)) (node (lf 8707655931444491223180) (lf 1035926877187342388) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449747535) (lf 1103483073171226636) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 747687702794911780) (lf 2007267) (lf 2007267))) (node (node (lf 5436219409) (lf 1026932871938015243) (lf 5436219409) (lf 5436219409)) (node (lf 1098981675319574692) (lf 9150539923744552026166) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 52232641372183) (lf 6493929528659879837704) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 7231979461982978293816) (lf 3547567) (lf 3547567))) (node (node (lf 10404098780955983101962) (lf 8412535036313332006936) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12685107381) (lf 1080980466318344256) (lf 12685107381) (lf 12685107381)) (node (lf 15101321423) (lf 675616915825278988) (lf 15101321423) (lf 15101321423)) (lf 3506485)) (node (node (lf 10847144907794593103878) (lf 9150548916650155622428) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768226848774) (lf 8412679184486756958292) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1925227) (lf 96762929217556) (lf 1925227) (lf 1925227)) (lf 3359079)))) (node (node (node (node (lf 548883) (lf 3408249) (lf 548883) (lf 548883)) (node (lf 1515697) (lf 963864884029161516) (lf 1515697) (lf 1515697)) (node (lf 114362699776136) (lf 9150611998930776129622) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906726093) (lf 738672806958759958) (lf 15906726093) (lf 15906726093))) (node (node (lf 1155085) (lf 1080962874132037643) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 8634031088580233429044) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298454544) (lf 134701180977188) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798679) (lf 936838888352776228) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801122323) (lf 1026938371845161046) (lf 46732801122323) (lf 46732801122323)) (node (lf 7010591510958326464662) (lf 1080963974583681078) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106505241) (lf 6789194527430081380360) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227925) (lf 1071957873766629432) (lf 3227925) (lf 3227925))) (node (node (lf 4228112411) (lf 8412670144302153367576) (lf 4228112411) (lf 4228112411)) (node (lf 12819284142) (lf 125352782102592) (lf 12819284142) (lf 12819284142)) (node (lf 15772442787) (lf 7674611223571009454092) (lf 15772442787) (lf 15772442787)) (lf 3162439))) (node (node (node (lf 1597603) (lf 83567178874891) (lf 1597603) (lf 1597603)) (node (lf 129205167055019) (lf 954857687458938924) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336231399437) (lf 9150621013826612281444) (lf 42336231399437) (lf 42336231399437)) (node (lf 110620845065368920025317422) (lf 8191210135125922136086) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 139275) (lf 116557561364544) (lf 139275) (lf 139275)) (node (lf 16174686381) (lf 1080962875072053300) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 134702925807678) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 882796792335859750) (lf 2007229) (lf 2007229))) (node (node (lf 84023517546408279781031942) (lf 126452293746699) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524816023577) (lf 963872583295090746) (lf 66524816023577) (lf 66524816023577)) (node (lf 14967087259) (lf 882780299661443080) (lf 14967087259) (lf 14967087259)) (node (lf 3473693) (lf 999906875724726340) (lf 3473693) (lf 3473693))) (node (node (lf 2885984291) (lf 8412490002516081475612) (lf 2885984291) (lf 2885984291)) (node (lf 46734412161093) (lf 8855392028460266979400) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400238163494748198) (lf 882782498684698636) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490125))) (node (node (node (lf 11074117765) (lf 1026906483658555403) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577771) (lf 8412535051706494795828) (lf 130304007577771) (lf 130304007577771)) (node (lf 121509793800333) (lf 1103464381204840456) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507191877809) (lf 6789149501329412243482) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1433739) (lf 8456241163) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 1116992771199598646) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522515988) (lf 675614712372822024) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 925793) (lf 909820589123387434) (lf 925793) (lf 925793))) (node (node (lf 31337759285257) (lf 6715425574329711493144) (lf 31337759285257) (lf 31337759285257)) (node (lf 1414162721943142426) (lf 963882476215304256) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101304989) (lf 855760899175251980) (lf 15101304989) (lf 15101304989)) (lf 3440941)) (node (node (lf 10773348923200854310916) (lf 1035913683047809052) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670170696942895236) (lf 963882478899740748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2040039) (lf 90165859352596) (lf 2040039) (lf 2040039)) (lf 3162463))) (node (node (node (lf 9740205143286557491204) (lf 1053936879865249836) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1433647) (lf 98964502741044) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 134699570364428) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 765702102512386084) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 1117004865827602443) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930775) (lf 8634040096878999814198) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976631447) (lf 7674521149379438624776) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260681) (lf 882806686732550200) (lf 3260681) (lf 3260681))) (node (node (lf 12550643867) (lf 837753097870065688) (lf 12550643867) (lf 12550643867)) (node (lf 12685058205) (lf 1026938369496236096) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 7453178237092054122508) (lf 1843297) (lf 1843297)) (lf 3424567)) (node (node (lf 12282290339) (lf 1026906485403975708) (lf 12282290339) (lf 12282290339)) (node (lf 48933166964805) (lf 9150593983432754987092) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630361895557480490) (lf 101160975794196) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3391851)))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1116987273641459756) (lf 1400875) (lf 1400875)) (node (lf 12175328513094792527882) (lf 1080981566769725526) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177901) (lf 747680007421476886) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000834017446539126980612) (lf 900819990092513334) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 9150548929844295155764) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556937) (lf 134701315047462) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130775) (lf 792724798580326438) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801187861) (lf 117656200593419) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 963872580610555962) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332377) (lf 7231952413996934955016) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211543) (lf 936853181466984510) (lf 3211543) (lf 3211543))) (node (node (lf 6375858207) (lf 8412679151501408124952) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 126452293746752) (lf 1597507) (lf 1597507)) (node (lf 195719848542244) (lf 6789194529629104635916) (lf 195719848542244) (lf 195719848542244)) (lf 3293511))) (node (node (node (lf 1409359877) (lf 954846693215076376) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695816810634) (lf 8486511174787770613804) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495237412451287052) (lf 1053967665586847844) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192090799) (lf 936831191234428950) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 253963) (lf 125351036977163) (lf 253963) (lf 253963)) (node (lf 1466419) (lf 7896044233139708969014) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 16442392646) (lf 14430150867) (lf 14430150867)) (node (lf 134156258083004) (lf 936839987864404006) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 819738705199775878) (lf 1117024658312331376) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16711622839) (lf 1035930177333149754) (lf 16711622839) (lf 16711622839)) (node (lf 14966939803) (lf 999873890375745544) (lf 14966939803) (lf 14966939803)) (node (lf 3309861) (lf 122052099637318) (lf 3309861) (lf 3309861))) (node (node (lf 12013838499) (lf 9150395794262824747036) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 9150548940839411433544) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911015) (lf 76971720097804) (lf 16040911015) (lf 16040911015)) (lf 3244369))) (node (node (node (lf 73735) (lf 85770362912779) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 819754096684089396) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707800064226900869260) (lf 1103483072902791176) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1085498367919390896) (lf 792718201510559770) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1695919) (lf 1008916276754251848) (lf 1695919) (lf 1695919)) (node (lf 1387139475112869924) (lf 9150485880549023481910) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 134154714497220) (lf 828737101985120264) (lf 134154714497220) (lf 134154714497220)) (node (lf 3187075) (lf 7231979457584931782704) (lf 3187075) (lf 3187075))) (node (node (lf 10330573028832560988168) (lf 7896017195049270280216) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 103916399583387) (lf 1053954470104891456) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 936825693675880460) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 11611185285) (lf 85770363207708) (lf 11611185285) (lf 11611185285)) (node (lf 56629748359235) (lf 8634103159368411021388) (lf 56629748359235) (lf 56629748359235)) (node (lf 1974501) (lf 882796790993436692) (lf 1974501) (lf 1974501)) (lf 3342687))) (node (node (node (lf 10268844169) (lf 1116987273641295883) (lf 10268844169) (lf 10268844169)) (node (lf 7449485359) (lf 8265042163909842763828) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 16442245140) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 7231952429390097743908) (lf 1728691) (lf 1728691))) (node (node (lf 1712273) (lf 963886877550231636) (lf 1712273) (lf 1712273)) (node (lf 101717107957911) (lf 8412724203990356328502) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 693629114103578632) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195149) (lf 8781532985775163473976) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 954846689523925016) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 1117010363385823296) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321437) (lf 738667309400621068) (lf 15101321437) (lf 15101321437)) (lf 3440955)) (node (node (lf 8486322024707295297670) (lf 7527082324569524437036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 1026937271729553492) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307900137643) (lf 909834881834975252) (lf 130307900137643) (lf 130307900137643)) (lf 3539307))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (node (lf 1450151) (lf 9150395803058917769260) (lf 1450151) (lf 1450151)) (node (lf 12101460473106039095364) (lf 8855491114249139077204) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1071986469458690250) (lf 122052099489812) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 221195) (lf 918833285130780683) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 8412634130898297126964) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 1103473179177041956) (lf 1712209) (lf 1712209)) (node (lf 2007221) (lf 855774093852000292) (lf 2007221) (lf 2007221))) (node (node (lf 1812127763) (lf 1053958868151468043) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 9150611981338590085174) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106603593) (lf 6789149491433807593480) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211535) (lf 1071957873766481976) (lf 3211535) (lf 3211535))) (node (node (lf 10537361549) (lf 1053925882802470936) (lf 10537361549) (lf 10537361549)) (node (lf 96111964126363120197550110) (lf 1080987063388209216) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181475939) (lf 747674508655378444) (lf 7181475939) (lf 7181475939)) (lf 3277119))) (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 9150485875051465343020) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15772262603) (lf 9150639026026098540640) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 7231952421693516349462) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 954865381221548043) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124835161333678124) (lf 9150611980239078457396) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 132506252353681) (lf 134701986136112) (lf 132506252353681) (lf 132506252353681)) (node (lf 2039929) (lf 7674674288259443916838) (lf 2039929) (lf 2039929))) (node (node (lf 47830836387863) (lf 1117015861950873696) (lf 47830836387863) (lf 47830836387863)) (node (lf 66524279136309) (lf 1080966172667019322) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287234073) (lf 8191183105831576469512) (lf 53332287234073) (lf 53332287234073)) (node (lf 3490073) (lf 999903577189843006) (lf 3490073) (lf 3490073))) (node (node (lf 10470228112) (lf 9150611964845915668504) (lf 10470228112) (lf 10470228112)) (node (lf 13624713411) (lf 131949851967552) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 7674674273965792755724) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162443))) (node (node (node (lf 4630618117) (lf 1116976279532273688) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 1026915281496997932) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 1080990362862747750) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080995317645164718) (lf 8191291199919214952470) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 647199) (lf 131950455947328) (lf 647199) (lf 647199)) (node (lf 12550840499) (lf 954863182198341686) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 630578715964833800) (lf 14430134467) (lf 14430134467)) (node (lf 1040505) (lf 7453277332776530870314) (lf 1040505) (lf 1040505))) (node (node (lf 1253401) (lf 6641530511643681980440) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 1008916274136809536) (lf 16711622809) (lf 16711622809)) (node (lf 122059885199514) (lf 675616911396077580) (lf 122059885199514) (lf 122059885199514)) (node (lf 3309863) (lf 8781650092559614853200) (lf 3309863) (lf 3309863))) (node (node (lf 12013887651) (lf 837755296893321244) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853765) (lf 1026930674659786824) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175128805) (lf 8781559983183671934988) (lf 16175128805) (lf 16175128805)) (lf 3473749))) (node (node (node (lf 1237127) (lf 954857684640038923) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 963869282075672628) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 1103512759717183496) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 84668301492250) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 109960223506504) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759972) (lf 8265096208204882935862) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775720983) (lf 999873890375335944) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 96762929397808) (lf 3318163) (lf 3318163))) (node (node (lf 101165338640520) (lf 819738699360550936) (lf 101165338640520) (lf 101165338640520)) (node (lf 855787295844155546) (lf 1008922871206674496) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 105785658228184424395685918) (lf 6272568601973985820684) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3375413)) (node (node (lf 56628540137507) (lf 9150539909450900865052) (lf 56628540137507) (lf 56628540137507)) (node (lf 98530627489893313900199942) (lf 1053954471447314508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974473) (lf 882798990016725012) (lf 1974473) (lf 1974473)) (lf 3457381)))) (node (node (node (node (lf 286731) (lf 3506547) (lf 286731) (lf 286731)) (node (lf 1450149) (lf 819749698637578284) (lf 1450149) (lf 1450149)) (node (lf 114912455598217) (lf 1080980467258097748) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071985919098699946) (lf 130849266401300) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1269899) (lf 1026919677798285323) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 7896161325630509187124) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192777) (lf 134701180829732) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147447) (lf 936838887815823396) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 116556688949259) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 1035927978309894198) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769431) (lf 6789167505832317108232) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326223) (lf 8191291218610912624696) (lf 3326223) (lf 3326223))) (node (node (lf 14832345229) (lf 7822320290746845429784) (lf 14832345229) (lf 14832345229)) (node (lf 105015844192430) (lf 1053967664244621376) (lf 105015844192430) (lf 105015844192430)) (node (lf 15772475619) (lf 7231889365801174908940) (lf 15772475619) (lf 15772475619)) (lf 3178821))) (node (node (node (lf 1597579) (lf 774702701744422923) (lf 1597579) (lf 1597579)) (node (lf 129204227498147) (lf 918828890439909420) (lf 129204227498147) (lf 129204227498147)) (node (lf 1679437) (lf 1117015861346893920) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 8781478923887937257494) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7527046280383705464964) (lf 109960223064128) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030849709) (lf 1035926878798266420) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906966672) (lf 1103512762401538096) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 136905708437688) (lf 855775193363628070) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 84023517438318590189256710) (lf 1080989262411497483) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737953542169) (lf 8412670162993851039802) (lf 35737953542169) (lf 35737953542169)) (node (lf 103972048106303450790821912) (lf 855758701897170952) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3277083) (lf 999906875724578884) (lf 3277083) (lf 3277083))) (node (node (lf 15033630864) (lf 9150666008041444212760) (lf 15033630864) (lf 15033630864)) (node (lf 15235375299) (lf 918844283602698312) (lf 15235375299) (lf 15235375299)) (node (lf 65427854647335) (lf 7453340366678639755276) (lf 65427854647335) (lf 65427854647335)) (lf 3342667))) (node (node (node (lf 9463472261) (lf 85766202163211) (lf 9463472261) (lf 9463472261)) (node (lf 1351104630041640972) (lf 7822239241346715402292) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724033677) (lf 1117024657439916144) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194349) (lf 6272631660065350516762) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187975) (lf 136347495432203) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 1035927976698970166) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 630578719320277000) (lf 1744981) (lf 1744981)) (node (lf 991345) (lf 7231979454286396899370) (lf 991345) (lf 991345))) (node (node (lf 31337759301641) (lf 7379472332187444281368) (lf 31337759301641) (lf 31337759301641)) (node (lf 1414164371814629418) (lf 1117002666804314176) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1810589) (lf 765688905285664780) (lf 1810589) (lf 1810589)) (lf 3244331)) (node (node (lf 55528894275619) (lf 963856087936139292) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670172896167502018) (lf 9150539935839179931724) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175128777) (lf 82469277843476) (lf 16175128777) (lf 16175128777)) (lf 3178841))) (node (node (node (lf 9739988966106397196292) (lf 1008900880973791243) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709976289488486540) (lf 1053941275965259828) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214727) (lf 1103489670241091596) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 7010528450110397169700) (lf 2007251) (lf 2007251))) (node (node (lf 9731940489) (lf 1053954470104891403) (lf 9731940489) (lf 9731940489)) (node (lf 1098981675520925860) (lf 954863185017077814) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 103367511432038939215151174) (lf 6789077433839769534472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178761) (lf 855785088968278072) (lf 3178761) (lf 3178761))) (node (node (lf 10404224882845061103626) (lf 8855256894083166552088) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12685107373) (lf 1117009263874179136) (lf 12685107373) (lf 12685107373)) (node (lf 123710025162959) (lf 6125012663782550487052) (lf 123710025162959) (lf 123710025162959)) (lf 3522869)) (node (node (lf 10847144912192639614982) (lf 9150593952646429409308) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768159698950) (lf 8855401042256591503444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 882806686598234132) (lf 61030076604459) (lf 61030076604459)) (lf 3424615)))) (node (node (node (node (lf 548899) (lf 3424633) (lf 548899) (lf 548899)) (node (lf 1450121) (lf 1035922479140831276) (lf 1450121) (lf 1450121)) (node (lf 1663051) (lf 9150621006130030886998) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 738672808166719510) (lf 15906726061) (lf 15906726061))) (node (node (lf 42334217805837) (lf 1116991672963498036) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 9150539922645040398388) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573325) (lf 1103512761596231716) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798647) (lf 999889283538681892) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004497941) (lf 1035945571099918422) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 1116992771602710582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882073) (lf 792708305905909768) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277077) (lf 882809985267433534) (lf 3277077) (lf 3277077))) (node (node (lf 6375596059) (lf 8855392002071987912728) (lf 6375596059) (lf 6375596059)) (node (lf 105015844192430) (lf 1053968763756265536) (lf 105015844192430) (lf 105015844192430)) (node (lf 8634112179769926238370) (lf 765688908372852748) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211591))) (node (node (node (lf 7158066364012550996100) (lf 900803497418096664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167022243) (lf 8412679162496524402732) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 1035953267077333092) (lf 44535388872717) (lf 44535388872717)) (node (lf 110621361578709332567638062) (lf 8781505945485701529622) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 253969) (lf 117656804573248) (lf 253969) (lf 253969)) (node (lf 132503030833297) (lf 1116991672091082804) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167571) (lf 134703328313412) (lf 5839167571) (lf 5839167571)) (node (lf 1941725) (lf 936839987327451174) (lf 1941725) (lf 1941725))) (node (node (lf 100615582834835) (lf 1080992560946429963) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639157) (lf 1008908579568877626) (lf 12416639157) (lf 12416639157)) (node (lf 14832787659) (lf 909801896486158344) (lf 14832787659) (lf 14832787659)) (node (lf 3490077) (lf 1071964470836396100) (lf 3490077) (lf 3490077))) (node (node (lf 2886000675) (lf 7822230220953321111580) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 9150539933640156676168) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911075) (lf 8191237151226128269324) (lf 16040911075) (lf 16040911075)) (lf 3539277))) (node (node (node (lf 13221601413) (lf 1080949679992307723) (lf 13221601413) (lf 13221601413)) (node (lf 103915460059301) (lf 8486322028001467220020) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886822541) (lf 1103472077786349576) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177937) (lf 7453232287984164061210) (lf 16175177937) (lf 16175177937))) (node (node (lf 1695883) (lf 918844280247222283) (lf 1695883) (lf 1695883)) (node (lf 1482805) (lf 100064014368822) (lf 1482805) (lf 1482805)) (node (lf 1531270608053633044) (lf 738665108095533064) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 925761) (lf 8191264189316566958122) (lf 925761) (lf 925761))) (node (node (lf 48929945329673) (lf 810731500105793560) (lf 48929945329673) (lf 48929945329673)) (node (lf 105016045559979) (lf 1008918473160097856) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832804045) (lf 882782497342128140) (lf 14832804045) (lf 14832804045)) (lf 3457325)) (node (node (lf 11611185315) (lf 1053928081825726492) (lf 11611185315) (lf 11611185315)) (node (lf 8412670172895966150788) (lf 8412724216084984234060) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892553) (lf 765703198936973332) (lf 1892553) (lf 1892553)) (lf 3211615))) (node (node (node (lf 9740205143287027277830) (lf 1053936877918584843) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288719403) (lf 7527172400960118521908) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 1103512759985618956) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 7010555471708161441828) (lf 2023603) (lf 2023603))) (node (node (lf 1187977) (lf 1117004867103031372) (lf 1187977) (lf 1187977)) (node (lf 31339772698647) (lf 8855401025763917086774) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068439) (lf 675614716802023432) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293449) (lf 7674728341350577111096) (lf 3293449) (lf 3293449))) (node (node (lf 12550627475) (lf 837753102030815256) (lf 12550627475) (lf 12550627475)) (node (lf 12684992669) (lf 1035945568885194816) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018385) (lf 8781343810401557757964) (lf 53332690018385) (lf 53332690018385)) (lf 3522871)) (node (node (lf 15503515811) (lf 1053928083168247836) (lf 15503515811) (lf 15503515811)) (node (lf 40136939708425) (lf 1008922873220038740) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355938164155175485482) (lf 882809985133166612) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3441003)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 94566456229932) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893214411) (lf 1117010363788755030) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 8781397859094644441110) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017453136196747268) (lf 963870384875814966) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1450033) (lf 8412724202890844700724) (lf 1450033) (lf 1450033)) (node (lf 132505178579145) (lf 1103492970520854566) (lf 132505178579145) (lf 132505178579145)) (node (lf 16712130743) (lf 7010591501604692099110) (lf 16712130743) (lf 16712130743))) (node (node (lf 83417800140907063963435012) (lf 1026943869403299936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 1008908577555349562) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 828737102924939272) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 104459510792254) (lf 3227927) (lf 3227927))) (node (node (lf 10537345169) (lf 8855401009271242670104) (lf 10537345169) (lf 10537345169)) (node (lf 4765294659) (lf 1080992560946430016) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 7010555458514021908492) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342663))) (node (node (node (lf 2483101701) (lf 963853892201398296) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 9150593961442522431532) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082885) (lf 9150666049822886068324) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080995317913796814) (lf 82469278236694) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 385035) (lf 126452897726528) (lf 385035) (lf 385035)) (node (lf 3691421747) (lf 8412553067204515938358) (lf 3691421747) (lf 3691421747)) (node (lf 1745107) (lf 134703731114058) (lf 1745107) (lf 1745107)) (node (lf 8523735135) (lf 8191291208715307974694) (lf 8523735135) (lf 8523735135))) (node (node (lf 963853893275631750) (lf 131950456062064) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 136901614297241) (lf 1116994970625966138) (lf 136901614297241) (lf 136901614297241)) (node (lf 122060556353738) (lf 1071931485487415304) (lf 122060556353738) (lf 122060556353738)) (node (lf 3162407) (lf 130849266401350) (lf 3162407) (lf 3162407))) (node (node (lf 15235063971) (lf 810733703289798684) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115941660810297348) (lf 963880279876485192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 999876089399001100) (lf 16577781927) (lf 16577781927)) (lf 3342673))) (node (node (node (lf 188423) (lf 837764092583575563) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 7896044232040197341236) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 1103486371437723656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 7231979445490303877146) (lf 974931) (lf 974931))) (node (node (lf 927837190414745734) (lf 1026930672914726923) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1387139475112869908) (lf 900819989488533558) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1098999269653364932) (lf 882780298318872584) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195139) (lf 855780690921766960) (lf 3195139) (lf 3195139))) (node (node (lf 10268893321) (lf 8855247886883911794712) (lf 10268893321) (lf 10268893321)) (node (lf 105015911276699) (lf 1080976068271767616) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701911) (lf 76971719688204) (lf 69825498701911) (lf 69825498701911)) (lf 3211569)) (node (node (lf 12148056197) (lf 7822320292945868685340) (lf 12148056197) (lf 12148056197)) (node (lf 56630151028807) (lf 8855464088253328293964) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040037) (lf 909818389160312852) (lf 2040037) (lf 2040037)) (lf 3514795))) (node (node (node (lf 13490135177) (lf 1116987274916986924) (lf 13490135177) (lf 13490135177)) (node (lf 3154468903) (lf 8412616116499787612212) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 16442392596) (lf 16040730831) (lf 16040730831)) (node (lf 1108019663920054450) (lf 828752496087728164) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14027202705) (lf 1008922873824018516) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 8855446061760190873654) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254360342678) (lf 693629115311538184) (lf 135254360342678) (lf 135254360342678)) (node (lf 3244301) (lf 909828284765225016) (lf 3244301) (lf 3244301))) (node (node (lf 156132597514260) (lf 963853888912883736) (lf 156132597514260) (lf 156132597514260)) (node (lf 69823350956091) (lf 117656200593472) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321425) (lf 7453223273088327909388) (lf 15101321425) (lf 15101321425)) (lf 3473723)) (node (node (lf 11879637157) (lf 7822230229749414133804) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852101) (lf 8634112170965712289876) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962059) (lf 107758045659156) (lf 131407411962059) (lf 131407411962059)) (lf 3162479))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 286725) (lf 286725)) (node (lf 1515687) (lf 810742499382820908) (lf 1515687) (lf 1515687)) (node (lf 12101460469257547055112) (lf 9150639019429028773972) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1071986469458690218) (lf 111056580591636) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 352267) (lf 954862082686615563) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 8486421107193269551156) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 1103478676735262756) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523817079) (lf 7453340379872779288612) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111059) (lf 1080980467862077524) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 1026920779055136822) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882133) (lf 747672309632122888) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244303) (lf 7674755362948341383224) (lf 3244303) (lf 3244303))) (node (node (lf 12684861595) (lf 1080947480969347096) (lf 12684861595) (lf 12684861595)) (node (lf 96114251527134608588390430) (lf 1117015860944044096) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6778806339) (lf 7453232280287582666764) (lf 6778806339) (lf 6778806339)) (lf 3309887))) (node (node (node (lf 1597575) (lf 109960223064075) (lf 1597575) (lf 1597575)) (node (lf 102816082665643) (lf 8265060173910305767468) (lf 102816082665643) (lf 102816082665643)) (node (lf 15772278987) (lf 1053965466563592288) (lf 15772278987) (lf 15772278987)) (node (lf 62129856929895) (lf 828744799506333718) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112711552966797) (lf 1026922976333217803) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124826914795126800) (lf 1026919679543509044) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8855446076609906966728) (lf 1103492971191943216) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8121147449) (lf 828753596807315494) (lf 8121147449) (lf 8121147449))) (node (node (lf 47832447000599) (lf 123154363039840) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558553) (lf 1116994970222854202) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526426767385) (lf 7231979435594699227144) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162395) (lf 1071961172301512766) (lf 3162395) (lf 3162395))) (node (node (lf 123155772539024) (lf 1026904286380720152) (lf 123155772539024) (lf 123155772539024)) (node (lf 14161584323) (lf 136347898544192) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 828739303156154380) (lf 1892455) (lf 1892455)) (lf 3195211))) (node (node (node (lf 2483200005) (lf 774704900767711243) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 1053936879261270060) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 1117019159881777254) (lf 130305886871693) (lf 130305886871693)) (node (lf 1076488969238724782) (lf 999881586957287446) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 647215) (lf 131948912050187) (lf 647215) (lf 647215)) (node (lf 12148170915) (lf 963870381587300406) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 5534653800828964536328) (lf 14430134419) (lf 14430134419)) (node (lf 1040497) (lf 792726998811541546) (lf 1040497) (lf 1040497))) (node (node (lf 13745439023113) (lf 7822122132363240767512) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116994424628740248) (lf 1026930672914726976) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1843421) (lf 693631310173995020) (lf 1843421) (lf 1843421)) (node (lf 3326247) (lf 1071978764487606360) (lf 3326247) (lf 3326247))) (node (node (lf 15235113123) (lf 900805692213428252) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 1080973870188331080) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711999717) (lf 999876089399148556) (lf 16711999717) (lf 16711999717)) (lf 3490133))) (node (node (node (lf 1368199) (lf 954857688331354156) (lf 1368199) (lf 1368199)) (node (lf 6936768500368374268044) (lf 1008905279020466228) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465223) (lf 134699569807372) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 8781559990880253329434) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473609) (lf 954875276826345483) (lf 3288473609) (lf 3288473609)) (node (lf 1098981675520925874) (lf 8412670160794827784246) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 48934106488855) (lf 1071931485487005704) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326211) (lf 936845485422542896) (lf 3326211) (lf 3326211))) (node (node (lf 1269787) (lf 7822239225953552613400) (lf 1269787) (lf 1269787)) (node (lf 846779546229620890) (lf 1026937269984591936) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12913288357382309134366) (lf 6493929530858903093260) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3391797)) (node (node (lf 56628540203047) (lf 954848891365916700) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 1117004866230616140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040009) (lf 93464394285076) (lf 2040009) (lf 2040009)) (lf 3506533)))) (node (node (node (node (lf 548875) (lf 3252619) (lf 548875) (lf 548875)) (node (lf 1515685) (lf 837764097147093036) (lf 1515685) (lf 1515685)) (node (lf 13490495625) (lf 1117009264277127252) (lf 13490495625) (lf 13490495625)) (node (lf 16175177963) (lf 6272631657866327261206) (lf 16175177963) (lf 16175177963))) (node (node (lf 1400971) (lf 1035926879402246196) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 8265096207105371308084) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 1103492970386636836) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800663) (lf 90165859631140) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161240211) (lf 116557561708628) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 1053942376819408950) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348761) (lf 765686708141637640) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178773) (lf 8781587028970692018232) (lf 3178773) (lf 3178773))) (node (node (lf 990895282651873420) (lf 9150485864056349065240) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819316918) (lf 1080989262411497536) (lf 12819316918) (lf 12819316918)) (node (lf 15504007331) (lf 765688907164893196) (lf 15504007331) (lf 15504007331)) (lf 3195205))) (node (node (node (lf 1335443) (lf 810731505138958360) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 8412670155297269645356) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921925) (lf 8634112179761805312100) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833871) (lf 855766397270605846) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7527046286980976582794) (lf 116557292929088) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174686383) (lf 1053941277307781172) (lf 16174686383) (lf 16174686383)) (node (lf 8855446076609906933904) (lf 1103496270263746616) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007277) (lf 855775194571587622) (lf 2007277) (lf 2007277))) (node (node (lf 84023517546404981246148614) (lf 1117018061242564708) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 66524816023605) (lf 9150539925943575281722) (lf 66524816023605) (lf 66524816023605)) (node (lf 103972048137830297584074776) (lf 882780298453483528) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3326235) (lf 1071964470836248644) (lf 3326235) (lf 3326235))) (node (node (lf 1335331) (lf 1080947481909264408) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 7896161336625625464904) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219142) (lf 855760900920426508) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375437))) (node (node (node (lf 11074084997) (lf 85771235622940) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 7896026217641687826484) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301325) (lf 1103458883646619656) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194321) (lf 738675005982015514) (lf 16175194321) (lf 16175194321))) (node (node (lf 1433745) (lf 136348770959424) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 1053942375476887606) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 7453115184498247565320) (lf 48933972254741) (lf 48933972254741)) (node (lf 991329) (lf 855777393594843178) (lf 991329) (lf 991329))) (node (node (lf 48929945346057) (lf 7822194189957278826520) (lf 48929945346057) (lf 48929945346057)) (node (lf 1414164371814629402) (lf 109959619084352) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305045) (lf 792710503452540940) (lf 15101305045) (lf 15101305045)) (lf 3309867)) (node (node (lf 55528894341157) (lf 1008892084880932892) (lf 55528894341157) (lf 55528894341157)) (node (lf 7822338331541218279556) (lf 954875279644983372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1974503) (lf 765702099425329172) (lf 1974503) (lf 1974503)) (lf 3277145))) (node (node (node (lf 79791760533807327459983364) (lf 1026915282100977708) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709974640019669132) (lf 1080962874132135988) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989323) (lf 134699570216972) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 765702101304426532) (lf 2007219) (lf 2007219))) (node (node (lf 1187981) (lf 1080976068271767563) (lf 1187981) (lf 1187981)) (node (lf 1499191) (lf 8265105215404137693238) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 7231799291609604079624) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211529) (lf 7674701319752812838968) (lf 3211529) (lf 3211529))) (node (node (lf 102814874558611) (lf 9150404799263056248856) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 116556688949312) (lf 12685107357) (lf 12685107357)) (node (lf 14967038159) (lf 6272586616372495335436) (lf 14967038159) (lf 14967038159)) (lf 3359031)) (node (node (lf 10847144912193109417990) (lf 1008892086894460956) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1646665) (lf 9150548947436481200212) (lf 1646665) (lf 1646665)) (node (lf 1630363545429098570) (lf 101159767834644) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3457383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515657) (lf 1053936877918748716) (lf 1515657) (lf 1515657)) (node (lf 12175202411205714526218) (lf 1035945570495938646) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175177957) (lf 6789149499130388987926) (lf 16175177957) (lf 16175177957))) (node (node (lf 80999653353768227677749252) (lf 98964502642699) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 954862085505450036) (lf 16040452263) (lf 16040452263)) (node (lf 132505178595533) (lf 1103478676869480486) (lf 132505178595533) (lf 132505178595533)) (node (lf 7986667575) (lf 6789167522324991524902) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 1080981567373705302) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 900822184887844922) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 792708307113869320) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326229) (lf 7674728344649111994430) (lf 3326229) (lf 3326229))) (node (node (lf 4228112407) (lf 9150539907251877609496) (lf 4228112407) (lf 4228112407)) (node (lf 35738356228145) (lf 1080990361923141696) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876069) (lf 8191120057635816423436) (lf 1876069) (lf 1876069)) (lf 3227975))) (node (node (node (lf 1089541) (lf 954846692946640920) (lf 1089541) (lf 1089541)) (node (lf 6862972516324592599178) (lf 963864886713696300) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920104516) (lf 8855491123045232099428) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192090855) (lf 882787995034877974) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 385041) (lf 123151745286155) (lf 385041) (lf 385041)) (node (lf 16174686353) (lf 7379535399074901999670) (lf 16174686353) (lf 16174686353)) (node (lf 5839151171) (lf 134703328460868) (lf 5839151171) (lf 5839151171)) (node (lf 1941693) (lf 91265371258918) (lf 1941693) (lf 1941693))) (node (node (lf 118209782161559) (lf 1117021358502264843) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974297) (lf 9150611983537613340730) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832722075) (lf 936823494653034504) (lf 14832722075) (lf 14832722075)) (node (lf 3522845) (lf 114355115524166) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 8412526031313100505116) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 954873080621727816) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007335) (lf 909804095509413900) (lf 15504007335) (lf 15504007335)) (lf 3178833))) (node (node (node (lf 13221798021) (lf 1116978477548142603) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 8855256909476329340980) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 1103473177297993736) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057660081) (lf 7231889373497756303386) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433735) (lf 954873081225707592) (lf 1433735) (lf 1433735)) (node (lf 31339638579237) (lf 7822320307239519846454) (lf 31339638579237) (lf 31339638579237)) (node (lf 1531272257522401300) (lf 747672307484491784) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 794689) (lf 7674674293757002055728) (lf 794689) (lf 794689))) (node (node (lf 48932092846101) (lf 7379508360984463310872) (lf 48932092846101) (lf 48932092846101)) (node (lf 105016045559963) (lf 1026932871938015296) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832803997) (lf 76970511728652) (lf 14832803997) (lf 14832803997)) (lf 3506477)) (node (node (lf 12148056227) (lf 1080949679992602652) (lf 12148056227) (lf 12148056227)) (node (lf 8412670172896167501956) (lf 9150593979034708475980) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16712081637) (lf 792724797103849492) (lf 16712081637) (lf 16712081637)) (lf 3277151))) (node (node (node (lf 10268778629) (lf 1053936880133685292) (lf 10268778629) (lf 10268778629)) (node (lf 3288719399) (lf 7822320306140008218676) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 134702522892308) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 792723699068698660) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 112158642372619) (lf 14026940553) (lf 14026940553)) (node (lf 34638307581975) (lf 9150548930943806783542) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254830145746) (lf 8191029983444245594120) (lf 135254830145746) (lf 135254830145746)) (node (lf 3326217) (lf 882806687940509752) (lf 3326217) (lf 3326217))) (node (node (lf 837755303000948874) (lf 900803493190172696) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 851282596235411612) (lf 1053959967663112256) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 6510338129) (lf 6272631652368769122316) (lf 6510338129) (lf 6510338129)) (lf 3359035)) (node (node (lf 12282355879) (lf 1116978477951549468) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852103) (lf 8855464092651374805076) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407546245291) (lf 104459510726676) (lf 131407546245291) (lf 131407546245291)) (lf 3457387)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 7527172396562072010796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509478091) (lf 8634103170363527299168) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676909) (lf 6494019608349008805910) (lf 15906676909) (lf 15906676909))) (node (node (lf 112709673787525) (lf 1035927978913873974) (lf 112709673787525) (lf 112709673787525)) (node (lf 62126769446957) (lf 9150593965840568942644) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353741) (lf 134701315194918) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577781975) (lf 7231952430489609371686) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980732527781374738436) (lf 1026943867054456843) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 1026922976333267002) (lf 1515577) (lf 1515577)) (node (lf 48933972287513) (lf 7453313342881852227592) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277079) (lf 999903577189695550) (lf 3277079) (lf 3277079))) (node (node (lf 15100780697) (lf 9150548914451132366872) (lf 15100780697) (lf 15100780697)) (node (lf 5033730115) (lf 1117021358502264896) (lf 5033730115) (lf 5033730115)) (node (lf 195719848296484) (lf 792710504929165324) (lf 195719848296484) (lf 195719848296484)) (lf 3408201))) (node (node (node (lf 4630585349) (lf 1008889888475185176) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 8486529189186280128556) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510062301387) (lf 1080989263351119972) (lf 121510062301387) (lf 121510062301387)) (node (lf 1080995317913796782) (lf 999881586957139990) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 647179) (lf 126450682822667) (lf 647179) (lf 647179)) (node (lf 3959857203) (lf 8486340043499488362550) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 134704133767248) (lf 14295916739) (lf 14295916739)) (node (lf 8523735103) (lf 999890383050309670) (lf 8523735103) (lf 8523735103))) (node (node (lf 7896026202252887867526) (lf 131949851967499) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 918844280247222336) (lf 12416622745) (lf 12416622745)) (node (lf 122060556353690) (lf 909801897425715208) (lf 122060556353690) (lf 122060556353690)) (node (lf 3211559) (lf 1071978764487606342) (lf 3211559) (lf 3211559))) (node (node (lf 11476983971) (lf 819740898383806492) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 9150593976835685220424) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 7674755338759085572108) (lf 131407143526567) (lf 131407143526567)) (lf 3375445))) (node (node (node (lf 319495) (lf 900814488306286603) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 900818886352961588) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854107422429315212) (lf 1103489669972656136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 855768597501820954) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 1035937874518523976) (lf 1187857) (lf 1187857)) (node (lf 1387137825643986964) (lf 8265060179407863906358) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 134155184283844) (lf 74771488473096) (lf 134155184283844) (lf 134155184283844)) (node (lf 3227907) (lf 882802288686039088) (lf 3227907) (lf 3227907))) (node (node (lf 12416393367) (lf 9150395792063801491480) (lf 12416393367) (lf 12416393367)) (node (lf 105015911211163) (lf 1117004865827602496) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913288357932668993614) (lf 999876089398591500) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3244337)) (node (node (lf 15369412773) (lf 900805695837372444) (lf 15369412773) (lf 15369412773)) (node (lf 56630687899719) (lf 9150611993433217990732) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876169) (lf 91265370996756) (lf 1876169) (lf 1876169)) (lf 3375461))) (node (node (node (lf 7379382255801213173892) (lf 94566456066059) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228243499) (lf 9150485879449511854132) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 1103472078725873686) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 7674674287159932289060) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 1008922871206674443) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 9150593966940080570422) (lf 105015777091735) (lf 105015777091735)) (node (lf 135254830145686) (lf 6789140484234552836104) (lf 135254830145686) (lf 135254830145686)) (node (lf 3293453) (lf 936849882932101176) (lf 3293453) (lf 3293453))) (node (node (lf 156132597514252) (lf 1008889885857677336) (lf 156132597514252) (lf 156132597514252)) (node (lf 35738356211743) (lf 1026943867054456896) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305041) (lf 738667310608580620) (lf 15101305041) (lf 15101305041)) (lf 3506491)) (node (node (lf 12416508069) (lf 7896017206044386557996) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 8855473099850629562452) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962027) (lf 1071964470836232212) (lf 131407411962027) (lf 131407411962027)) (lf 3285391))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 548869) (lf 548869)) (node (lf 1368201) (lf 6863008545114027376684) (lf 1368201) (lf 1368201)) (node (lf 12101460473106039078920) (lf 1053958869493825620) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1071986469458493610) (lf 114355115524116) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 614411) (lf 954862086377865268) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 9150503893848021368884) (lf 11879702695) (lf 11879702695)) (node (lf 62127843418185) (lf 1103483074781839396) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147495) (lf 855774095059959844) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 1080980466318344203) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 8855473083357955145782) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603545) (lf 747672310840082440) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260687) (lf 909828285704781880) (lf 3260687) (lf 3260687))) (node (node (lf 14832345243) (lf 1116976278525181976) (lf 14832345243) (lf 14832345243)) (node (lf 96114251522628260181950494) (lf 123153758814272) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181492323) (lf 6789167508031340363788) (lf 7181492323) (lf 7181492323)) (lf 3350935))) (node (node (node (lf 1204363) (lf 117656804573195) (lf 1204363) (lf 1204363)) (node (lf 129204361732267) (lf 8412634126500250615852) (lf 129204361732267) (lf 129204361732267)) (node (lf 15772246211) (lf 9150666047623862812768) (lf 15772246211) (lf 15772246211)) (node (lf 69826572574827) (lf 7674674279463350894614) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 6346382602072256233604) (lf 1080966172666970123) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124835161333678096) (lf 8855473082258443518004) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8265082710607389065360) (lf 1103496269726875696) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8120901689) (lf 8191183122324250886182) (lf 8120901689) (lf 8120901689))) (node (node (lf 47832447049751) (lf 123153758814219) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524816023607) (lf 102263037624378) (lf 66524816023607) (lf 66524816023607)) (node (lf 103971162662587912732344344) (lf 855758700689211400) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195163) (lf 936856480001867844) (lf 3195163) (lf 3195163))) (node (node (lf 15033663640) (lf 9150620972045170425880) (lf 15033663640) (lf 15033663640)) (node (lf 15235326147) (lf 8855355999663247949896) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 7231979437793722482700) (lf 56631493189671) (lf 56631493189671)) (lf 3244363))) (node (node (node (lf 4630683653) (lf 810733698323546123) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 1116987274044571692) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 1080992561886003306) (lf 121510062301381) (lf 121510062301381)) (node (lf 1974385) (lf 1071939182068957206) (lf 1974385) (lf 1974385))) (node (node (lf 81605370723245044590002182) (lf 131950724382784) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 1008906378532094006) (lf 12148170899) (lf 12148170899)) (node (lf 1728707) (lf 6272523563778688778248) (lf 1728707) (lf 1728707)) (node (lf 1040481) (lf 7674674290458467172394) (lf 1040481) (lf 1040481))) (node (node (lf 31337759301653) (lf 9150287705672744402968) (lf 31337759301653) (lf 31337759301653)) (node (lf 1531963) (lf 1053952271081603136) (lf 1531963) (lf 1531963)) (node (lf 1810645) (lf 738667307118788620) (lf 1810645) (lf 1810645)) (lf 3162411)) (node (node (lf 8338730055520019054755) (lf 918820090991345692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 1117002667207360584) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 828744798566531092) (lf 1892581) (lf 1892581)) (lf 3539285))) (node (node (node (lf 1122313) (lf 963864887317676076) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 1026919677798383668) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6376005711) (lf 1103473177566429196) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 6789149506826970382372) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 963882479503720524) (lf 5435957257) (lf 5435957257)) (node (lf 1098979476296319140) (lf 8855392018564662329398) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232641470535) (lf 6051207670890045292552) (lf 52232641470535) (lf 52232641470535)) (node (lf 3514795) (lf 999895880608448560) (lf 3514795) (lf 3514795))) (node (node (lf 85231410240267290920763402) (lf 7896026202248525037592) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 1053958868151468096) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321431) (lf 675616914617319436) (lf 15101321431) (lf 15101321431)) (lf 3473717)) (node (node (lf 10846928735012479320070) (lf 8265105201110486532124) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821732469624815622) (lf 8265105231896812109908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664420122824) (lf 882802288551657492) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3539301)))) (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (node (lf 1351817) (lf 954857684640202796) (lf 1351817) (lf 1351817)) (node (lf 14027399305) (lf 9150593984532266614870) (lf 14027399305) (lf 14027399305)) (node (lf 15906726117) (lf 6493992586751244533782) (lf 15906726117) (lf 15906726117))) (node (node (lf 1663115) (lf 1053941275965161483) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 8412670159695316156468) (lf 12819226795) (lf 12819226795)) (node (lf 101553901283135817486237712) (lf 1103496268921569316) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800631) (lf 8781559996377811468324) (lf 8523800631) (lf 8523800631))) (node (node (lf 945853788618670227) (lf 1008923973335646294) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 135801968320663) (lf 9150666024534118629430) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882121) (lf 765686709349597192) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195157) (lf 999900278654959672) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 900803496814116888) (lf 2080595991) (lf 2080595991)) (node (lf 12819316910) (lf 1117018059967332416) (lf 12819316910) (lf 12819316910)) (node (lf 15772442819) (lf 7453250294686092181516) (lf 15772442819) (lf 15772442819)) (lf 3342661))) (node (node (node (lf 1597587) (lf 837753097467133963) (lf 1597587) (lf 1597587)) (node (lf 102816082649251) (lf 9150539918246993887276) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921869) (lf 8855473108646722584676) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833839) (lf 855766398478565398) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7527046286980775231620) (lf 116553870213131) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686289) (lf 9150666023434607001652) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609772716176) (lf 134702523154488) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007261) (lf 882796791127900198) (lf 2007261) (lf 2007261))) (node (node (lf 84023517546408279848181766) (lf 125352782102539) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 66524279119897) (lf 954865384040333370) (lf 66524279119897) (lf 66524279119897)) (node (lf 14967087307) (lf 7674728314962298044424) (lf 14967087307) (lf 14967087307)) (node (lf 3440925) (lf 936856480538820676) (lf 3440925) (lf 3440925))) (node (node (lf 2617548835) (lf 1116976278928293912) (lf 2617548835) (lf 2617548835)) (node (lf 55530236715075) (lf 8265096218100487585864) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400242012121219110) (lf 882782497476739084) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440973))) (node (node (node (lf 13221568645) (lf 954848892238331932) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511147) (lf 8264961099116549947444) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323533) (lf 134699301371912) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194289) (lf 7453223280784909303834) (lf 16175194289) (lf 16175194289))) (node (node (lf 1695889) (lf 9060728896) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 1080963973643763766) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522516036) (lf 630578720528236552) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 991297) (lf 93464394514474) (lf 991297) (lf 991297))) (node (node (lf 48932092846103) (lf 9150359763266782461976) (lf 48932092846103) (lf 48932092846103)) (node (lf 1414164371814563866) (lf 954875276826345536) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305037) (lf 828739301008375820) (lf 15101305037) (lf 15101305037)) (lf 3375405)) (node (node (lf 10773132750418740527108) (lf 1026906483658850332) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412634141899923931268) (lf 8265105227498765598796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711999689) (lf 792723697592205332) (lf 16711999689) (lf 16711999689)) (lf 3342681))) (node (node (node (lf 9740205138888510980100) (lf 1026915282369413164) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488437388) (lf 1116991671687970868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731147) (lf 1103492968776024076) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7453250307880231714852) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 1117004866834595916) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930791) (lf 8486466144289054965814) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215052822) (lf 675614715594063880) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227913) (lf 855785090176237624) (lf 3227913) (lf 3227913))) (node (node (lf 10537361555) (lf 819738703521300504) (lf 10537361555) (lf 10537361555)) (node (lf 12685058221) (lf 1008923970718318656) (lf 12685058221) (lf 12685058221)) (node (lf 123160269340878) (lf 693631313126834188) (lf 123160269340878) (lf 123160269340878)) (lf 3408183)) (node (node (lf 88859811120685952352403462) (lf 9150611967044938924060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 963886876946251860) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098538) (lf 936849882931986452) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3359083)))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (node (lf 828759099600830600) (lf 1080958476085624876) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291179273090748661770) (lf 9150666042126304673878) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177933) (lf 747680006213517334) (lf 16175177933) (lf 16175177933))) (node (node (lf 81000833945388945089052676) (lf 100064618348598) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 8855401024664405458996) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353743) (lf 1103483074916057126) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130791) (lf 6789194543922755797030) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801155093) (lf 1117010364392734806) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 954865381221597242) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769429) (lf 7010591485112017682440) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162391) (lf 882809986475393086) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 954846692342661144) (lf 6375596055) (lf 6375596055)) (node (lf 4362543153) (lf 1117019159478976576) (lf 4362543153) (lf 4362543153)) (node (lf 195719848542276) (lf 8781415867995595816972) (lf 195719848542276) (lf 195719848542276)) (lf 3260743))) (node (node (node (lf 872488965) (lf 954846689523597323) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 8412724198492798189612) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920104460) (lf 9150639028225121796196) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192090831) (lf 882787996242837526) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 647185) (lf 125351036977159) (lf 647185) (lf 647185)) (node (lf 1080961229026328720) (lf 7822257256844736544822) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839151123) (lf 134704133701702) (lf 5839151123) (lf 5839151123)) (node (lf 1810621) (lf 999890383050162214) (lf 1810621) (lf 1810621))) (node (node (lf 118209782145171) (lf 1117024658043895920) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639129) (lf 1026922978078392378) (lf 12416639129) (lf 12416639129)) (node (lf 14967005387) (lf 74772696842248) (lf 14967005387) (lf 14967005387)) (node (lf 3195173) (lf 999913472794427462) (lf 3195173) (lf 3195173))) (node (node (lf 11476967587) (lf 8486313007608072929308) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 8265105225299742343240) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577847527) (lf 936825693676290060) (lf 16577847527) (lf 16577847527)) (lf 3211601))) (node (node (node (lf 1105927) (lf 1116978478823964700) (lf 1105927) (lf 1105927)) (node (lf 103915460059277) (lf 9150404814656219037748) (lf 103915460059277) (lf 103915460059277)) (node (lf 8117504253868195217548) (lf 1103478674856214536) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16174948529) (lf 7453250302382673575962) (lf 16174948529) (lf 16174948529))) (node (node (lf 1695879) (lf 963880280480464968) (lf 1695879) (lf 1695879)) (node (lf 31339638464533) (lf 8265042165009354391606) (lf 31339638464533) (lf 31339638464533)) (node (lf 134155184283858) (lf 792708304429285384) (lf 134155184283858) (lf 134155184283858)) (node (lf 3162371) (lf 828759094365454384) (lf 3162371) (lf 3162371))) (node (node (lf 48932092846089) (lf 7822230218754297856024) (lf 48932092846089) (lf 48932092846089)) (node (lf 103916399648939) (lf 1035940071326974016) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832738461) (lf 909804095509004300) (lf 14832738461) (lf 14832738461)) (lf 3522861)) (node (node (lf 12148121765) (lf 1116978477548437532) (lf 12148121765) (lf 12148121765)) (node (lf 47833655337027) (lf 1008918475173527628) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175112393) (lf 828753594659684372) (lf 16175112393) (lf 16175112393)) (lf 3318163))) (node (node (node (lf 13490004101) (lf 1080958476085461003) (lf 13490004101) (lf 13490004101)) (node (lf 4228259887) (lf 7896107282434980642868) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 134703328296980) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 792723700276658212) (lf 1859763) (lf 1859763))) (node (node (lf 1450129) (lf 112159515197516) (lf 1450129) (lf 1450129)) (node (lf 93696104730989123407855638) (lf 963870384271835190) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122060220809366) (lf 6789095448238279049224) (lf 122060220809366) (lf 122060220809366)) (node (lf 3178765) (lf 8191237175415384080440) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 918817891968090136) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 1080981565829988416) (lf 1564735) (lf 1564735)) (node (lf 123710025212113) (lf 7010501415318493364236) (lf 123710025212113) (lf 123710025212113)) (lf 3391803)) (node (node (lf 15503646887) (lf 810742495222071340) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453641) (lf 9150611997831264501844) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307900334283) (lf 107756837699604) (lf 130307900334283) (lf 130307900334283)) (lf 3506539)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 7822320301741961707564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980291) (lf 9150612004428334268512) (lf 13758980291) (lf 13758980291)) (node (lf 15906480301) (lf 792716002487304214) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479126669) (lf 1080963973643681803) (lf 112710479126669) (lf 112710479126669)) (node (lf 62126769446929) (lf 1008905281033994292) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178579089) (lf 1103489672254357546) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577650871) (lf 828753595599355942) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840616371454885892) (lf 1035951068658057312) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953558581) (lf 1035930175722225722) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426865689) (lf 7674674271766769500168) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293463) (lf 909831584239665214) (lf 3293463) (lf 3293463))) (node (node (lf 15100780689) (lf 963853891597418520) (lf 15100780689) (lf 15100780689)) (node (lf 5033746499) (lf 128651317035072) (lf 5033746499) (lf 5033746499)) (node (lf 15906676933) (lf 7453277316283856453644) (lf 15906676933) (lf 15906676933)) (lf 3457353))) (node (node (node (lf 1409392645) (lf 1026904284635267083) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 8855464070661142249516) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1117018060370149476) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855513644349823500462) (lf 909809594007109654) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 385031) (lf 128649974513675) (lf 385031) (lf 385031)) (node (lf 3959873587) (lf 9150422830154240180278) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 134705073340504) (lf 14295916691) (lf 14295916691)) (node (lf 8523604031) (lf 7010555475006696325162) (lf 8523604031) (lf 8523604031))) (node (node (lf 963870386017198214) (lf 136348502573176) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16711622837) (lf 954873077803057216) (lf 16711622837) (lf 16711622837)) (node (lf 122060556288154) (lf 936823495189987336) (lf 122060556288154) (lf 122060556288154)) (node (lf 3227943) (lf 999910174259609674) (lf 3227943) (lf 3227943))) (node (node (lf 12013854883) (lf 8412535038512355262492) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 8634103157169387765832) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 909804096448970764) (lf 135805726941351) (lf 135805726941351)) (lf 3391829))) (node (node (node (lf 581639) (lf 918828887084204043) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 918833285130879028) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 134699301781512) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 882790194058133530) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 1053952271081603083) (lf 1140957193) (lf 1140957193)) (node (lf 1387139475112755220) (lf 8412634131997808754742) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1761367) (lf 936823494652624904) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 882802289893998640) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462601) (lf 810731504266543128) (lf 101715094462601) (lf 101715094462601)) (node (lf 855787295844221098) (lf 112158642372672) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12913153249393488019486) (lf 1071933684510261260) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3309873)) (node (node (lf 8412526040113556504708) (lf 918820094346887196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687883331) (lf 1026932873683042380) (lf 56630687883331) (lf 56630687883331)) (node (lf 16712081609) (lf 1071947978161569812) (lf 16712081609) (lf 16712081609)) (lf 3391845))) (node (node (node (lf 1138699) (lf 837768490630152203) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 7822338320538517733428) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 1103483073842315286) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 828752497295687716) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 1026937269984591883) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 8486529194683838267446) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951382) (lf 738665110377365512) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326221) (lf 101160975908920) (lf 3326221) (lf 3326221))) (node (node (lf 1279038238836817932) (lf 1026904284635594776) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956087) (lf 1035951066443415616) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709958095056) (lf 6272640659568023879692) (lf 123709958095056) (lf 123709958095056)) (lf 3162431)) (node (node (lf 1368229) (lf 8412526040109193527340) (lf 1368229) (lf 1368229)) (node (lf 48933166948361) (lf 9150621005030519259220) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411765419) (lf 114354578571284) (lf 131407411765419) (lf 131407411765419)) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p26251 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f163ed87c48f631f6c3d847a18fb61e82399c7db0e651fbe40087f48fdb20043f6479f90021e7a3f1c8010fc51b9641186e48fd3208c3f747d990461fa23c3c7870fb11f3e3c387ce8f771e1c3dd478f8f0e1e3a3ebc7d70ffd1ce63eb87388fab1ff43ea47cd8ffa1f3236dc81f0db51e3640f878c8e6f207c39b466590161992401c8090cc91b964018664802b1b9400a46df8dbe005236ec6dd00291b6e36d80148daf1b5c00a504b8692064413e83829f2701747c94fad8206016c7d64f85811a3e127c3c08d1f0d094e04682529ecb03e47b240af811202ba055c08901550b9e34182e685d31a0c1744429811e10a20fcc06503f108f6046823c846b023411a4237811a08da11cc08d04713d4e0468f528477023411d44d78d02135a09cc063027104fe031813e8283018c0a0407d80c201f2054c0890151029e04480a6815b0224056413d80c604f209dc0630275168e33f85a289bb1a0426e44d98d02136226dc68109b50b9634182e485d71a0c17542e38d060b8a355c67d0d5505d604581749e9301947a4504984c21ae2823c2971fcd1d1e3a3821ea08b018c0ae8138a087163c01950418c221ae281fc7670ea720043a94a4581ca291281ec44f1eb940ee031815b02713eee0bb8f708e933eec3a447818e361e0281cc56f206f13042a0503581f212a23c2c7d70f0940ce072814b1f4540c61798fa28f5706547d147438f0e1eaa392c81d0e491b8600a86e10e8540be01783d2a05b022c813502b80ca0bfc09c502980620f4a7eecfdd04453d6e0278f5a9f870a4432241e980ba07a2383c0f300c23f0a063c707018d409e07d902588f2036a7e6cfcd0131408e15680da8e271ff438950218f221baa80fc7270f25406619b8312a0030e7c8004fb39f66031a7c9c27b1f253ed63c987a5903e1e923cac08d050a036a159c2b301b5159636085648e0b031c7da812a8e03031c3808705103a2034375879520320f8a80ec065050e036a80dc3fd09194066003806ea02f03dc06d501585ea3e8a809c2f51fad404601b8098a01f1bbc3a5500b88c601641cf900aa01b0164805c3f707c9402632382a6a00f03b406d470b8e16031a802c6c1070d400e0638701103a1bac03750018bd610627ffc6ef0f713e5638080c690433e540f448059042201433246fd8dfa1d0a7dfc0591f7d3ff6377875c80e701640394fbf807601aa7d1c0591f7e1f5c3a181e7001e00147d14fbf80b21bcc38f8fbe9f673ecc0f647838ffa1e0a7fdc71b0e513e9600a80c71f4a1b6a3a6c7d70e991e6e3c3879a9f9b3f3406347038e06031a7d3c349018e3e9c0b34ff980b2037c04a806d1fef1bbc37d421d869208727fac08504391dde41087769fe71eec3c386fe9fe31d3437ec7d70df93fbe3628b9e8dc31f5c3704c258daa3092409c81510251c2638480c68f7f20843df4f7b857a0b6a3a3c7471ef60a82623c6d3188d3fb624e86589fd70af416c4fe98d9e3122387c70f103e1bb27f3c47b01b51cee075873a9fcb018c17e81389fc705847f0c0f303453f7e10f8fdd818e3e943a44fdb903a1d1a7ecc6cf14351cfe406873e8ddf20343774a4580ba29127ebc05b018e3ed4098477590461dd27eacb9d0d862e7a522c03900d5285652286c914291be640f86f89f3719947cd87dc9f8b021402e81b31f8a087c39e8fd3903e1d227d9cfb30e7d3f4602e8fc49f9f031c04b8fcd8e02207437b4faf81c2091c152473b8112012c05346e38096063236cc73b0e861b6437186eb0f323eba7e5c705018d3ebe7d7806e9f9320343ca4fc78e861f5c3cc4fc5836607a27e1c40f00f93f061cf84e907d53efe035800302513ef637c8fbb903e1d6a7dcc08f1f6f11dc06d4fb19f62031a38dc80d0e353ed638d8fb3901a1c127d8c7071eee04a23afc6e30ebd3ebe00383e4940318ac5004717903a1c5a7c5c06b018e3e2c375472b8ffa1caa7cfcf9f0e753eb60c781289f57207439d4727903e1c9a7d4c0cd071d1e4640e87909f4f1c9c7d2c81f0e053e660638f990e111c7638e87fd0e813e8e094806b1f431c5c7cfc81d0dd53e7640f870e9f37208c4014f9983ce3e5e37187428fe320843f84f958e86031c37187089f2706cc0f34f8b903a1c023b9c297071d1ba6374877283833e2c3ba41bf837e070433d4f91826a0c5a3b2c8210ec93e3e3418f8e89d71a441ee84ea9f1f0b04172476d90461db27c6c6810972155426b4f8b90461d8a403c5490d710bde09282f68f83201c332472f8e5e1c8e40a87c08dcf1b9c39147c990461f2251fca3f0d8a290a7c4c02d005e164a7c3c28f04693e161468236895f18442a4842308a9129625280cf095d3e0e2818f818966133a0dcc1b9036e0d927bfc36106ca02340db828f046d094e0db825304693df6152873b1ef720743ac477f903a1dfa7bcc7971eef1ff438e4f7581a6035c0194f73837206ec33d4f7181e63dbe0ad81a29edb120406d4f6b8a9e116a0d2c0f302b606923e8c81d0fa13da62a7845e9ecf032c0d44f658af63d8e23c84ac9ec303dc15b4f5f8516190a27ec4fd0ce213da7aec57d0d7115de2bb86b89eb7018407a840b00f93d6630f866b1eaf155c1b986b89eab155c35c4f53837a08d27a8c8110fbf20843ef4f4f8a9e1ae27a6c4bd097e00ca7a5c2bf06f20d2a7a4c1bd051a07e27a3c3dd0805) (q (ReplayFast.packedGroup 6 0x206e6fa81791b591ba6374881aa06f023c04590369fef00dc0368ff70ff9459634c86aaa2c7014c05541c38386071433d5161a2060dcc054515f88d60e7c1f58fb50831457602e81af0dad456e237839f0b520faa8acc1030e09455e043846d0fb5073e0d781cea2ab0d740ba5153836e08d21efc103031e016c3818fcb1fae1b6c39f83df03dd4546026807c9897453462586c50d922e82625cc4b0da62e928a7c6c3132d453636586c30d9e2e8a8a5cbb50d862eca8a4c06309f9451e26090dea28b160c2cd5125a26a036c045836486b70d6c1a2912503460dc410682e886b7068c34c838d0d560db488491450cf20d6a8a2d109071a068c1b6817106c9382e6f285eb1c15450e6ad814d1a8545060a281531c4144fe07c80ed1ab142fe23283f7217e0fa289ec27504f2377a89dc037085e025a7cac67909f5059e0c7810302cd0d6e1ad8f9509f5403e80786faa2733fdc04a513786da06a282cc04720b144d6046828f01b544ce26685268e1f0ffc266870f00d944c614483908e1f1c3c08e512f889e02ac30c84aaa25b15e40c581a8a2571b6c3765129819a0e42382c05b0e093fee07f8179031e059c7fd812aa24f0154019512585860e32891c0cf019a19023a4c27305421d247fa512184e606c4120821ea23f1924153511d820a050288dc2c106e20b9288cc35d1f0d445e07780aa86830d0417251159d4a0bc470c51138b021662888c4b30a021342887c54d0d7144362a684daa217130429e5109851e0e42883c60d0d7144162cb90e18fc21fca1ead0e108710f2e1e5801f07a9440e07880aaa203014c22083a3079943fe3b582d8a1fb151c25d84d6a1f7108c85050f985860d9232fc7bf0fbe165c32f84ce869f0dec1a750f783ba0b9a87ac69f0629136625c84d8a1e712e426b50f185820b9a877c7e90e9d43b61e285a2a1d707047bd50e98d3e04d418a50e7890615fa872c549084614ea871c54b21bd43863f487aca1bf05c429e50dd8f1a1eda86dc4bb0a750ace15582b2a1b30dac35c50d7833e036a124c29d0491435608c817ea1a71d5c12550d1857a0d42867c1b7046d433604380851263160c2f848bd917a1b244984393851e0d741c950cb80ba1e647e48f971f96002c0f450078112401a864c5490a81431e02980a8a18b0e8c7b4508381f2420a861c6f90f2543061f290bfa04201ba85ec0f9204942ee02d84e910123de409850b98b16180a85bd0b51dc60ffc76e50b587e60fe476f50b39b8616a46da50b1809602a2857c105207542b60828174a157187c22e50a985e204a2853c64f056d42960ca82f502514036072827b03664032851c5a107a6151c26b50a1898215142b3853aa0e7183c8394f9982ea043429d4f5f8106017413f81911f3119463288f5ea0871644821509f8b2619ea84ec5550d71426e3cd83e29f4f021413e8fa69fbb021413e83491fb942662a78454a12f05dc0d4444d889a062c054509583121ae2824c25f2091424e271812aa12306bc7df8f9f03cd415616082e29ccb09ec82a4e619cca16a4730508f8af606aa846cff7012d422e0ae81a2a11318443045081871e0e441b69080a10f018c06d46558caa1ae2842c5810b35420e2bd81a8a1030b241b2507f86e61864136507d8512409a83dc39b07c518de31b80daa0f310341e6504780c6411a83bc3a707a141d62409056860b0c34182867a9edb0a5c7b650738b121822838c09502361c4437d506f8c1a1822836c72502d13fc61228ff0a0d70af41a550698866025a833c2ed071541961e8861b1ed5418e0958f770dbd0c6683080ed0631418632986b8a0bf00c41e7505d8cfa1ae282dc4e902614166266811ca0af0a5c321505583664152806c243006e403282acfab1fb6079c111905385da4042828c5530d71413e377806e9f6703942008fb29f2b0bf47ca504d87360f92824c44f015509a6196895a84cb09a435a826484c301440768261207b0624053502b852e0e4280dc29701b540461a3838aa01f1bbc035500d843e403c0354ff1808206c404a8ff1043d1d1e042824103621d1a800c2a50da60a827fccfa100d53f360c4818b0d713f162a781a8874f0e9c1d2867a84c7098c8244fc183261f6a7ddc06b1f423eb27d9c64908d2123a7cacfe5020e0d941c6482381c209d402081af048e079c39e86f91f760252410c6c507090c66256903d09510c4618886730631207e7e383e48e8f09cc3a3481d81023f3240ac05d1041203602e8fb28db3017c36c421d810a0872405c0e720351596043900088eb11d42b2480988da3f02400c0811ff11ffe232900c8ffb020480847fb84f63f12037c05900dd01ae02c806a80e30164038406d80b201b20b3c08302cd079e02e81e68133020404c409b8102026a10fc085043d05a6041816882d7020c0b543e780be0f9a1f2c05f07c902560408094882f021c20b43e380be0f8a1f5c05f07d50fa602f83e883d701740f541ef80ba07ba0f6c05d03d904c602d81308257016c095412d80b604b2097c05b025d04a602d8128882b021c20a40978102025a111c0850445106604384188443021411047f582ba40aa3e0c8150f811fae40a87ea8ee320543b847e1902a1f8236ec80d0db91c4640687108fb720747ca46d7903a1b5a3d1c81d0ff51e2640e87a28ed71e243b547578f121d5a39ac7890e69) (ReplayFast.packedGroup 6 0x337e66f83f9042237c266fc2111bd913ae66f8ddf09d5337e0308cdf19b9244e2d489129bcf379c705ce0b07f20fdc7844e0b9dfe100477e4e0999720ffc6594e0784223bd2702c1b31029380e6718cb49bff09ec7e84dfda37e12a2482c0d70196112472184a8915b22b414e89049b0703940328e691b0600ec123900f0ff937e678782111dcd37de2a783cc9bcf018468d8d2107ea347a6f2c01107d5378e065801722c2440c30c86b89bb71d7c1504dd9922a22cc14e886699c7009400b86810cfe0f42492c61b1ea9247e41a89230d86249248dc0651d6a38ac75946319d1a100474544038c62018466e840309d737fc2008e00880718c4701857b1bb218c4241806119ba0fb406b80cb106a248c25684a70bb2173448d891f08060ffc28d850f1bee23ec487844721e5100e41a89230d0e1aa440b880f0f3e1f2420183ad076a23ec2a984db096212e4275890e8c63338c1fc83f307da376c6ef843d8c6210f26efc3f907ee381a6edcce307f20fdc704857b1c0d338e6ec806119c6376c6ef83ed19be01840328cd500c645e467285a9123e1a742e0867509f5377e030857b19bf33841fa8cde9bb70184671806319a2376467083f509ca337c2bd890e9bb315c44034dd58d063d52403c6cd100d374e3d2873c91ab09fc80a487183d20bb446a4807906a3d02318c025002e1a0433f83d118ed10f606b80cb094e12b48bc8f3710e237f46e986311bf210f489b90608c6301946ec85a9050211cc06b80cb094e10ac256864701aa008c1cf86310bd217ac6f1823706d6201a6e9c0651bb237f42d4828108e610ac32380d50046374c6fc839f0c6217a42f5823d1bc5374e0328dd90cae379c0728dfd050210ac06a8023087a10fc8308d531ba608d46f182431fa21bf43fe48718cae10ec225844720c244dc4388e05226e03540118dd3046a3aec0a18de91ab6382c8068de49ba7032c6e94871819601946ea8d4910e2374e1b981a890e301946ef8ddb01aa008c11a86071ba6090c2f58870a26f032c89b51c7806e3e2a8e2c00d07d5470e8078096a3831ae40bb8189012e36e28dfc5d9079d24de211860291df121441a89370a42145428488ef122e24247a2c55321e524de49b80611a6d24de24588351e8a24da8d9c1af23653ed61cf915b1f6a10527a2c3ef07ee0fd40308f451a61430e1cf8414a183063c8ac4f45804a005c1f690fd0bb20f427a0c6d511913ade0e6859c9c87009400b86170b3e0f3a49bc6cd126d23864708d1a9c7b004c00290c091c716042cb48e187ee0ff477848dd8bc2245246bd0c3012d227601280170b3e0f4244dc7c51133045c26a48359d7620d444e806500c601841a185e5237e3c3c6a08e451d7a3ce417983f71e7a226241ac89d106a0d0c8df86ab00c613f42f280d701aa1a5c34d85e10c86226c75b8e430802238446e862911c5226e44d88d707ea38f241ac5e5106a1a642914f3d8d360cec3554e2b80ca01841fa84011a092366715911291ab018c7208f3505ea16a4790902b1e8120d641a85231e7a235241ac83d0a4620cc79e85151069148e7a288d9121e148c46b48d98a1a144446c4f45907a20cc284883a9e7b018c25c84fa91ab235428e851911b1235647d852311a9227644e83431d753ade03180611a8233d42728d389c931a6c355489d913a1aaa721c0631e8a3cf42728e48913b46fc06b80cb0d2e1a6c2f285e1095a3adc721889ca37f035c8b2856e9e8707bc38e8130900f035c06584a7100e3cde06b80cb095a185c2534ebb819606aa75bc5a501ae03540658065095a190c75d8f370b523d0a721c06500c6390a71ec06500c63c0471e82f31d6d46f63b282daa3770da435c4f5586e23d528dcc54b0d7146de08b8f7b0ed21f148b851b58daa22ca785c5db07a1390e75d8f0b05e6390a8bcc0d7019645e2378c6f10f2e0fdc1f1800700d946ce13a8814a063052c81846d98db207a28d8c23d046e0b248d7c36b06c146b61cd83f107c546ae0d791a9850207a2827c48d209e1ee28d3c04b01d601f28d2c0cf019a19123ebc10102f205a23d4c27901c23f2a318c4170c621f5c3d451a3814e02ac802c36d1ea90a0e0cc8283200946860c781030261467e02d81970e1146760768183014d466e26183ab0cf5466613d81eea32f11fc2fd83ab08514656031813b004e036a8c9c0930301464625c918f8d3e19ea8c6c4bd079d462e34d83390d5545be1da865d8b06165a32dc65b0cba45ba8c4c3352235461e1d98596a30b108c22e51838b02165c21a91818f621f928bfd1050bd945f63f485ec8e5f0dcc30f80a504d506060c0872f09a540be00d902ea2f7340c74e83f31d3d43fe74a8ea10bd63aa2719c5830b3238ae87f87e69c3738cc71582ef1c3541960478089005600648328456a2f3193425651778ce21aaa3f1c54f0fc5199633291758f8a133a8b9c6150d7145ae2ab845a90931824305860d0c851f8e30b88488ecf1f8c3b34e738576044c16d4d9b85760b6a6bbc54d21e5221e12282411b35213e6bb82431ce521260478089093a116a41cc5830b3120b6047808b0a8e45aa414c829109220b408c8838909304540898886905320a44248117109d0bde34a82f6a2e312cc28384d0a2df13448b6c2db0ed61f1a8b5c4bb0a8116ce2d9867aa2d30d0c8b251678fde1dea6d6c7e30b2d))) (q (ReplayFast.packedGroup 6 0x34840b184519a46138441d42579bce026c1fc80631c52026c1fc80610136018c0b18ebb0af6452478784e9107508760cb84e90255026e04d829d00c6095c712814500c2382c77f81631d7615ec8a4821d1e01095e04d829d07da035c0658063004a005c108865308a2450477184011dc237f44368d9d01be00e421582570dda01aa12bc0df00c6387c0328e990072008437c8097013208340bb81791cea396412282571d8242448aa82f51db511461f6865319c60a7404d80390196009400b80e5115a051407f886110da246c13a8a450dd61bb43798fab1f3a1cdc3af820d0c6206bc0f485a5099e11442298cf907a216540e8823f212a029a67cc4cf0196005c26583c5023a05dc053823f054a191c0d183430bcd133e0658025002e02a41e68177099d33be012801719bf10ec665d0fd07992186456814501ca00e41f68ccb1236291437586ed0e2e1be439b820d0c6221846db84011b7121860d78025002e2184123842b03a216541e74ccb81ae032c01280171bfa111c21d842b01fe05140728ce30072035403586eb0dda1c5c37c820d1b0609d485288611b5235e466590911eca420c1768cdf20c121860118097013205e4672823f0486218472691191cd9332e02b8dbb1b6a065c8ab48ad81ca00e41f680631c7610040a98e3900d61bb437986f90ebe21b46b388ad08560264123820d1c2122b603180651c2e09d406b80cb004a005c25483cf0c8e168415282471c2121b6671844d81ae032c00b844d0632112c8b0486180c6384474180ff2149194e04d829d199608441f680d701aa032c0118e09216e33e42be857b09ba45246778dc90ca612a430d861f0c2208dc6ec88ad10da218466ac3b50a063ca2456c8ad0a0633546dc4cf987da3cdc677c21100720fb406a806500c642dc0728e0919de38ec75a814501fe291437586ed0e2e1c9437c90a51e3633e47ae857b1dce3ce473181931f5a0bb41c5834702d533e606b80cb094e3d9c215871f238133be072803907da035c065806500c6054c1ff8e351d5e03fc52286eb0dda1c5c37c8cef094e3d9c215871f02ee1ae404b81891b5d33be0318e3500ca3abc8528f131eba15ec7738f2b1cbe064c8494ccb999610041ff8f2699973ca41fe8f348e3f032c2ab8fc4899f132c08e43878f7e133a1bac54908b5095e010827504fe09ec76d91551d810876271883a8137018414e8d1b043a026c69b4223810a06cc36d409b80c2018c67783ed0196009400b81491212132c2668d2d079a33fc7e2889d00c2317c35c806100c633bc07f80651a0a035c06a80211e8204ac38c871f1fa61e147cb809b19f205d4773834706b2349c686827f05ea0e1c0d9822303de18ac2f485a50c8a34ea04dc06100c633bc07f812b0e323e7437c8025002e0f3421580651a0a032c041809b1996440422580a71a6634d412b825d08c6344c68480e922b1026e07f803f1ff605e404d811b068e08fc169837499ff0fb448484cb004a005c03084cd1a5a0f34215889d00c633bc0a480ff01aa008c0bb855719fe332c01f8d3919f206340c7836d06e604ac11a87191a1a1be404b809b01c2377a69cc06118be061435c4cff87da009400b83cd00ca0184682806319de440422580a51a6634d404384630422344c13a80e90e0a063c8ce8cf89213018c87e88f909fa15642b3883511f723ec2908908843b0a74030806319de03fc0328d0518be0fb406580250042005c7158e8b1a6a34dc0a484e30a060fec69c8d2d1dca1ad47a58d27214a1c647ce8f55043a33e40ba90fd0a720dac8d18f6b07990876030806319de03fc0328d05214a1c647ce8f551fa609fc06580171fa2332c13080a704ae33fc11f8d0d035e08727e8c03f02f204727aac06100c633bc07f81770312047401f8cca9e97018406a8ee719f20e3c35a806100c633bc07f8c5f0196005c1a3836b2346332c01f817902ce047438887289dcf00847734f4180c2018c6778021032a063c6938cf91dcf06141aa81749dcb37dc0308c5f0d723b3e87e889c9bef009400b854d1bed3ace44e86b89d1738ac030806319de15ec69c84e31a6d39a633a84da9c5701840318cef1a6e138c6f1c5090a1e20d44914ddf848a344c1048cfe9b93035c065844f1bc612a2684c27504f63422672c2470131337e1b6838a99bb157c3c3872099b70bb44064cd786e6068a669c1af03cd170e10d8f4a89d71c843c38562887b0fe41f88d1888070844772429d89d6018c14e8cd307f2372c2018cd309d20fb466f829d0b8610f41f983f919ae380c2ac9149019637a46fd8915120a050c10681a31ba23d741b9818910ce091c6ad4cd780ca3772669c0631b920a74669814d1c0133561218ece99a7100c2e1855922923804271883b103b0d0c45986cf122d10f62ac9149103a38041f68559229220741f9843c922b11c402b819709d2209c489c0e504ea1f6c38286eb000601aa40ec3ed0a462374284850f0686248a2e1c29d1be20fe46f6429f80c2318435c429d99be100c2ac914907da035c065806500c6018402b8cd719ba33646688cd519c211c40cb84e904ea0fc466d88b311ba170c25489150856112c14f829d19862074106804119a5170e030806519aa33740128017093a19341e78ce50b86244a46ec3ed01ae032c256890f0c8e148446e891699bf018466f821119b1) (q (ReplayFast.packedGroup 6 0x1854445860d111e43343f987e10b06185c44185970d660eb41db84dd11092186362889490af03b481e484385e6334a40ec39b007a0bcc40e86eb0f223eac1f280c503d920f633c831690770e6c1f3483581e202b2413c47f052217fc31f46d99c7a1b6240ec14b00e1206e0d99198900f0edc8a2471f8a0a12cc27646fd90363972329c893125a215c4798119076e31da31ec11912aa146c4ae463b8a9a135a318c15519a1167e1b2824d1efd15f62be8a5d065e25d22bec32d0662255221ec0370879158e06280c303ce148e38e812e8a3306bc13f81e68a1b03ac85844cf873a10b420a4451837a3e12226c27f05de203221ec0df227201aa201c15100d50a7e0828fe4853b18442c784210c05095e0da81f8844718ec06c863c824f08b4133412380a6029a088cce10296372a04dc3fb0866010c07184650736026c8d687931f921e343dc83b90a32123204dc3fb0866010c07185070a1a0ee486e848c80af013c206807c804b16a48d4401781ae032c032806307da0a7404d8223004a005c1fc803907e60fdc70c8e371c8221b41088d691c42037c02b84a722f210ac72385a9041a384c67286fd2355015e031802501360a74111801707f20fdc72080570af6391202bc3ed002e0fe403183f71c820fcc71b89051bee32042ac8cef01963d7412b806300ca005c1fc8e1907e638dc1068e13035e15648a483ed07ee39041088e2104ea33bc71f839f0072050c52286eb21fa015a00bc06300c20fb40658c5119e60fd41f88cf119da24144368211198a33a400b8df70af6452467a84e10222245c35c820d19ce091c433834319ad04460318061053e33ca00bc01711ba13846f1405780ae3eac0f485a507ba049c41386d7067a044409143df8aa6136a18cc1830151094e1a98252830f0bb41c941678102021c6c2412791f20f74480412391120f744464025813600941fb83f902460a74111840300ca3ae40a280e5148a09d43758fab041a3a4484881af10e1048e09381230af6452414e8025028a026c1f983f900ca3ac47988e07122a42d2093c29d024615ec8a4857107da026c01283f907e6380c0a280ff19de1134093809b053a00e41fc822300ca3af46e28f3f1bf202041cf8a450dd645741068e92824f065c23884e9043a22cc39087870d92158a091c09b024e048c0b3855909d245248da41678136049c40381239246048c41a412781361b3448f81238ab213a48a4890e804b026c030812307ea0fc427281271a5e0c6400b890f0a42061a00bc3ed004a005c0b38cca830f088c1f681870a450c6604d812307e20fd403081271a5e0a740a484e504460fb418c83df087a0d0c41d443d804a005c6bb8f0a87bf018c48b83d78ace13f218cc09b0246139414fc51b1211049e14e81230292026c2728223024e0a7c2bd914910390a7e1f680d70196129c0b3890f0a42061e1a1891682cf018c27e8f450ab220d447d85150a36248a093c063107613f42ac857b107a20d429088428247048c111809b053a0fb403083191a7e0fbc2328d31087a059c2288187032a049c695418781fe018402b81291f621c64040808700023e746678d3d0882133a093c3ed00c2026c18c8d3f07de34c40938df7031e33ec7738ecf053d059e03080651a0e035417682f5072234aa093c22301360c6421e829d01fe048c0308d3f08ca03540658057035205dc1eb857d1a5611442cf82ed07160d1c09380c70e56059c0b88cfa824f018414e809b063234fc1f78d310b3e032c0d483df18c20fb40cb818f024e23bc67d890f030e3e34759459f8446026c18c80611a7e0a7407f812308ca114406581a907ae10f402b8fb1032e23bc48f443d80ca018468382750879114603084508afb018406581a907ae0194683805704fe0bd40ca8fb108a303a421ec2111a290f5e0408083199e060c67d431980c2026c065829d024610f40d483ed01ae129c38f8319199e020401f8f3718c2019468380ff01aa015c01186b9030a0dcc1b68cfb046a063c3eb8d0f0e521cac0d9871b0dbe0f5c095431980c231841f680d703120c6221ec0ff00c215c42bd8d41032e11c42748cdd0439048e0308c6101360a740658143024634c41f78d3f0356068c2be857b09ba45246a084e911f20ec408b83b511ce222449289108247050c06581ab07da37dc04d8061053a088c0a1843d1a7e11940328d070196015c0128017034605dc1ef829f04222274721859f1a2a135c87983cf04ea03a47ac842b08a637646678123010200fc7e743df82ee119403280611a0e03fc06a8057004606240c2837306da333c67d8235010200fc071818f1a1e09ec0d98fa707be419c695443d80c231840658cef120a3aec6fb857b1eba095e0d181850a7d088e14e80610446095c0a281491a41095e04d806300c233ac1fc8e288447379c03082570136088c21e8d2084470a74030806304ae33ac07f80651a06316404d83ed01ae032c2268cc9007e18c4215843b088e3474235839f08a212b41118719214a194c68b818f19ee3b9c8304223810201940308d0301aa015c01187a50df21b6c1118417035e342c2f48cfd046e08fc126809901c23442329c25700c20a740318ceb013603fc09584e51a41114612b809b00c601842bd8d2102c64524228463184ae026c1f680d70196018c0308025002e129c1e68d770af6) (ReplayFast.packedGroup 6 0x370c0b38daa837302c403f860d10f2183c49588610b9e020404380850c2621dc0e6824b0e9e1dd447588a70856020c0dc8e571cde01440b880ae837302c403f860d10f2183c49588610102021c042861310ee0734125874f0eea23ac45380830bea08cc05e8e8f1c9e0d7474281678d7a24f2058c07f0c1a21e4307892b10c2173c0408087010a184c43b81cd04961d543d884370bd2020c2fc80b11ada14e42418081010a237c6ca857510bd02c603f85f90c1a21e4307892b10c20204042861310ee0734125874f0eea23ac45386b5010602c429c8e4b037202f602881de81630204042887704961d543a7877511d6229c39988f1010602040be885280ff21e443085cf0856020c0438081010a22344398259038a37046c78d7100fe02c4310888f0ef623ac453835d1b561afc49e40b1810202140438d8f0b9e02c405e80bb047e1874128892b1b3e433415287f70ec21ec43dd8439086e0ecc24885731b7d01fe12c80830102021c0e28d71010a363c4468dc110c2186430a807f01b208dc11c81b706ba35ec6d5864b02cd01fe4468259038a0204043861510c221e443985cf0d660f541d4807f090610dc3d687750fd2433412f885a8753020404280871b1e186422888e482cf370c360892f039a21f203fc081010e36f46da8081010a021c6c7861908a2059c30a88610162003405e80b9017601fc6bd81b7046e077c148804d2166333486587fe80ff059c30a8619010e020442a8ccd00c201fc85985cd117901fe0408087010a363c03f88e6838b09644308879111a21cc2e7842b0d66222c1d48621111e1cc43bd88eb114e217442981c511e12176041808102f90ea630a886110f2223444582590b9e10ac35980b100160004040808507aa07141d4847708fe36446cb8d8d10ba35d41078cc707ee01bc3758fab004a07fc6bf485d810202146c88855198e08546c382d71a9521561fb88548753096404280810d6621842e7842b111a21e444583d5038a185435a86ad085200c400f83a303be362c6c68d7520c20ea242dc8eb11490ea6040808510b636420e2c083010211441d480d908fe08dc11c81c502e214f46b58d731ade19c444e43a9885200c41d490df0475216e1f788558bc6236c0e6885c8eaf007400f823701b210a21eac86110f2222c30a88730106021c04080850b9a178445e85870be21fe439a875702fa21b4361885486a316a436c425990c221e4446835101da21cc12c85cf08561acc05683d50c42223c3bd88eb04be229a1eac5cf0d6a1acc30a842b015a020c043808507aa060c72b43d5885602ac00e823704760a3c21580ad0156014442d916307aa136c33c818306c1216e04180870306393a1eac087010202142e688bd0b0e22241ea85f084bf05c429f42598b9e02c405e80bb010e0204042823f0c3a186412f825912563b4c76190cd0fee0a943d88761087210dc3dd83b3092215cc768435190c221e444680ed10e6173c21586b3010602144459163015a02ac00e801f00a2137421480d9046e23c442d8621114e223c15e877b06a123c635a86b311df05c4476c53d0cf20d9242dc5cf0106021430a885b1112060c72548898bc6222446d83b111fd22260e6888890b7020c0438081010a10e472a87ad0f6605c43ba875711d6216a445c8731116173a439c5cf0d66021c040808510e523ae041808521a1237e359857e915b03340678237006210a2446c87910c2173c3598087010202144468873926621cc30a8929039a092c3aa87b108720eb41db84dd120522364308879115a22342e7888b010e02140408d8f01da021404380811b1e020c72b85cf0856060c056488d915a218443c888d0b9e222c22888df11cb033411b801d010e020447281670b9a192c85988bc91cb173c2158083010e02bc0c18e530b9a192c73088bc91bf21842e78879111622b444688df11c923a624088e78522036a472c081010e185404285cd0c9622f46e185870c5617c43fc875710d9237e2e7842b0d6a1acc05680ab003a08ec11b828f03060d8446ec6790a8122b643088790b9e222c21586b501060204042847d085200c400f83ab0a7222b46b688d381da02aa456c0830102114411d8237019a0a3c14880ab06c235cc6b78d6b0ce622762d485c11179223e04380850fde17c42c385c71179223649e86c91189222e35980870102187430c892b219a1fdc3d88439075a0edc26e890690e724cc30c887291130edc43148798d8a1b4c468486d8102021443e886b125d216e0408085114a216c435c1cd0495217e2e786b3010e020404289210c26183c435891d039a092c3aa87b108720eb41db84dd11f9173e2e786150c3623b436288f48b9f173c474861712561b1449745cf810202142e7886d10be185c308893310ee43340e68871a1a61fe242fc86d01020214476885f0c1a0734475824b21de4332436c6190c3e23b22e7c8710b9e21e430f88d30bca1b2c47845cf90e2020404281cd04961d3c3f490cd10da160445e86cb1112173c469861111bd21b60428081039a092c3a8c86d0ea1222649a861111e121e6438885d0bca1b2c43c488585920c4a441c11722e121c643886c510fa187c47a4871810202140e6824b0ea21d3c3f087e90b3a43341da88710c2243f44814871a1fa2392433c3ad221921864338861112121b63f0859890cf)))) (q (q (ReplayFast.packedGroup 6 0x5ec299868f08261d8c5708a150126248c3648907171615141db87ae924730e41db87af0a8a241a3b4c54520b91d8e3518c028d1f2ab43648a6a8a671764491811910e205ec2098cf919fa1da43638bd10d6e1514299853506ca0ae4164868f0126335c2f08c1e8d1f1b1c5ea8a9b15ba331c2c1868f0ec61b942598ab1179d2f460bd89230ed21b2467e841319f22b840498cd70f5e0ec4494c92909422d12570c5e119951da667e841302f621c44918cf9023233fc35b85450a6614d41b282c90ed2024c66b8cc88ed32f945ef8bd715c21da43e2911115622f4267fccfd082605ec4918cf919fe024c66b87af07622f0c49484a1894215fa67fc5e117c933f60bd8923082633e467e86c902f6178450c4cfd82f633ee2f08a468f5f046421c87af0f661c8c39a84d321aa12c40b2853c99f31b3c3618cf716be024c5c88cd7839a0edc66b4cf78d863f62664c5e1187d248e2ec892294bf161c31585ec924705ec49149f78b063322491c41319ee160c52f83b713ee024c49149f7940a1b244fb4a5f95121b2452f4cf794ce1b245524cc981260edc491c43919921eba058c0b1124533d629e8cf18cd61ae2438c87119a133be3618c06911b1b3444642dd8ed60b72676c3b70cb9331e57086c715ba331c5124ae194562b84663c1cd05760b72612c47f01b52f4e61f86c7183d2a6e5e986c717bd2a0654486c71501242655286c7153521c60bd80b10bc221c44848c2513ae152c4914c2597e61b242a289f512470db40b8818c90e305ec2f085d90432104c484887116ba2e745378b8f1432160c1db8931039a43842cd487182f624242f085d90432104c6658c0317361b245238c3f039a024c43889309213176410c84130d46248c60143cd8bae0f32155c051015105ee1b58c25121205ec663905d0a6a0d8c1b282c905560e42663c8db184a05ec601890906d62fcc5cd8cc70cfe33b408c8ccd999a24d6367893499db33bc6658cf10d9233b45c74cf199da30fa677c6cf0d862d7c5c88ced876e33b44038ce78fca1f9c3b587c519ce0b72676c1c90562099a155c0cd01b20aac214826b003e02a2674c62b14d1339e33184d299cb1f1426a4ce38d122dea66bc807230210e20bdc17b19a3178446d417b8bc205ea667c3b70b2d2eb61d5859282f717640bd48f5975a1b3447a417b98060864612890908262fcc2a28cc70cd614f40b28b9b1246332c0bd8ccd93ea1b244eb417b82f62e3c49883b70fee1ec43fcd0e7086905ee08c86c9187e24c43fc873502f5332e5ae86c917c9248e36186cf16be248c5c84cc98fc2165a4f5c9f50d8e27aa663c54521b124ce23b8932920b04644824923876e248a662cf211e360fbc78b49098a9605c44844c2586d615246124c47852e1962615c6d50d8e2342614c2b10cb1309e5fe88f2984b1ae433e890392062fca472c8e50d8a1b0c60448e598161b2c60648db91ca1b2446d48e596da1b3c606488f91ca223a5c1cb830da61b3c36a8c269707309436686cb170530965d086d11709308e2a7890298073f543648fe897fb17845f9cbf317f71b3436786c3170d2fce5f986c90daa30aa5f9cba50d8e2e125d6cb9d0daa308a5cdcb9b17471b3c4394b9b95661b24537488b97361b344454b9b953a1b545374b818d9e2e6a599c7c50fc90b6e40887650f7e0b6c33184d0963703e42564a9f953e300a558c69909e92a7e3148bfa948b189c3158bfc9293046408b89488a17142c2908bac92eb131433d49238b06248c2cb49358d862762499c47f0cb124be33e8c4a925324a436486d5184124a65c886c716f9249636486cf1675070686881c11fd5248e87085f0924324845b686c516d1248636486d31815247e3128c00923b247436486d517e524765b186c716d917ce2c3862b0be523ce48e86d30daa23ca48ec91d0d8e1b145c1491d97461b445c3491b953e1b245324917876a3e0a48ac6d114d9244648886c9188d24467f78b9a920f241c3648c24920f241c5c0490f863a1aaa484c53d0cd64362483c6c7173d24163b58d9a920712742bf490192021b143698a7092032ac43648a6c91fb1b0c3658ab091f72acc3628aae91f32ccc3648b1a91eb1b3c5c048f398521b245c148e78a2a145c5e048e58daa2db446dc6c316d522b63618b90914b06f4146823c913b145428b85011771223e5f886c317e5223636189ec91171b0c54f48898d86257a320c2910c81221e28a851714f921f653788738d8629c2436c0e7209d218602a90a290bf06447d3485d83223f7240ec3f310391bc607386f0909f221c42747a981021ea242dc3b323052156074911e901311e42b7480181ce42fa3fec19721751d8613a90328e3f1a2438f44038072100a093c613024d1d5e07b81aa8eab0104672474f8a9e4192398c19302d51afe2a491848bf31a048c845f581e244ba0e7c03b039d173e07190688aeb0a2480b4565832a42a2267c46b0ac911d60cc8474886f017c40443d5806e200212fc54b04bd0ea623184ce84b303c48b042538a96451a128c0f1209108e606f87fc838b0a3c12941b9851a3d4a0b3c6190c1a185c0588167019e23c405641678c32183430b80b1085223c400f80ae816322b43ab80aa80ff218404180870102021443c807f0c1a184c307887712560734125874f0eea23ac45380b10372363c6b885f506ba) (q (ReplayFast.packedGroup 6 0x1b3c5b4425384a6283c18d4a21876e28ca507c66d144228f218dc2531896309c1b6855120ba0c6c5074a3d8cf2309c2a8836d02e2438c2a08569085228e600f88d286370c6c6134a37978a1b245a4431b86da154482e867902e21504222818c84a7094c18d492394321b245234723978e0e263648b4a86370c6c1b681710e4600741b68c270aa205c4469431b8636312c30b8c2706da05c41c480230e450e262a8836d02e22a6c1b08365033e15a489a431b94620c6c1c4836d1246309c0b88723033e008c06d841b0ad2097a519c3b51751240e00b88aa8adb155426b425384a628c21dec3bd09b5094e1b681710982094c2a583610e4615042b68389004600c42148903224928c61b6817113c928ae5d2832b135d28a60ea81db0065289e34f83371f21117e30b845e944b1e2437b4a058fbe281441c4a218c2e401250ec413126128561db83b5174d283e2f08620940b072417449ff8c2e41724fdc5830bdd092e0e6824b207e0b7a4fcc1cd1c6527ae0e689ea8f0f1e1c00a49f7966616724f8c5e111e5199634884b30cc9130e261867a93db3e743c949e586ca44241b04883822e220a4eec47d0851234e469818c939f0cb456149cd94ca0c9c52749c995fa145456c49bb93762d8a443c88714fa2a7428a8a92910f2724443852114e9272653c851b151926ee2908b3e92a32b8c28d8ad68afb15f453e898d06562d2a478c90912a2254c193895c913b11f42b74807952629841938a4a8a17201c4784509937622742858508938f26c41af49bb9392271c4dd49c997ce2fc42878bae938f141428d8bb69247022c01487228f5738a47528d211dae37c4777827f05ea051407287aa9213241c491890893772ef42818c0e8a132fb42848bb2936f1a143458687161526d61b08363011a26c24d9c08b011a0d8a4d8c2cf05a200ca4b6c08b01120632494c68b0d122b12491c32d063e0cac4b6490995a20c844c3490786460cbc196896291e32bf418f8b8491db19fc8b948df874610a2446c4b109b5201e191832d158d114633f861b20090c6e34d82c906da0d7c1b0845102da0c6a3fbc61921b11ebe15682168677151c26e431b8636221419d813a8f5b161c618472386ca0d8414782368d7719dc1af458d9ea21aa20f9c1f30b1a071a058d0fd0161197e2a384bb00aa136a30ac67d05921a6c33d4485890a1972299c4b309430ed48b78485a2ea1f9221cc6cd0d9e2df221acbc70d8e2ef20becc3f0d922e3a0bdc05507a1059e1db865e816305f40588c070d922d9a058c17b0c32185c058817d1246059c0bd817d082610d42c18439039a121404989c9076624745e78bb50d922cfa242c617179a1b245a744398c3228c43648a0e886b18545fc86c916c9059e0bd86190c2e02c40be861502ce104c4fd8a7f152226cc54a8a8f0126160c3638a8d179e0f2c53a83b3087236cc3d686bb22f905f60bd86170c32104c058817d0a66185c359868f086a12144e38be30d922d62242c6170c2a1acc5ec8c3901261b1c3d78c1d07622f3c5df44358c3228520bec17b0c32185c058841302fa1c8c47684a1039a0edc40387f70fca1ec421a8483090a1b2436388df13991216241888d11be27b424285df13b92236359857f111912860bd86190c2e02c430a84a113e21b244e744d5a2da1352250c8ed02fa1c8c0bd86150d66104c04987af076212843648928894305ec359817d0e4623b420980930f5e0ec430a8bc30942177c61f44a191da104c0bd86b302fa1c8c04987af076218545e186cd09423082476c17b0c32185c058890702fa1c8c0bd86170c2a23b447881cd0fee0ed436386c90c2e2cf45e78b5291e31b245aa48ed8c2e18545ef81cd0f662f943fb83b50bbe2eaa3fbc11919ce45123d9c6cf16bd1cd667287e48e4705ec30c8617016205f439187350d861b2430c85c914311cd60bd817d0c32185c05887231436186436785c9148d1c8e20987230e6a0edc30c86b308261ecc3638ced0fba1f943f487b114be10d48738a388f67186467b8cfa8e6b185c30c8a291456297c3f986c70fc228945e7916f14391c8e30b86150c32289c52189b1147a046452f87f30e461b0c3638a41146e2f3c51083b11f06134c51984b1156105f60bd86190c2e02c420988f10fee05f44dd86c30b9226e20bec41302f61acc35a86190c2a185c05888f10fee24244da83b7012610e43d687b30fd21cd4498821911da05940be49b588261fdc30b8a890d8617245434909954a1b0c2e48aa28fef1fdc2c18909076e27dc4dd89b7220a297a484c7f70c2e2a245428a5f0fe61f845408bcf22de29ca3fbc6170c2a2a0c5528aa1136a297c04987f70f622422478c17b0c32185c30a841313fe27e450283b715c2186430a89ff0b0627948bf40b18d6602c44784909887224241d88a7b179f1acc2504ae18b921b0c5014add8b0e2ab615d86930dc927ae15d82d8911b22344f54a9b86da05c467a4903813e06320bdc17b0a9217844814883a2da220a500c2b5204527ce6748a7093cb280450249df85760c7c0e682d8939310e48c0859a938f0edc04987ae9247279436489c882f705ec66848ef80a202ba438c6a311b514ce4f986c913a505ee438853302f623bc49186c90bc2275a491c5e113e9241e4ef86c9138d23be49a85338a960db4477417b8a6605ec2ea8c0282f7) (ReplayFast.packedGroup 6 0x29f633e868312ba147453e4df78cfa1a043418a93132a044c4f148298d5e1ac4340868312da20a26f3c6670cd6018c27d4de38d92306a4ccc51f133134360238d0c9bbf1a041b9909c9bb3007482f42cb859600ca60bc481182d372e211825e963f284c5c9821b163d187633f8fcd08a618748b14023806200a4011801d06da271a6c7cd8f1f7d372625c869f026a13ea6e2c6b30d6e09aa055c04b0155370e1c082bf06952ee62c58bb89b83193c4134dbf8daa12426dec24701c21cfc3ae90009b77155426d4db9866641526dbc49d213136d631a90b89b6702341488c1c9b5f1b0c4c44a7b8ce229ea6d5cfc71bfd36a65cc8b1f07022b2a1a8c47306a1368606f806e9b3f0a4411e4d9d8aa61372331c66309d924b607c857e91270fc48a5487b925a21ec0e688929b3700ac1e74095806e02526cbc6cb1359040e081812a9b2b070c11a4d9386ba3e626c8c5a11ad9363e7fe82a09b1700dc0364d898212050246fc47711bd361e00d8d86869b0afc1a64749836209043a44d87805e0f3a6c2cd851d3e0bd47754d8585e60bc4755478f8f1e1bfa6c1c5e5234d35fe082813a9afb03cc0d54d7b801a35e600988149aeb0e8c4ee4d0b8c1e342a6b9c423219135c608b91bc91070aec19188829adf015481481de9adb01540ef47d386d20ba21d5c6750a7a15041d589dc8abf157c0b487270fa535ae35b84d69ad3015456b4d6780c626d408280329a832c245cb831f155134f604580f91f6d34ee02c90029a730bcc7c94d33832e138c5114d2388e246b268ec4651a2b13948d640f581ea01848124d13811a0a3406d4d1188d60e7c1f1470f80721c3a687c19720b534361cd83f1099a0ee2320c5ff0c81342e2c486049a130bd477745af81ca01ba0f2c1e50b5d341e1b68360903f11cc0d7881e9a0b17fc2144cff80ca018c33b866f062d1b9615e86e482b3039c0ac4cfd85721b9267dc291038646c2370c1af0dc21462378c4650de1215613c88548ec30bcc3b04bb98c1a2ee2563c0a5158d33e61b882ea94e7152c5394cf58c3643b2093c36b024d1d5607087548d7f184435f4cf381da44b25e1c5451785051e1b481468ca719fc3294ce980b63ec231ec28b214d116608a863c88af1164359845699cb0bbc28c481f8b52207c0124cd787fa00f40364cc981064302663c1191ef530861b786b8983b03e47f34c178516405a566c6cf1599302603d8bf9826a058a5f8c1111be234840a28e2897df0224047845c92eb022c047854085970b2c4ba4a5994b22b4c1918a7097cf04cc18b4be383ea0e3a5ecc6710ce6043a075cb13174a0c7c55940ab81d602aa5ebc9cd173528f63618a2a939b1b0c367832315a526ee28589cc8a2f221c4dd831f0a2d242651e890911e12966193832d14b125364a68806973f2e642c38b9e97ab19dc3378314931b26343618a868b7f16fc33d4b4b9696236a4b0c37b12c1272613d86d88a2f145c4e44bd1819a06aa558cab117492f3e019816d13692f361648b3e89871a7c2614b4b9696140c5bc4bc58c7218120c2c18517852a2654485050a362d025e1c56722152efe36186cf13112ef61b68a8e977318d43024bb7811602341b24baf9dd23bdc3608ef8909f213c75f8d89048e39aa56bc08f15ad2eae5d58ec51b42091473b4bab975609041238d92975735f41218e70940f0dfc1bd8a0697530b2c5d3c4c1231d2e1681c853e8b9f010c2e74b63836e08ea0a3c2c305c904460888151028e33ca56cc10502712b5e1d18032944703fc095495181de288a290c13b062d145e4a885210a2d227644e854095ab0a5c3224abf96c6291a558cb3b06f22c4a0b7c54b099205bc55889dd0a812ac62a58ab10a7a10a40b78f748a2f2b5456b851715b127ce55f89f2956b0dec55a4b81807201b2596cb6b06f62cb25bec31716cb042433d4b639892086c59d49758d3e25d25acc6090c7208d251dc2c5058e00ca165c2cb16b1288e8d286588a2b288c51d8515145d2d66166803294d711e4253491380ba244a4f9cb2507022b424e7c9f314d525e64bc89ce898b1a7c26282cd0cf52d262aa8f4d09ad2cfe34f8f90967b02948b54b17826a0c4253dc679062528ae58b8a7b14562aca58bc989174a0cbc5384a7b865a29ea55cc37b06fe2ae24e4c9c915d126ee4dd8b4b16d614545c249bb9376146c28b8b4292e70de44b94afd962e0e045614abf86fe0dec55f4ae38aa24172570c6130d712b1e2ab90aa9563152c29d4aa38366217254dc38f06212a463098373151f154435c4a8d86da0b92543ca8d150e1474281899e951b2fbc4cb85111769273e4e78b6a92f325e428289790a3e25ea543cbbb0a0e263a50fca1f0da61b244d64a1f930a1b144c449938a26264a4bccb610a2625e24c6ca87131a14742838bb8935730244d58507182d273e5bc8507130d25364e786a30646201a4a5c94d0a36147c4a5494d943e14944a64a89967e143c5b04a8797da26542888bb2931b2634281899c950704e427d4a81959a260c0928b7493f327e450d4a7f8b06461a53dca710662257a53cc6cb170123c635188f106620ca452445f1843217c2539c1710a812996123843c949f19e426b45f1882617c2525c4970946449251ec9091479290e2c185ec947b23c4537832514ad28ce40886a893f30aec4fc4a0f8d9e1b2c50b431b8d96))) (q (q (ReplayFast.packedGroup 6 0x3586079815b027635fc09f919500363514176828b052e0a4414a87071a9a35446a58d491ab203a40d98f5e9a7f12046748d5c9a63039c03742a7981e0a9a67ac241054933a62708d5a902b017438588150e86004c20c4ca7810a3812650c5a908e63f2439f83e5191f004c0124c8798fa31fe1078cc298fb03a41408c6987ee0d4246fc43b11bd1fee12087fa98b711ac2328d571ab2023c07a4c57833206446ae85391a89314e6a1914320290a9e1538cc2989b3534153c27901d20fdc1a88d490c9211940ff8d47007601bc37986f50ebe1eec6df82a6981f081c1078d491a8e207c604c3f51ab52f4e5e981390036356c1fa83f91ab21c1c6614bd386b6056c6614bb582be2e16661835b87f2356a0aed04502ba041409f8d4503223544894835a967300946aa4b378b520e6c23983ea8b6f0d4c1b98f868b6716dc2d94b1d963a34c41fb8f2e963b0fbc1f98d3e957b10e45e94abb9b522ce41bc8b0a95632c145c88379166d28365068ac907022c72506c37f06f62aea505cda906fe0dec55e4a07940e282c1bc8a0c92e725844b9898892c325844b749f393e62ac25b0cb61048a09046b24b619ac2090c7074a6f96d6275c08c8a6e932f02144cb4b3181be3fda4dcc9b904d92cbe073840109223ffc0364b2d9fe6123a575c3a307a1258e00883e292c325844b1499d933a036a4c5c4cd07e2262a55ac37f15692b0e5758b2f06f22db253ecb3115ee0de45bd49e986aa3ea24edca2905cd273600e803107a12376047808d20dd1346259850509a10d8e047808d01160d8c1b386b711b92716044808d20fd26e600c80291371231e36786cb118d26e615881de936b19d4304499d81a6023c0458b84932f09f4674498f848a090c6e7495f8c3e3d5a49cc56f0a8a1502424c0d301a2023c0468848919b2334369893892b30234045836921f1251e21b901f0e61250e30c905c878b154c1e28e6919e922c601784c702ea4322443c03302e626d22e0c41b0ad214ea27fc08d011e41ca201c67f0cd2199c33e85e7040617020a8c94309fe19f4340888702a226541958b6a82a3221c0a182d7116213fc0a8831d0cce19b433e86810d062dac403831f0805221e27f8117023219f422c867d110e23ee0ce8ccc88073e4409a81ff040e100a458c4ff0cfa1a043418bed11f62a62426c0f322a113fe27f86cf0d0621ca201cc53128e314c2018c7c89ff256418e8323065a1b2c27f85e316ee302456744ff865a0c8c16b895902860c74333866d0d0221345b08ac311623e4409a90e9052607fc10384ff18a631f406e8402909b0cb44e68829065a046442682d712b20c74333866d1f2243a4149895f09fd213635786b112da21324afc19b01e627140ff8c53191e0fdc64549598d0619f451e44ff8cce19b418e8f9100ca04d40a886ad01b613fc32c867f0cfa07dc2f344f9a15a13e227fc0d70cce19ac7b684fe92ab17042f34403880603fc7d0812c91f727a408b899d033a23ea414c6c316f50546414815112aa0b5c18e86670cda19f4105820318fa0c5c641894905e62bd24aac31d0cce19b433e86831532298c1938203062e29320a8c82902a2050c07b81550cfa1a0c0ad8cbd18c2039c01c89551532298c193820b040601ac6488c9d0dda424439b8281039e330411f863c92ab055416b820b19212526191832d1589054633e8683041625540a8894905ae2a641988a6292ab19f43418959133a0cb44bd482982aa084c105820312aa20a407b8cbd1bce32746308c9102a2039c7df82d70dd61bb47d5873719ca073c658823f051215d415b856b03552556101820b04260c740aa866d02862cfc65e8c9d18c232440738fbf0dd63eac6729131196125261098c5291f723ec607494781ce0394653494581fe04b20f5c1af03d523ee36a8b788a33198416c429f8f221f2a0aac1551bf20a7c08b85190d8605546fc829f022e146428d898f0bc6365a472c0711047408468845198cfa11664d786c9130d0bf621f80f108ee12a214fc67d0d060a7c53e85e311f50a7e341851b0a3e385c4aa418d92b61b144af41559bf21a044728155132e19f434086c31329055622c8df90cda1ac433e868102aa05240a98519181a06348d38c5918a2251c0c182fd06c22cb462d418d8d5e1ac433e8683031a0a7c17689488a331a044a2429f8d5e1ac40c68823042a31446268205041a084414f8c5518a6315c62d827f1b7a1462411cc7f18b231a4109820f040e32846438823192d25261a28ad918fd251e33e8683068a31624a2c5250d862ed2472c5e30cfa1a0447244599bf219f43408459137237dc29289430226276c2f188e492871a0c33e8b9a88b337e434086830cfa250c4a2845912ad25166fc89430d0204648a78df692871a04341867d128a251c4a186c31291116622c8e178d0619f44ae85e30d96256a4dcc67d0d06147c08b81151371384e13a81e89c23112c1e54e0b8ae212aa704c7cd0a4e1b342954e078f221e2a701c44b218d235e0718d11085e235a6fec1951445335e0738cd693d319f434189e8929b10bc4364807929a201c574831f16d515ae357856b092e15fa6fcc8870cfa0674666867d0d021a0c5cd811911b5307e4f2838c93d32a6433e868117da239e08c89e8910f19f45f945158d0619f434088870cfe14540e68bf711ce307a5fcc33717f1) (ReplayFast.packedGroup 6 0x35240828d45010606441a98d550b52057c2268d4e82bf02ec6a485a900ba04146a28083016a06447e586ef1f92150c09f814302be2ed471e8cc28a8702ec6a485a9020a351404180b50322336a1c1c1a10add0d4e2398d54840308f48d78236817704140848021004e02ec06e8e3f01b607ee6ac847708f2150a05dcd5500be04146a280bb061235440c882ff1a9e041c0848c65061e19ec1768083016a0d4c6af85bf1ab21194384878507060e546a681fb040230246a38cc3007634ea1c1c191016a00b482583831a960d1c2fe8d9e8b7f04146a280bb05da0c246a88d5506a6357c010802718390d4e02f8191010602d4010802708e61c2406387850faa03141a98385a27e036a1a9cd5908e6064405a84791aba1b041c286d50ac1031610383a1198502ee6aa8c650212041c01681f9017e357c0828d45016a03141038cc306a602ec0c98d5d08f235641d0c20318990d4e072801481eb10641a383a08177319405f82071986357c239805f010602ec17d40c581ea31940848107005a07e405f80c51abd0bee2de8f8a818b009c01080db227e405c62640bb98ca050c09f869d0b6a19ea05ac27106a6357c01680bb016a16e40fc40b5859a0bb41a98d5f018a02ec05a8c650406353413982771a9635442fe830906160bec33d8d431a9e04346a280f502963eec2dec03b1075167e01d8ff902510d4e1a980ba818b02ec0628d5f06a709e400a40c5817609c407e802d018a11ec240847f1ab235546ae8d5706a607e41768c090b3e350c2748d0f1ef234422cfc02d017609c41a981f918ca0414084830f0612354467d8e4a86a716e405d40c5817609c40108027005a036c062823d1a9609cc6a685b9056a18fa062c02704e2008405d802f003631944d884c90c8a02fe2de85be8177352413f8d5104ea353401380bb004215d205dcd4904fe3544138838f0502357c23f8d571aaa0e7c2408d5d004209ec6a582751a9a09fc6a880c5017e02ec07e802f0036009c1a389b106ba0d4c6a287310e521cb43a184190bd2167c6a381af0dba00ec1098cc298b7016c02e8c5b1a85392e13e8d4a9c8f16a471a4e4585163f9a42ec85d1c6b080c6a4485d8426330c2d284651c7e017c2d48d5f09020a2c31f90750bd2354471a879501b6352c04581b310ba351271ac27f00c6350c0ca90311c69390e2ff91a49c8310046ad4e3f81ce387a71ec06d000e0f9271cc3ef20f538d61088d4e9c67082c6a34e2ba286330a710c0e51c3f000c6614d8f81ca3efa69fc2051a9d06e6072839504ee363c1c1823f0482352c1a381b8907707fc6a348218076351a3c1c83b1aa51c1e3ea8796873b08146a442a3840e080c0ff85b91986351c6aa82a7025b0a54321404d88c60e7420b401584063532001cd550006354410382a31a91000e6ad82151a9e081c109820f1a92351c0d780151a9a09d466987450f3601346af8297025a34fc0798003235a350c6a9815b00ad0a8e1078d47042a353c672873f0eba1d043c182131a9a0e54177827f009a357c1518d4b0522023407980611b6635642b180da8547083c6a3824105460a840598820802b351c17680f31a9201746a782f31a8642bc81d815b1a8a006c07e813f00fa015c383808309be0fb46a98d551ab20124232839b213600520f7c34902d5003e0ca805b05ea387c7e58fd70e7e003c0f74e1f8012002c7a14e1984e20a1c1448d491aa206cc17a81ef0e3a468270bcd43061235425b2c3090282041c5b24e0f9f3e01ba702c273048240447fa416189be13a40b04df9854e330a097c71713ce0bb418482fb1a86353c0a5812e93cf16e47a446f19a9e07f46a343a18bd208f20cdc7970f323ddc7cb812b001e07a20c0cd5d026a37943c88143227e066c0d083f71ab615cc27089e70de246b41f187cd074206042934df7810a09f47e54de580c6050c176846102b6330c6ad8df71aaa11ac2398de51aae357c6a4808f052a036a6fbd13f1bcf11946aa4de5816e031423083f908d611cc6ab8d5f011e036c1488d4b0366079c7cf80729b9f0e9c8934da980ca31947df806b1a8e00d40da803d00660e9c6a94d9782ae356a6b0c395032a353c17f8d4298b70c246a44c0f841e351a2b1c1af04ea03a4240847f1aba355c043846500be30246cb87991f923e5c7e581e7032e064c1768d43215e3512153cc091a9a03a401d806f0dd61e446268d5f090211fc6ae8d5719d234420f6c0f3227e330c604803b1a6105860a08d42825b11c462d8d5c81eb081c6614003829e09d417981ed035e334c6af85630e821d147d58f770f361bac8d0812d025e35140088003016606540cb808b07c601ac6a88d5d1812330c14b80f51ab101363118c0f1b52350c1098d4d009a050c0b08d4f1ac207b613c84730b520bcc0f687410e8a3ddc3cd8de50259013607980571aa60e6c0268707054e3562026c0f300ae354c607804d1a8e2cdc6b04dbf8bd244846a54b37966e16a43cc8f97235536a66af8c0f01e6056c02b8d531b52356410787071a8e006c1098207207635346a4913d05da2cdc7e38cd29b5336a46af80f302b6015c6a9839b054d303e07984df1aca350c0ad8c0f00ae0e6c6a94c0f82b604ec00d8707181e35626d4c2131a99365e1cf846b1a220f9469f8d5f0b5235861038d489a7f137c69f8d651ac2350a6b2c4e51ab5)) (q (ReplayFast.packedGroup 6 0x2140438d4b1aae0a442fec5ff02e608f21c2c0bb1a8602d40cb8d5509d2082607e91430e0907ee8658d7b07d505ae232913e820f041c0fd8d5f0042009c1458475202e07ec6af80bb1a86063c0418d5500b602d4230847f090211ec3858d571aba35643cd839f09d230241f141078176350c38e8d4902d60bd46a882ed020e0e420b5c1071aaa0084013816b1a9a3884394416b88c211941c2410783f6357c38e8d490176350c0c780b501fa0a5c1488d511a960d24083816a83f71c746a480bb1a86063c6aa80b50b5211cc0fd82091a9a38843a182f50bfa3542104c1fb1aaa1c746a485a90176350c1428d4b1aca38620fdcd550e3a35242d480bb1a8603f401080270e6207ec06e8e3f0e5a036c6ac82f508f211dc6a88d5d1aae40444a341fb9aaa11cc38e8d490b5202ec6a1818f0106016c05a87090e163e5c3cd8743041235340fd80251986004c00283eb024a3e2a104c0bb1a861c746a4874305e6353c6aa8473031e02d4041805b0e123e5c2d482092356351a3a1cd5508e602ec6a1818f016a020c38e8d490b522032398cd5508e61c746a485a90176350c0c78083016a0bb4406872d9aaa02ec6a180fd0042009c06e8e3f01b6356423c84771aba1ff46ab471d8e56059439687310176350c38e82931aa21b54394471d810602ec6a1818f016a059439687311aaa03f401681f905da1c72398cd55017600b42398d5f052a07e416684c9021d1cb639580bb1a86063c0418d5500b602d42dc8d5f040e11cc10281ff19861f6c6a78d470dd6052c7df472b9c420052394cd550176350c041818f01fa02d438ecd651fad1c1e05d8d430dab0bc469f45fd85120a3c6a68d4b1c42329a2dfc0bb1a860084013907d01f6354480e82f51a9116ce1ae8d4a86ef0ddc03745438b5e0dde00281e686a7000c71541ef8e3a206a083c7290e7e06cc07ac2f503cd02ee05d81ef1abe0a546a480f50522352c1458d4d052e35447c982ef1a9e0bb40828d45069238840838367041a351c1328241140e1d2207ac0bb03de357c0828d45052e35441488d4b069203d407e83530e7907be1bb873d017607bc6a682871a920a146a581b316710dde0828d45017607bc6a682891aa20a146a5834901ea03f41a9c72702d507be6aa81ef1a92000c6618059020a351405d82931aa20a346a583491c42033407e847310be05dc1a983952116353a1a9ce210e9220ea0fdce210b5246cc60741ef86a6388470f80f500ba04146a28083016a3f2c6aa835b194103d605d80cd020a351405a8021004e02cc0c981911aba35447b680030526357c6618d491aaa031e1ad83508177355407a8d5f004e008406380db0176352405a80dd000644fc0afcc0906a2330a07ac0270042031c06d815f1aa202ec6a48109020e31940fd83771aae07bc07a86d50cf617f41c88d4b05da3e4c39e87a50f0903d60af80f51aa107be63281070212057c6a881fb06ee355c2d281ef1aa90dde2fd80f50cf507ee063815f1aa204240838c650b662b520f7c0270042031c06d80dd0176352405a846b000644fc60486d9198503d61868390818f35540fd8d59017635240f780f51a9611840af8d5100ba04146a28083016a03f41bb8d5f090235740c980c70e121cac7cb873120a63e4a1bbc1b308c204146a280b5004a16a43a28ca70f36064c1bb8d5d073e11f46ab41fb83de03d46a58461019e057c6a880bb1a9204146a280b5004e411c23c8d551abe35742d48193194d07be08281091c7e07ea07ac461017635240828d45016a03d40c98d5d090211e40018d5f1aaa356466185a918121b6207ac4610176352402e81051a8a020c05a80c70e123f2c385872b1f2e3f243a180f51abe07bc23b8d551ab216a4647837788c230241f241ef820a351404180b508c202ec6a4805d018e1cac385874301ea357c7e58fc9019e03f400d802d1aae07bc11e83470e62357423c8d551ab216a41cf900b07ca330c1f68bd3026601f20f7cd5708c2020c05a805d0e161d0c2f484610e5903d623080fd005a120423f8d551aba355c398839f01e9057e05d8d4900ba04146a28083020e02d407e802d06ee06440af84750b7e1cac0f78461090211fc3858d551aba355c3a18731073e0d242a1841883df16fc395815f08ea04146a2819106ee02ec6a480830212041c05a802d18ca1c1c2d28d5503de352c10087d50bd217fc6ae8d5708e220520f7c19101fa07ba3eac2010bfa17fc33d869d12711c1e013802101b616fc395815f08ea04146a2819106ee02ec6a48109020e03f401686d50faa355c383820103de352a3eac15f1aaa11d40828d45010602d40c880bb1a9201740838109004e008406d86d50e161d0c1cf86450bd210623c2c5e90e5b10641cf8d548e0f01742f485ff1546352a36ac6d51aba11c46aa46d598ca35542328d590daa11ac6ab46d58c86127c25191970cf613cc2b745bf82be11d40828d45032202ec6a4805d010602d40638de702be04146a28191010602d405d8d4900ba11d40638027004211841c244758042009c06e8e3f01b611ec6ac415f8176352401080271abe057c06e8e3f01b6356423c84771aaa35746ab8ce908e9150e2f482011a9511d68ad870708e9057e6af81051a8a064405d8d4900ba020c05a83531f963f240af84df1aaa16a46bc83ea889b16a46aa415f8176) (ReplayFast.packedGroup 6 0x3f241f1816105da0ddc63f40b5801e065c6a1800319d2330c68887990f363e5c37a807306ee050c05a416d8536158c6fc415f832e066470b412d835a38146a540fb87f207fc6a3810b0dd61e441fc81ff1a8e042c379875f01ba033c064800f02be139406180fb1a8635446a687f504ee353c09683952011057e1fc81ff1a8e042c37a87bb0dd63f6c00b8d5908ca34441f18d570732080c6a380cf019a35340af863f104e36fa0afcd4d1a8e03740678647091e10ac2148e431b7d042e01d80dd00dd03ee14a806509c2357424090168187003c26f84e51a860c240a040bf84ea388400786ef0e7e01cc2a18143228602d6176813880e3350c0ca8c52806b16242d14021807609e4710835100de352437580651fb609e489083511a96344c6a4401780e235340108d5b01f23884326847b002e00d46a586eb1fb602d46a48295017d00d60018cc301f2193423d800f18ca042c039806f0286450c01a803d0076411409d8d531a8e0c0417c84090b4241dc6bb84ac816b003c7d58dff1f26169417690451a860bd46a882970c7e17a473240178006330c07c831d0c9a11ec04682911b66421c00b8d431aaa356c8a184e500e640846888d57104e17fc2d288df0f0500860388d4d1c42193423d8d4f00420fb42078409198635546ad8d5302ae01cc1cd816d0dd63f6c3c88fab01f202fc6a480b51a9602346d9908701f6350c0618d14816b03e423d800f1f2634e41768d430282421c26f80b507c502fe03285b91a2607fc31f8d4b1a8e17a4890402180e20084241913e8043353c6a6864d08f6356c0b6815f01b602346a580bf004235220afcd5b00c2018c6618163228635541fc8832817f353c6ad816d1c42193423d80bf1f561bac001815e82db3884138829705220a546a88d4b1a920bbc1ca8f930e7e3eac3ae86eb054209046a3820f02bf330c0ab807302170fe46aa40fb80c2018c66187611a8501c6326847b01f6042c2d282130b72330c6a48d550ba612a41088d4f1ab60fe40ab815f1aa610ec6ab846b073e0f943cd86f500e2082c410415f807a0e6c0ab881d00e2350c37580630f2202ec05a83e4826312a42a784ac821711ec328410780b23d2412b8d4b1a8e021413e803b1f1500567ed8015020e352a00ac46f002a06f40468293010e003c14d8e21021607fc7a4830918b6350c3ed818f1a8a45541ae91190b6e08f4090c61304dd042e14980650f2231942d285b50b7635541cf83eb07ca137c5b28d43086e357460481ee820f17ac00a9121107503161cf846f0f220f942d48d4900be021c7238d4d189a38846ac87db090644fc3c480650332357423c8d13099e352a05fcdff0b4a190a05dc0fb1c8902d60478d5708d63552010c5b90c85003e6aa81071a8a003c238846b021a3572007c021004e03146ae800f0216357c24080db227e003c0858d5f0bfa03146ae816d050602fc6a48d550176350c02d80b50042009c0018c171812330c6a6870102621e643cd8f970dea150c09080728263355460480c51aba0a0c0838d451a22043629c8d568217003c0628d5d0042041c6a2810b1a9a40b46ac8d55017e35240b680b50006057a085cd55017e35240628d5d001e00840138003217a330c63e8d58801f0a0c05f8d49018a35740838d450176350c05a80fd0a72355c043810b001e357c14b8d51032a404a007c10b020e35140628d5d0a72355c14180bf1a92355405d8d43016a16a4007915f1aa217ac1478d4a8217036414180c51aba02ec6a180fd016638fc7108d591a9a16fc14582850262357c6a587190f4a041c6a28d550a72133c6ab40bf8176350c6aa8d650006330c05f82871a9a388405d8d43052635440ca828d1a96021405a8208817f03146ae81071a8a043408580bb1a8602d407e802d18ca05b414181fb1abe02fc2fe81f905da3f5c0ca8d5102e60e3a0fdc1fb040e330c1d08d548507355405d8d651a8507ee0628d5d0042009c0f7d0bd1ab105b6010802701ba38fc06d84791ab103160b68d490e56041c6a281ef03f60bb4016816d1a920a4c0fc8c65021a042c05f83931a9602146af85a50176350c0cb8d5500b602d4010870b018a1e6c6ac84371a7a355a0fdc16d1a9207bc14980bb1a86065c6aa84e9020e3514086810b016a03f40168c651a1e1c843cd872b1fae0214043800d1a96355c1f5835d0b4a22940fc8601061619ea0f7c16d1a921cac6a881fb1aaa03f405d8d4303de343c390879b0e3605b46a4819709d2041c6a2810b00b602d40168fd71bee00346a583eb051a16942fe81f91abe43d4360891883f705b41ce41ef82da1c1c6a4419b8b4a47120b6c3851a9a355423a8d5f0b52066c05d8d4302da07ec39682ed05ea0e2c6a8419b9aaa02ec6a180fd050a0a246a58d5105ea07bc687416d88ea357c1c28d4d020e35146aa80bb1a8603f41a3816d03360a246a882f505061e04687419b870a353407b8d5508ea357c2d480bb1a86065c27481071a8a02d401081fb1c7e356469e8d57086e068c0a1819a83f7355423a8d5f0b5202ec6a1819709d202d40fd4475870a353405d8d43032e355427481071a8a02d407e828b08ea17f43828fd702860bb417a8d5101ee0e2c0b681a28bfb041c6a2802d010a021c6a585fd1aad0e1670f8e210176350c0cb8d5509d2041c6a280b5005a07ec2d48d5f070a))))) (q (q (q (ReplayFast.packedGroup 6 0x356c1fc810b00de01cc6a3803d00423dcc6e78d5281f709d40018cc3002a11c489f8c0903a2150c003909b0e8903160ae801501ba03240018cc3001e041c09c869f05fe0c1c6a780c50dd6365c6d440c59aaa3534083800f02720c1c0ae869f09be319406285a50b6a043433d84f11ab903163bf800f02720bfc6a783091aa207fc6a38d5b0006330c01d827705da00540ab80fb0372357c05c80c5227d041e6aa8143002a03740018cc3020e1bac7df883a820f1e440ae81350286353426f815f1aba041c13c82731abe279c6a541079a9a3f6c00a80cd020e354408685a503fe3d240fc812d1a8d04362388791002a000c661810d07d1041e2388791002a03740668003198601640cc87db0336041a0afc15d09be00540668c6509e213cc0df913f181207e423285a507d1057600a80dd0192000c661800f028204ec0a18d5502ba352418783071b521bac0c08015019e0e0a0aecd55001e050409d8143002a037406780031986057400b8d5907ee068403986eb0ade06020aec0bf1a9a09d40018cc31aaa003c0a0813b1bca005406e86d9021b0fdc89f40c781ee353205fc0f7002b00546aa40b5807a0ff469840218006330c007814302ae04e417c8d4e802f16a400b40158042356400a8017802e357a00ac0031986058400a8d4904ea3884063402182c200546a482750006330c7108c7d016a0fdc2328d5f0db216940108d4b011a0a4406d80631a8602fc0868087104a355c2f18826821b01643ed8fcb1a761c04375873f000a01cc09281e6817f06540ae8d50804300546a480031986058413a84651c420fdc36c85a518fa357c05a80211aa20a5c086815d1a86421c0478d57073e2b5405f85e90f4e10620aec29718ca063c0cb8d451aba022c83a80db0c963b9c29886b8821b00546a481b3010a11940018cc307ee058413a8e2100b2003c3ed8fcb0e021bac39f84df00e6079c0a181250219008600a8d4903660214232800319860fdc0b082751c42016400780210fb63f2c38086eb0e7e137c03981e702860bd4086c13b1a850086232800319860fdc0b080151a9209d4710800f032a350c01081e70e8a3eac37585af00e6001c0a1813b09be426a010c1951a8600546a482ed05de057200ac1610536000c6618021052a357c00a8d59189a3552062c00319860fdc2348e2103a234ec3798d610ebe215200ac02102c200541f6828d1a9602141498d51052a357c1388e210006330c2048d551aa611cc01e806f1a761bac0cc8191018a35740868d44802b3554010828d1a9602141498d51052a357c13881611c42000c661805908e6057c00a8d5711be0e8c21d85e91a160f3c62b80550e12351c3a6912082bf00841498d51051a352c13881610006330c6a9803d07e638840018cc3040a07fc0378d4f1a8e1bcc1ca82411bb5008603281ef1ab23ee46ab80159aaa07bc6ac8065002a357423c8d131a96005c6af85eb002e357c23c81610006330c1ad8021107500560018cc306b611ac04381ef1ab2058471080031986005c6af8279002a16f469d40158006330c007815f0332065c6a88d43002a04e4375814300e5093611f82a483df35540b0829b03fe351c0018cc300760744379875f189a357c71082a30c8e07ec0f78d4a83f709cc67a41ef80ca058414d800319860a9c689416182c235320e7c5d11895058671a81cf0cae05846aa8003198607ec6ab823d1aa60fcc6aa8161039e195c0fd8d57047a354c1cd801703de357a11ec409041310ec25441fb9aaa073c00b8d5f073e07ac0f7c81f1c6507ae0018b84839f05846aa80031986356471f83f7039e352c046901d1a9207ec0f5415d82ba353a0e7c1ef1aae35546ac8e35039e000c6618dab201507be6ac820903dd07ae0e7800319860a143ca82b700c608441268d431a9e351c17981ea83df0584047901d1a9235540e781ef1abe08f43208d4a847b11940018cc307ee38fc4e4420982c2023c80e8d491ab235540fdc64f1abe07be14081ee82c335540e7816083df000c6618e3f18d1058606c80d701a6000c661820b0406351c6a4803b02c2357c8d587451f561e6c37581d11ab2409c23b8d5d1aae33a48ad41d187ee34c20b0c003198600ec0078017090235646ae8e3f10020fdc0b082ed03d5073e0018cc3001e080c6a482110416353c6a3803b03de35542d485ab0b4e357c00b864f0c7a356411f83f708ca21740e88d311aba1bac37687911f561e2439b8ce5039e354416a81fb08fe355c1cf8d1109ce058440182ed0fde3e4c11e41fb8b52357c14585a518ca18fc2f486131cca1ae41278d4a83df1adc35980031986082c6a3803b0422353c1018d490412036423081fb1ab207bc15b823f04da08646aa85a90b56169c1fb885d1abe34c40e88d5d08fe1bac3768d570f221e2439b839f1a22073c27382d510061fbc11ec9fb083108261018d49041207be32781ee841335541048d590d6e1acc0018cc30416351c01d82031a9216942d483f710ba357c6988d5d0c7a1bac13687910f2a37040318d571a8613a46884209840607ec6a441d1835e00ec69881d10e721bca0fdc01703df11346af41eb83d600ec707416d88ca0fbc82640b59aaa352405a8d4702da357c63e8e1e816b09d402f8e3f08c2003c6438d5f08fe12046ab8d5d010e0e7c60480b50e121f6c7e58f970dd6) (q (ReplayFast.packedGroup 6 0x3d211ec47704790e2e20f88b082df00b40b741858aa20612129c59504a50e1623590c2809b10b4026418780c2061a1c1c4651c7102fe30f80be86ef154c1de435b8a8a17021a9c6171b6d0d4606f8d8a869700dc6d0433582b635f218cc1491a650c562708d22861f0194689430b8a8e436a184c60d1b690c1e0788e028607153426e42ff8d06194a17ec36d179d0bee1668b7c858718345ac416f803605ba126c2c31519078648388f082db3374511410381da431a04ac0ed063101060c78102801b090c04a4007835e00947d586eb0e8a1e6c2d4847302da3bd40208da5001a0fb41f2800703a210346904041835e00947d586eb050201040e88d211b7a084c76b400d835e00943a2879b0b5205b477a873f0eba0a040e481e1001a3c1c22082fb1dae085c0748649049a02aa006c1af004a1d143cd85a9001a1cf402f839f2016348417f91a6801b06bc01287450f3616a40408087001a22f46d28f07103e171c2e683ed05fa3c240b68ef50603014c1d18441079d0bfe0ad8df11c52011407f86da85f716a48d58fab0dd60bfc00381d105f50bfe2d491ab0e8a1e6c3ff82fb84263482104c47704110be614885ff219d0ba6338883c818b031458e83f907ea0fc469740c5818a0ba41ff83fb1a690ba679384011a5903160628f28854f238477e42a38b02141413e42a18c32377a13ec27d1f010a7615f82f6853704ec79e8140851b09f448b428b8c3e4362143c681221d0a0e1e58f3284fb36b43e14277876e12cc08a9192818b031479a426587960f440298f6a84af095c5368aaf064e295212bc257159e0cb45874257863e0c8c5d040eb94b203aa127c08100b2037c8e3424196da04644ec423984de09941b58d9e846f0a443214235810a3f7a0dec1bd16c2358a0e3c233038d07f614981f883f719cc35541f78c2240120f7c2bf1009010e02183b90f1e025a0f6c1cd0fbe1d940f5c5190b3107a603786751ae5079e821906e837f28545d883b3179100f63518b82806b1624037861b006a1afc0db805104aa00f20dec09116c238341238e1c837303340d141b581da02b20cdc05320ed061e0799134816f1e4c37683e3016e01b20c0c37907022d320b5c1010e1d058619e854d09ae19e425e84bf13b5057e2f791670695057634e81f71f2204d47ca415795722b120a7c9bb0a162a720a5c611126d04be018823504760a4414e412d8b2201ba094c6171e9d048631c863682230b0419a82e6821b0b0419a90e882170b0419a8b3e820f0dbc0eb8db881f7023c03282951849032e047847d01b5003e5f8800f0196371c0a98cea819705340a48cd8818f19c433c8314818b2c741fe8d368187186430f84a881831bdc37587590472368424382a4817f152405cc683184102d61b882e880e71c4408e40718c2608b4304406f8846422201ec0a7019a03c425782368043117400bc0f1014d005630f8b3c802719dc3378312801f04440a781570c61002e23381990fb500264b0897306fe0e044b8400381fe0bd437040018002005407b8d4d04ee35441398d4b04f2357c13a8d490182000c6618d5500121bac09780c31ab5002600a913f0006330c07b8d4d1aaa0fdc00082751a92004c6a180dd00e607b40a586f0800300046aa816b0029001616187d28003005c000806f0de61d7c37587911fb6004c6a1818f1a8a002c0028d49017e353400a800f227e0024181830b1aaa00846a3803d1a9606f41ae9155223222942db8120807b005406e912103f617a432386492246357a010c015227e004c6a180cb0192003c63280211aa634746ad4009802a000403786eb1fb6004c6a1818f1a8a002c0028d49017e353406683931a9620ec0d88e048003002c0028d490002005406e80031986016417d40018026350c00a80dd019a000c6618085010602e400080091a963514035835d0dd61c5c8338128800b004c0018cc3228602fc6a6800b0026350c00a80cd0006330c01e8005031e351489f806f0dd63eac6aa8c7d1abe40ac176838f1f2616ca037c015227e03740018cc31c8201ca002c0bf1a9a004c6a1801501ba000c66180590fb63f2c7c589130dd61cfc002807303d20f746aa403d8026350c00a80dd0006330c04280830172352c6a281871f45002e00a80c7002a03740018cc300b2004c6a18d51032a002c7e5873f0fb61bac01e8d4905ea23542a1806f00d207446aa403d8006330c2de80131a8635440ca80031986016400a80dd00161f6c3758f8b0296353c0fe803d1a8d002e6a880131a86005406580031986003c04280870012002c6a58d5700e2351c0db8d691aa602d437587171f5603d46a481fd1a9e052c2b240b5802a000c66180b5227d01c60098d51002a03740018cc3018a01c46a440c59aa2000c66180131a8603140018cc30012004c6a18195002a037436a859e807b00f400a40c5829634fa037d13f002900f60f68d54804306d46e7401786a6004e00a80f71aaa35340628d4904ea057426f80210dd61e447d581eb007a005c0f4801307cd00f60ae84df00421bac3c881eb1a9a03146a482750006330c00a80dd06a2357c7d5800f1ab211941f1801303ce0bb48228d4f05de40ac6a840218006330c00a80dd001e008409c814306b601ca010c003198635340628d4902ba137c00a80dd019603240078c6505da1a7c07d8d5d09e2) (ReplayFast.packedGroup 6 0x143c4cf453186521632198c331064e0ca44c24331959e0cc44b540d181a214c217bc1250cc60bda3e9c5bf0c751f0e536888316ed096e12d91168f3304f425f863a8a47148c5f5851f13351e5615d87448f1f189c619478594162aea3c1c68f14c6296c4fe85c314991a26343868886471e0c191832714d11e0e565832d14a51e065698b7b164e0a744c4477f8cf20b1c54147618d9e20a23acc6cf0e931b0c56946898d121a2c5774745823213523a1c0f105551ce6193832912fd1cde3648bba8e6315141d0472d8142116a395c371151d1ca654a832d16d91c7624f849501b51c26384899917d11c2e36788ac898b3e2426241278562049a2a9c5450d710cbe2a984d70aa616fc1e384dc833711540cd845a82bb0cdc0ae426984d226141978a6c84d30cc413447098a2614144c842cd859a2f9a290caa5065a2e4217dc2fb0a4104460ed81108dd30de439144378dd21aa21bcc6c30d9e2d320c0c37915820de40c08b1486f310dc1bc8ab515b5070e0e1823a8e0f0aec46c45b78b7e135a157c21b12610aa615482af01b5146606781a2816b155405a85b70c7601548c643bf86e60efa031c0630a3116d603185b4898f018c26342cb80c60b2a0e9c06303a51c060318a0083cf018c0f3416180c60582065c0630195048603181208def018c6b440bb80c602ea378c063110d1b8e0318db28dc3018c4e342fd80c60bf236cc06315ad1b560318ba88d7f018c5a446bb80c628ea359c06314951a760318a288ca7018c4d8465180c61e52325c063202d190603191348aeb018c2ba42b380c60aca31fc063200d18f603190d68c63018c85e460f80c63db206dc06301b500ce03180328b7f018c7a645b98d0616fa2c5c20b0cb10a2e14581f704a516263418371220d059e0b38a32886b10d436786cd16850f260298856877f187c052826c806b19fc1df867100690efe03184230b1242241198d7306ba162c1ac83c9077e221a2c5c063084615243068353095e127c2dc81210462181a1aec0631ae605cc87284230c1a0d740f386071eda127c04ec09d06e908b611686bb00e1099613284ae80df01bc1ae8d7280df1844211806f0c0e162c83a44c9a1ca372c33a8630806b018c307863709fe162430084c9006918de1b691b88c631524211806f1b2614fa264c06f079208cc1ab84c88c372ecc5108bc08c2b06b4895460b80c6410a300c549208117de03181d51452163c26445ef8c2e3da22efc617030d02d652780b48b7b147c08a84ac851b0ed42c0828c8b4b19e431d43eb88ca0f8a174c5a51c61035e1b980a50c3e09ba06ac0b300d901962728ea480c701941f5806280cb178403186c900c61b4c49d40638bde230c2ef85d105d217dc44b88bb115617bc46185bd01ae0354032806322ca233c1c88643116618a41ee8d851c350ba62de80d500ca018c18882e919fe18541c745f78bee179446445fd8c3202e22f7c5ef0bef1b0c46745ef8bc223222dec5bd119d177e36588c88b83169471745bd8d8a230c18e85bd0bbe240a2dfc369025116f636188c88b77180c30482911b2916e624a849f133916de2aa84dc89a3045426845b58116036a2d9c5b31b4603a46cc45b381c2038c76a45af95122de42818b6a8b57231c46645a7971e1b4c61d453192b20e3a261c0ff0a610d7e1b5835e873b1a241ce42cb89860b2a2d2c5a509d2138c78d45a59e3a139479143bb899a011c1dd44c98cf6131e26484c7006513de070803f09ed167e36786cb16b5158e3618a6e8a872ddc3648c18892311a432484908a6306544cb44a3894619620a2c145049d148e282899288ff11fc68240f5832a0bd429180f48a330234474450b81063f020c3c68120a1043e058830a81a7013c1e9406182ca034c030851902b6061c068828f052e142c2988675021d14c628c816501a6061c14782971fc618143068c4b0d6a1aac79e8673183d142e2c784270c15043e33b8591021d061e07981a901e601842a2850b030e036c04789750cea19e41c786090d6a449228cc0d31fc1142e212850a81a703cc03081650a9614c40f480d30a86023c80d85630a7a19d428c86048ac70594298806101e6152c0698543011e158c33b86690cde17dc2cf410f821e01d4019459f842a152c03080f301b60a4c2cf857b0d720db414486ab1895168e4c780008b3f0cd418b856594620e322b1c1650a620184079854b01a6150c047901b0c0a184c35a86e303d2234a2a3c5e51895150e2a585410cea182c14b908081a7034c212853f0a823db433a860a8a63152c0798061011a061c212853f0a823db433a814b0c06146635a86130dc6234a285c5450ad214fa27cc1b922a513de080817920e113ce0a48f0889e30dbc0eb82ea89cf02141398fca800f3c4473f8f091dfe001c75244cf8666446a256c3b70e6a333a247c4e109c638b2091c45b0246115223ac46f0b023e6a237c581230d11363aa8fbd1f5d10de55a8b28883300646cd43eb8d921b3c49f4289871e0a2462341358192068a063c1350d3e058c1f584fb018e0a4c17443eb871e081c58b41d980ce058a0e9c1d303b200ca1f4c4b922190f9e7d481a287af0dac1f38373178642b41eb43e797e60dcc1b589f10d3213045e1856709f10f962b38c22877b130488590ad09ed0ee65068ab0874305d42a0439d8d161a1457b40f584fe))) (q (q (ReplayFast.packedGroup 6 0x28640498b5c877b159c1de47838da62e421a0c13518961aac339834086f72b0c57e837b06fe2ada39cc1db05d513c678b84f11d9917f68899145188113c62fe85bf09e21cae1d883b517b916fe1d983b5179504d609a838b8bca0aba0f0c675109216fa09ac72b028e04d209ec6c5159d04d609a82e50ce61aac17282eb03b61aec0ee8783027a0e2c1e5413d85d60b943c181dd0dd20e3409e800f001207844c68f171dde1ce40ff83b50c4e259209ec2c703c204f22f5cf1f1d9a17ac7924783984e16962d282e48e73268c39c89688587183416186028eff109c1d047779a560fcc78d427798362f9461f8c0d04ee27d22f6ca430f5a17b23b6c20f08210b2e42482ca8843108484447638c4a1e3a38fc89d0a790bd67138eed05ea3a8a1fec7630e3e0fcc1fe8f188ec73c5469283f71e251d264a58a2f0a3a253a39ac02f07a11cae42682ea8aaf155c4d045df8bbe0f3a38fcd2707de34a2373cd031d3e0fdc75146898c0a181c047860a8c5f340474883f71d1918b67338d81048a3a52313c6270c5a3424714462d85e60bbc7174627a22a3ab22fecc0507622f822e9c039006e00022cbcf0d1e0a17ac7634585835e1bc470945618d8a2c4a2abc6c5134914ce362896e8a0b1b1458244f19656086c51644ef876a1cd48b744d1876a27dc48b432989321042153c6270c562c1a024c75900921d8a136c08d011209b2024c2a700922fec1f2914c80930a9c5fd8049065206742a28567077a2f0c2b3817309fa41140a34329a29a1b3c26885d90d461b0c075832889a31b3c26844ed8c32023404484ee89a31a8c625804917f613442ec86a309da079462544ed8d46067436584f114da095c5b484ed13aa24143f344f18d461b0c0ce85e306f2236c53880eb172224d428d83b50f2913be4dc826a89db2da45c68ced16b513465fd8d77054f1b3c15344b7867a43da25ac33d09e110e621c851b0a1e2a2a21cca770a0a29d21f0c7010cb10a9e8a685d90e161a8c62586c307c22dec1ce82a687c343f443843df873a2dba1dfc19d17f50e76287853286631a8c5eb43298d861a8c5cd89f90e1501265df80490a4a0bde4028378855f178c62541e58a8a17f2024c6cf0e921d8c3518c4b0bb2453438580490d9e1a2c0f286a910221f7c8b782a78bc60de20f7c6c316bd012643886cf009207961948dae80930124456868b0d5220443ef865d075a0fa45fd41e18ce61dfa024c1e5159a07940f781e10cc61a240f282a70d52203c3e4804919de1b3c3318a8117261c7c1ee85dd168d07be3678b7483c3198c34481e5054e01240f08cef0d9e0a9c35488110f7e2e4c4c18b751716160426884b313a607bc1298b20854f0c9c194898283c307840eb86630d12079402486a90d9e20443448b6717262dd45c58581096607bc0028b2083c307940248acd0d1e078434582bb0d522044367859683cb1b3c0f2420184020d9a0f2c6c316f6079402486a31896236c25985d906f2128438541e58eb21b2c0f285e3066107962e986c316f624a4354880f10221efc36580490d46079446d84b30bc62e544c2858709a207bc59182a7000a1fd40ee8b8c854f0dc41b489c283cb1b2c0f284b3054e178c3e142a793022b744a941e58bc62da20f1c6830e5501263518c0300921d6436186cf06522622024c04902b31a8c034c5d9189501263ac86630d121aa440887df100a0f7c03483790e1619741d686630d121aa440787c90eda205c3f688110fe21f7c36186cb0d9a1b3c41c865d14fe16140248159172a155c4004159a19a160c0f2898516ee23041f083dd0b62078c0ac41e5a19a160c2ab81e514222d441a985b908260abc58c41e587c20f742d885ad00ba078c3118159054e25da0acc12505ee13b427784b703321e1c2b040698d121aa440c86e7101e1f243b688170fda1e7c40887df0d9e0e741d6865d168a25fc5b88b89117222dc53383dd1e8e04942c381e507c22ab417b85b1080a13bc0ac84b7096a078c03481991f490e7634486a907be153440887650d9e10e42c1839d0c5a0efc53489d10ffe26021dfc8170fda200c1df8a5c88732e243178a66873b1a2435483df0a9a20443b286cf0d46160c1ce82530dd210e453489eb142510e640b87ed10221ddc4018783077f0f744e785ac873b1f7c41c81c90b061fc41df839c87bf203c3e488110fbe1b3436786a3086a10e44be8b6f16fe197453f812507ba0eb45a984ed09620f7a402c5e3229918be2c388028c5b25ec53187ff13950f862c3862d07c216b20f2c5870c5e0792401c80f111a2ab2153c5ef093a185c32c91a704220a9a400cb570b720d4c58f8a1c8aaf18641b7828685ff19f417f428b8aae0a2a248c0e90921003606f800c8fff0c8473945ef893a17ba116c36b045912f607c908e82df00bc0b74377897a0dda378c2751b79030607180c080070174001455f8326157a0b5c15302d50d8e1b186f08c3b03b430e432386463502387c1530e1d1b864d98d668be326cc370459796ce35c44c143bf877e17c45634585875e16142cb47fd8b9a312a3fac583096633f450247d59e5e3b7c3248f328cc717348a644bf8cf212fc25e869d05cd16361bc86a30d9e1b0c46d870b0eb226245af851b0d160ca40b3439d8d8616341ce86a306f21b3c3858c0316be26242c18531230d163636183790a4a) (ReplayFast.packedGroup 6 0x1408a829d03b6453430681ff05c21a24302866f05990b86002829d03b604540a38f8f03fe1adc8c481d5011a3e1c15fc3110266059214ec005022a43c214ac0c506f109de24e8bf2843700ac04780c917de048c24d83d0825f182c097803282bf057c46e41e78066109c0f341b59ad63e3a0bfc9890a3e2db20b2c1d5098e1dfc34e415f8cea25d2094c5a502c21ad4046808f136a18ea08ac333000b09dc2ec8115000a02d419f89f30d9e02d40028115067e27cc1dc82770b9a1b0c19e812916be178c37483b30a4904a6002811504ee0a5405a833f13e601242e6833d093a12bc1d685e30a4a1ba208ac29504ee07940b28277052a001405a833d067e0c740af8b3b135e30fc58981150aa216240944115816a0cfc589833d135e001459d831d022a04a655f84db18921de43bd87710fde0a744988c1b0826428208ac0b5067a0cfc4d789f5148e09dc0948be5012605fc08a90fd11b505fe0da80008253183424e854f084604a20afc6c902bd0596367815f852a09dc0f2829504ee057c30681e302c9057e05a833f05c22e3c50c8ad1000a2c9415f8ba504ee2e742c1821b02be18ac2e68b9682cb0b8405a833f13ae00145928ba515a20cf44c38277052a0c742e68b9705ca1de43be87710e660a745bc8d77178643ec5b581650f0e04540bf42e5964a2e945688b8f130e370c1a6821902ca2f0c0f48b7916ba0a743b787df08de178c37442e1852a001413b80b5067a0cfc18e86c317222b4c3458b27131217345cc82e10ef20d340b28bc316f61e04289843685c32b4c345898910261f843b886a911c61e0428f83ad058f0fa446d42c5a34a128a002c0b5041a001214ac0b5067e2fca13bc0b5067e312a130cad913c9073e29189aa837726bc13b8a468253048c0768f6a816b073c2f181cf0bb202d40e781bb0a8e1ad435b837106de098414a873b00ea01e409482ad893a3da45758122825309841e582950426083c0dd80b506de0dc439d81cf0a8e178409486b706d20bac0a1838d05a60b9c163817507c21ba417182ad0d9e16ba156c38d0dfa333214ac1cf0376151c2f08543016a1adc1b4837106de098417586e9071a1ad4172849d058a17ac1568659234a048c49983a30c8a0f4414a81db0f5d0ab605a81cf0a8e1adc1b8836f05ca127435a82ad056a048c065857e858b0dbc1b486b50d060ff416281db05c2075a172c0b506e20da41c686b7039e09842a385e105d60b92094c0b506e20da41c681cf0a8e0f9435b82610bc20bac172820f07961ba41c6812905ce19e4339908309e90f866d38e811db2396c6f9824709ed0ef609083e085cb1ba41e582e485d71ba42e683bd05d50b1634182e70cf219cc33b82c5058e04bc46e85bb0066107403a8701042e3d245e281f884c306ec0e782610bc20f265f987e302c109860e785d9016a1adc26e84190b1906ee0e785e3039e17840dd81cf0bb2170c29880b506de0dc435a8bf3093a098439d804f15d63daa130c1cf0bb2170c5f9849d0fc602d41b78543037614c41b886b5037214641e48f6b07460f4400e81db03f21c0410b41bb839e178429881cf0bb2170c1e383770a8602d435b86b50d062fcc6bb87e3093a1a8425f86bb0cf60b9c0dd85930b1617ec130845a8b87073c2f18531039e02d435b85d908320f2c2c6c4bf09ad14c60e785e3039e17642f085310a86073c05a8369071a0dbc1b886e917e6170c2c6849d0251163637485c30e721cec374838d041e084c2c68f171b4e3a0476c82470e911ce637485c3071a0b922f5c49d07f91636374858d05c5170e1bd83b9076a1492298c0b50d6e1372292c78513e600241dc88e3136e149429887588a8f2ff40e745438b9a073a278c04f00f9073e2a381ce89b70124523804918922cec5d285c31625073e0e7823b946e07ee36286d31699073e0e780b506d20e341b781fb03aa07740ed85430e72088c11d85e722ca0bac26d83d10746244427885ea89b702d41b481cf03f607742a185e722ca0bac1c684da8e73150c05a81fb05c2076c0ee81cf06d20e341b7868303ae312c8b282eb09b7083c172c4db05ca1dda0ebd07703ae0f2a2a1c1fb03ba073c47985e722ee18ea0fdc1fb189513c627886d30d8a1e3a278c5430a06248226dcf131a4a0fe478b41fb83f60b9a175c3b90f0a0dec146815685cb0ffc1f88d26849b2cd410d8a4083af0f44337812e826b078426d4129998a04a478a83f51e2504a61f883fb1e3102d609a824d184e1a0c175812905d6178c61381350aa21a0c17591070f2a07740eb819d05ca2d8c2f0838d009227cc05a84f085cb309c17286790ce61ce2278c3cb0dd22634278479599f204d23c7cb7b17222db41468b9885d7151c17581fb05c90bae0e785e703ba0baa39cc56709e91cde06c83908e571cac5228a9e8843163c097c12f08410e0606680cf0c850b0e2c782c282af29f40ab838115722c62395cc0b123e301a2dfc231084112d63c38db087132e5c3648c4486831b0c1c44135828e04d20e1c737168104d60e184b502690b8e2df872b17ed070e1a085e10bb20d04613868302521ce461385a50682178c37483cb015e0e343cf80490f2a27cc2df8da703862d8c3c741c38b7e1a0c17186790ce6070c3c747ad8e1605f23cfcc2706821a0c2a291068f2b01240be478f9d962afc3c3cccd0d92)) (q (ReplayFast.packedGroup 6 0xa1c0cf8232821b001412686a300e201245fd8345021a18441168caf177908b62ca804917f645342f18421045909365fd819d00e1090602783d0846718440c4916b011e10741de409f8c223dac3019089013e018a116c4230c2209920e8c42314e5073e0e88cb8838f073c17e407180e21b0c0a5c6a3000a03aa038c005229a1a8c5f9814b038e01c402441e1893a30a2038c7e3093a153c308842300e2116c050825d024219620e7c2330be1052e36185cd039d01c630f854908461804334814b0c72048438e872c80df108c038822d0cea01ba0e3c0050d9e0cc4361887300ce0724351875918960aec46c81598b9a2e62093cdd91ad9045616781c680cf056438581e10d8604540938269049a1a943538dc90d46312c2f182410d46312c367814305da0de42e68b7b1732160423783dd0fba1f943ec87a10b6216b47a384050502120c2448067212218ba134c6cf0d86045435186a70ffa0014351825b91b62e642c081470959093636181150d4600145154115800a43f408a42418d460ecc1578378822b1b0c36786a316da312c08a85e30a360de2093cbfb024e45320eec94914c60c9c52641278d4600145eb812703b9078636187b2824f17343618049024e00140e7c6a30d9e1d645cd8b99039e286a0eec6c30f66178c1bc85cd000a2e8c4db81dd0d9e0af45cc846f08ea1f9c258876b1ef618ec12041dd8d46249459341db800a2e8a01ac4ff0069071e2c881c683af163c2df41d58ada1422060c0370181000e022800280df0d7403784c883a30fcc65a41cf839a1c1a0e2c7671d6d06ee1db859c836b022c047853e83031b2c367831b1f022dda0b6c005026905962b484250615051e1208a70826f1b2c13441358d4628f208ac6a31736236c08a8934825f2a24196843882530cdc5e6820717f1045608c865b05b61aa2088c15703020f743c2410b83420482083c1af0de20092077c19702d903464bc86d3039d02d67b9909e815f014412d401380262bd43488b0880271a4c34a8c12800b00142e887fd000b00148c58c4b00260cf405780d1016a004c6258005020e0ccc7c790f10bb2076c5f986b70c2e03ba068c0b50026312c00282c10666041c34190f10bb207540ed85e303ae04bc09481a6816b02d40028333049902d662580130792001414e80d1066607fc00981d5016a0ddc2c982c10d060bec33881b481a3001419990f103aa076c0f040b583ba0f12009c013015f045426780b48027004c08a81468027004c2f282af0027045405a918b022a004c34180b505822e9c2608f8f21e21adc0ea81dd015e13145d683a0815f02d47c786b7206e43c40ed869f05821a0c14a85f703ea04dc1c790f4812711f438040138026045405a810702160ab40dd817f022202bc7c790f10d6e07240ea8c4b02ca2d8c0ff809301a214ec1d082eb01b215bc107813481a3131c0688a7a8127104c04985fd0fba1fa41c481d11805059605a90f11f1e1adc088815f02ca04cc0e2866f17aa2f8c16641c5816a3e3c35b815f21e204440b2813303fe1adc35a80b5057e0c4431c81c50c0906ee16084b682c32fb45ff83dd1765042e1568115016a041c009810b037605fc1e5898d21e223bc25a410b822a058405a409397ba27bc5208c111862042c5e0809307ba3632156c82d022a0ab405a40698bb601a2126c4b90369074652f8abf126105fe171861a82c30774878410b849a30da009c013020e0012009c159002500ee01d81d08043168c6e64013a29a173408a814700260014160811502160584010817f005200ac2c985f882ff0ddc1614021a29a042c30b8dd502c2453408586170026001408a85e3058a05fc01042c58d6e3e3a010c69f05821a0c87882c3058a076c8cd83a700410b1634f82c10d060b0c8cd819a85871a0c87884c50d3905fe00c821a82c345340858005022a05fc88d861700262fec3f18161056a068a156c4bf036905fe8a6810b0c2e004c00282ad02fe0ad426781a282ff2014009817e855b45340858617002600148c4811117f6153c077c5e301de0ab415ac2b5058903be05380ef058905fe35186cd0d9e223c47a8abd07be0de2085d0fd000a133c085410d8d861b3c0bf410b800a0b0c009810b0d46333438586c30d9e236c5cf8b5f0b7a2622085c10d17c6042a161c0130d4620141bc870b0d861b3c46d8c03073a2dea09ac1350ce21cc40998162826b0b0418982cd01a2131c39840138d464534009833d053a076c0ea8005022a0784009829d000a1a8c8a685e30d06076c16081d717e604a624e84ae802704a48a6860d000a0454009911b026a0da414381a6826b0a740ea81db0026001408a914d100a0b0c09a4013822a051c009429583b6075416086830d3e0b2c18b83130b1e04dc068869c80270a741728129000a45340ea85e303b60b9c1078295229a045488d860d09f2181488d83e7002504d67c786b7026904a608a86a305c204a45f942eb82662a6a170c2e1000a0a748a681150d460bac19ec5b917e50bae0ed81d5025f07fc8c4860d1f1e1adc10d812f02660b345ec83110cde27a488c81210c090b86002829d03b6075408a82e103c307840da42c3879e361c36c82c285c30a740ed81d5229a04540a382e105ce178c10782958c9a0a5215fd18903b6057c1c782be85cf40bc1e986f705850b960ff829c85c3) (ReplayFast.packedGroup 6 0x3a7403b8dd7060603440058ea50292385403e801b0276459475284cd11263a7a068c03b081e3a8a03bcdd71d4a052419a8e14807700ec0a1804d8016068a01dcdd70076375c0268e1502923a92026c04d0286469c1f68dd703063944080808302ee3a7c752807709be015e02f800b00ae083c74e8e670736011c26683830f261e347ce86db0776072c08f40779d4a01340a191a70bca062c044813f00ee178c06840dd8312062c35c861d08a6034a066c00b00ad00ee01d8d028193235c74f404d809a3a740a1800b00ae0262060c0e3165a025a04dc3ef1d3d01366c0804d1d49010e21980428077054c752400b85b63a9407c8ea300763a74005804d81363a7a005c03b1d3a002c06480cf019a192c74b80f31a063a9416680f91d460d4459886eb0dea08fc12382430f121eec7338e951f66433c75485e90bfe0134750403b8016032406780cd0c963a5c0798d03059a0304598823f048e090c7338e9500aa0b92005c0c9019e002c066864b1d2e03cc68180371d4a0b3407c8ea3085610bc2198ea11d3a35d42f4803b1d5211a413c864901820d4437587a30c661b1c59740c181e602666818ea502a6375a01dc42b001603e4751842f1d4210cc74e85391ca235d42f480c9019e03343258e9701e6340c04c8e9504e6090c01d82211fb6030201dc34706921dcc74d400b81f23a8c753800b0ae63a92005cea71d3e03b46c080f300160b54750400b81e6340c01b800b01f23a8c23382cd10da03dc74b80f31a06020402f80f91d46119c16680dd019e032464b842b086602648cb8e9d1d2a0e8c13984290bd2098c3a58fd30e9a1bbc381919f06a200ec0c98e150286015472881050529098e121827300be087c89081ad1cce1bdc17182630326065c72881051c290266215843308fe0e8c74e400b9d520b84040805f01f23a8c23382cd01ba325c13c84910f721edc3da86ef0df21f6c005850b01e600ec0cb8e9b1ca2340c16a8e15006e0d4475081050132050c21981391afe3a7418684c11ee61bda173c4e11d490b962d081b68077340c01d8e6685c71bbc1a542e181ee3a5a16dc0ed1b010b56681803701f23a8c233894d059b03e47518ea5080203cc68142cb836e3a5204cc099012e090c0bb91551d290b1638e837483cf374c1c2417382e6079a161c43b21fa0f2a160c50d033a469a15fc0a3100d0af64e0811915d108d611a85c0856b15142bf42ad92b60c7c4c241dd8146077454c8af5063e2de2151ca25012d00860028b9a80030004010429d87ee174c036429582761b5409c42898ca60d9a143c27519a50a06044808f08b509f630b849b0bae06dc1e0805108ae0be42c5427b814624220e8c0a3064506de0db800503bd027e1b68611084607446e5866b0cea15dc04f4265839a0992134c1cd210909960028a5684b3014412c87430bea46e2131c0e109cd096e231842d1015093638b879109d211c44b1821c84732f7c56f837f16a908d624782e884671b2451a422d80361cd20faced71cfe078613a81e083e311ec32141e18de2334a0e9c54b0e3d01de34080770b6e07c426b80c78ce2031a0d9c05d036609ec11a4181971e1b242908c3e8147074c2ec818101461c2a0c0c1810bb2074e18e8e491895060605181810bc205f20c0c0a3063a39242d3415d8d86148209bc71d08bd04a63148c38821b1b6422d40018002168c1238de081f70f0c6dd40c78cea19e417d40a381461a6c48740a38146031c87e8c4b0b9a178c002810d145603ec2be83b517361b2447189870fca147444d410d934e2e5c1958aa881f726545b5832b1525031e79e82af018e04a407d40c7818e3cf415740c781f60c7406340fb81463cf439180a321fa03ec09b8f3d000a0ed41c48b9b025e04342c082d50a06199207dc5cd01f50436097810d09a20d0209bcf3d11b504d62598503094104be6f18b78821b2f1c2688c1a8217160413e401780a2005a07dcf3d1895028e0028135000a1a9c0518bfb1b9206740ae86a318960f9408640a3800a1a9c87e80fb01462fec085837900f6178c19483ad026d042e09786630d9e1b0c1da8181021504be36190fd0e51049e3428ce281f7001409380a30d4e03ec2f1831b0b3e0edc09b40fb824e0de433186cf01f61b0c351812f11b606061518b7a826f23f4507818116663ada093c005100a028c5fd819d00ce15342ca812709b904be361810a8147028c5fd812f02da0ac430c83d70342067409b806704ce07840318c22826f083c5fc412f8b2a1a8c40285e7014600140ae813682172aac1968b988147001435180a3147903ee1da83b3169d028e1df8005026a198c05140d7803200ac1e88bee8147201487e86a30b2a0c742f38619056204bc1168bfb03c2074c0ff81f503e2042c2ca861903c20ac415a823901f6028c1a983d1074a035a0e9c54f093a0ac430c810b056a093433387f705120c4409981d302b6085a0e9c54f0466074a126c24d110a183c611424d893a0ac430c824d0512085c0ad8310849b0b342a7849d0c32074c14490190cda08ce13190c51ed508b60468019005602240478dc507a21172097c005100a43f4097810d8d461b0c367825b16bd035e2a7897506b6036a00ad14d0d4609dc086914d00e2012415880d70e5e184400a85ff0b1504368a6810d093a2fea086d14d17f601243088071021a)))) (q (q (ReplayFast.packedGroup 6 0x39440068d811d4a104c0058c971a0600fc06480e51d463a5c23b843f015e3a7c1fc805902ee062c0c4829f0caa382a02cc4e11bae00ec18380671d3a1334068831480a3375c0068d811d4a00ec028842b087e11047518e9d00b201440068d81012e02942208e9d087e3a8c2158ea51bae3a7c686878b0f2234747b88e14812f00346c0805108823a7421f8ea3088a10ac0058c97012e3f3405340979bae3a9401d804b00b3340c66b86ed0f1a343474f40519bae02447288101001a3604752803b0016025c74e8051015a02ac0bb8d0320b205ac38680b320d901466eb80971d3a011c0488e510202020c0068d81001608fc04d801f009601444ee8d031cce17a402c80cb04e2089c74a81b1043e1d2c36e839b1d3d026e04b8e9d0a6e375c0488e51020200346c08ea50076002c64b80a902ee416438687250316026c0b783ab02d202cc0c781910e1e385474d8d03060a40ea04dc373192e2b8204bc00d1b02002c64b91630a5e35d4863837315c1024604d800d1b02060c048800d1b02104c04b8ea301923a942b985591bae143422084431d3a3674266857f13c1024604b8ea31d4a05dc20980c91bae15cc233803b0122385427180ee8193340c073803e812f00346c084130016325c23b843f0a723a9c04b81770a1a02a441a8d03007e007c07284291d2e184c12e8f5d0351025e29a90fd001600346c0843f08ee3a946eb8097015220d418382ab0036007c74e806702ea10a426689e306d6184c82e4097801a01ce0c18d80801b3a94047803b012e340c74f83f906a201cc0068e5080e7025c20980730135025e7528e9f01923a7416a8ea307ea025a064ce9f1d4a034c0278e1509ca375c01d83f10192033404b8ea7235a3d94239864d1d51013e7528dd70076002c0ad807d0036013c09d8e9d09b2262a069c3ed081e025a066c4cd1c121e5a064c3191ef20c5204bce9f1d4a375c01d8ea3002205dc0bc8e510122385429c8ea70ae6025a04dc5391d4d025e2728465032e093416687cb0d8614b2048c539056a0692039cd0301be00fa035cd0300c3084c74b403f9d4200fc6818ea51d4610046eb803b007201b437587d10ae6119c5978e9f09c21b142ae403f9d4a375c68180390076002c23b803f00d6129c1f6806d0dd61e4420480611d4901ae6eb80390076002c215843f0876360474e83ff212e04aa01fcea51bae340c01c803b00d61bac3c8803f00c33a7418a8e9e807f00fc005823c8087208c036403f9a0600fc733803b0016191c32b849d0c9a3a5c75480e504f2363c379875f1f5e0a946c0823f22c500fe204800b00aa16840218497093a00fc1e584191bb216da021c5a100aa102403083cb0832010a030c00b047a3a842048dd70076325c2158447089611242498d8100c205dc0bc8e511eba3d942da8f9906aa3a9c1388e9b08da0664127406181be375c01c803b2385010e6ec87d2807f111c253854d079500460308e97007e340c021801100aa00ec2d086e707aa08fc12182ca80c3082c008c011007f375c03080ff1c2a033402140118022340c01d843c80230b846818dd700c200440218ea301c600fc048803b001618b4328806b0dd61bb43c886f922763a84104847d1d3e3a9c17383ea80c3010c0398ea31bae00fc048803b00163a9406080611a0604ac1a883d508561bb411f8f9d023a046c26582d3012e0b843168285056d025e2d08d6e80c33a8c0218ea5013603046eb803f00763a7c04b842b0192047438687150e4a1f3c0308ea709c215cc29340618746375c29c89dd1ca21f5c0c880611d35032604b842b0086013c04d83a3099641e204bcea31d3e11940218ea5013603040718dd7007e00ec04b86fb0dfe1c443dd811d091a132c280840d0326070a04dcea51d46038c6eb803f00763a8421780970df61c4408e809b01830fd474f409b9bae00fc7518ea51d4210bc07180970dfe1eec231848d0a020322021cea31d3a026c7518e9d0076375c75285cf0df61c4407184cd20b2004402140739d46038c6eb803f00763a940608e9d07f613342e780430df6004403940c19d4a191c75180e31bae00fc048803b1d3e0fd423280c1085610bc750808f05c60b9429785390a6e394426b80d31a06003414e40d38746013c1e680d285cb3a8c74f84651d4a0fd4323803b1d4e13842b981c3165e103468142e39d46191c7528e9f08ca375c01f803b05c63a9c27e8573165e340c066c15b01990b8e3238ea51d3e11946eb803f07ea03042178ea1074610ac071800b08fa14bc29b89dd019643cc2f4827110c2399c7f88e950ca20b84206819284130fb400586e70cae0822170cd031cce00ec5328e9685b7110400590c71f1a002c16d805308820e8c2ee83d285b711048638f8d2201064e8808d8101c63a7c232800b009e01f40ad84df0076002c70a84fd019609c466485391ca100366eb817902021bac37687250df205a46eb81790016064c0c88ea71d3611f4320857500190b561d1804f0816337a166c0ff09d213ac10e429f9bae040423884e10abd0a5618a89ed20b109ce155806684b7335c7ff825a84c710340e1422187f23a92006ce95001a3a5a0a9cea904f23a5a095c35101be423208fc7910e2e0f8c008812a820b17847b140d1853e14aa03bc3f900ed02661fc84e500ef208c1a8403b813200ec75181431eb6) (q (ReplayFast.packedGroup 6 0x2fca009c013078e0cea009c0490bc2004c1c485e30c2e015c24e87010cb2188c60185870bda1fcc3f587c10b5a0584259812e80af01242f085e30a122af421a888b11ea223c277813511cd0136026841b00ae17842e6804b8836108c30b8fc30095015e0468700809f1a0c8dd404d8a92003430b804d0c6e1ae41ac853f009e420c091404f8c2e01342a486b906b2432425d867106ae127c2f1819a809b023430b8549085619ac29d804d06ea127424a849f0e3a0c3c328806304e2202426f8647009e32146558ca5192a328c0d781e70049013e0278c9b18ce32646418385144a1d52027c04f00ae11346364057835e015c39e875b004a3ebc63940578f4a1be41c2875518dd013e6498c8d191611cc7da404d8cd629cc026849d093e06a2026c66b14e600342a4861701da048a006c6170a920dac02688ed017e13b4158800d04de099c050822500c61c7432c400d801a185c2a4836b0d7223b405f84ed009a27fc027822504aa0b12027c2b10cda0dac276861704d60d7c050860f009709dc32c400d809a0dac30b85490a72106c00686b906d619b415891af06ca1904050849f00950036026841f083614e4047854906d6185c016801b05a20d8c1b2864105660894050826f026e006c2a488ed0bc60032026c549036a01342a4836b0c2e33c429d404d80de02fc058404b86d6185c135826f08be08a437b4047828600fa021c00514a901060788058807f001413d403b855a25aa01cc0a304ad007e018801f03bd00ce3698b1080232c445858625161900362ef817a80173a7c01f800b001a103c027400d9d3e340c1108dd7007200cc0068ea11d3e00ec472400b801600fc74f83ed009e1b9a005cea30016039c074806a801700fc01d8dd7001a3a840198e9f1a221e6c37a8b811a06056c0058177002236040c18e5102023a8c04380571d49002e019803f1d3e00347508dd70076011c751800b034a340c373803901ce010a005c03f001615c47b780471d4600347508e9f08d6340c3738040808f00cc01f8e9f001a3a846eb803b008e15c4752804d02b6340c03b83f91b02344418387971d3a1f348994047806600fc0068ea11d3e0e7c6eb803b0016069468180391d4a01dc1fc8d811a2202dc18387970f1a3a743e68d0d099a10ac139852a806700cc023800b0351011e74f8ea509c23a9c019803f001a3a8423585710af63a8c1fa80411a06056c0264041801a3a846eb803b0072039c12d806d1d3a1bd43dd848d085610bc0818d8080670104681817709be00fc74f8ea509c23a9c019801b0276067403288091b023a8c029804b1d3900ce74f8ea509c23a9c0208d0309be00fc64b80470066067409f80c71c9215b44c640339d3e3a941fc8061007e04246eb803902ee00347508e9f073e017c043803b00ca3604044818310123944751810101ce012c0368e9d0dd60e9436b81ad00650186752817700160754082801100e6074a023c4df007e00340238d89223a152c2a04047807e002c26f80411d3e3a942708ea7008e06ac68183f91bae00e40bb800d1d420e7c02f8087007604cc03080651b0202240c18e5102022024751841101ce0e9403686150065018674f8ea509c23a9c0bb84df00c23604032c8090021018674f8ea509c23a9c006818319e61502023c177007e325c0ce85510af604fc09d80110822031c0178d8109ae18747e6845307a501060bb84df007e3a7c0058c9702b604fc09d80c72236006c017807d066a179431d8ea509c23a9c25e8041002203746c040419d4a00fc09d80fd001a3a8474f839f00be021c6eb803b1d3a011c82c84cd0e261db44ca89570dbe177473381cb0e1100fe74f8e1500ca00fc0068ea11d3e010438c87a5070901462408ad4808300347508e9f1c2a00fc1cf846b00a2375c07f805f010e00ec4a2821d008237f41768ea71ca23a6c1078e67008a018420b87a70dba06c41c98e9480c3002c045860f001a0e4c87f40519c2a3a7c0068ea11bae00ec681803900a202440308d108123340c1108e9e80a338540328e9e80970034750803b19ae1bac3c483a8807f375c70a80ff001a3a8474f846b0076002c64b842b01223a8c0288e9d08623604044804b22f600fc75384790af618c425582590f5d01863cb879b1eee1bd406a8a228097375c07f800d1d4211ac01d804b0a1a02540bb8e511d4a063c1f884e520b2047c38640519c2a0244751842b1d3e002c04b8d810132340c205809b1d4e065c02880e100c1026e2bd8a6a80a302646818ea509ca102c6eb80ff001a3a84235805f010e00ec0058a230e0a1c6c10980511d2e12a43d4847b1d5102660068ea10076026475240979c2a0244751842b001a3a8474f846b1bae00ec64b8307030639440c780971d2e026c681803901ca3a941fc84e500da047c375409b860e06240c5840b058241842524097860e014c1288fcc812310ac0068ea1085e10b46c08e9d00a6040c04a81771ca2063c6eb80ff01221c6439381688123063c6eb8e9f007601945114059889e030c88140518cae19340a9403f843a13a4390879b20f500360068d81007e012c0288ea71d4a375c0058e9f09c20164054842b087e11047518e9d0706381c686405980a23a9c7528e9f09c200fc6eb80911ca204040068d81007605dc14a8e9d05b60b5475180c104c500fe0288ea70122) (ReplayFast.packedGroup 6 0x19f432785e68033006410882130b9a316462a80a3003202f4057867f0cfa1a04341803901160afc1da8c5d045a1b2c2b080a30032012c179814118a100ae10182130056006405e867f0cfa02cc2f38081012500ae05e86670cfa080c2e6809e8033006405e808d011e02f401580ae811f02f405783f707f232f405e8019011b195c05d8402811319f401f8cae805732dc2008cb8803302f433f86810d0600a40468019005602241e880bf03be023c06380c118d5031e05e86810cfe1ab435780d7015e19f40bf86c3121a0ec447b40c19912091464f408f817e1a0405e867f0d5a0234334808f0c1202bc025886f10ea21a409a8864817f1ab4358820b04d9014e3618052817b02e410880868173178c341867d00721b1402b40b78d06010c33e816d08b1012e02585cd125d012e025892e816302c43158625187902d66168763185d02c60948c348097084c33e804b007e024e1088c590cae178c65680af080232ba025c2030416193c33e80930712012c6418c930b52322a025c67d0162024c15882030422178c33f868310f6012c38091310ad614546588caf05de3272059cc5518be16a463140938162193c33486ad0092212430186670cd6024c27a40b1840619b451340358aa200d2057c6e903f6178451b40ad937a046452440ab8a362472054c55112d9029e2a780d709320a02039c6cd00e502961b681c68143334449040618d861b3c3668b8701460284367812700c21aa2050c6cf0d8602946bb80a116d902968a680a30d861b3c354868702b1028628d82f6813f19a433f895480ff01fc831400380fe000a04ec07f0db5026e03f86dc810f021c65740998d6a180a043c15518e902162b181468107022c1da82be810300142e685e103a101fe03f86cf00fe1b0c468407f80fe026c2f0808280ff020403f86d310ee178404d40818136026404386d3013a027c040808510d640fc4ef409d813a178444f409d8bc23cf4420408781320014043809b0102021402181130da6092c04f4099800a027404d40878132021c0028846810f0264425808700fe0264422809b010202142ec85c910a222f443581cd0b021d42043c6d310a5020e43c88c480ff021c050808700fe22540f28879127901fe04380a10106021c454836b05a6026c03f87688107021c04c885921fa021c04180811216029c3be873321aa0292053c08711d602960028894810f30ac0438613013619f404c808301021b2442588b50a8a436405c88a1110223ac3be873321aa43f44574087810e1b2445f4087814a21e404380a7015630ac05440ab81060214453834f118902a6041808501520d3c45a81e5110102a643f81e511f1029e04380a511d61b24450408790f2021c042877b0fde43342f988bd0136171c2e4892a814b1b241b5809b10f223144a185450149026604c809b91961b244a040998132026a052cc2b1169026e615809a814330ac493409b916a1b24493409981320dcc002809a8133001404c8881013b1b4c2f088908133026c0ce836d01320db487e809c813f17842ed892a8133026444086c91129026604f8043022e026445086c91151027e0408085106220ac41788eb0ef61d4c4358249107e1764420409d81060214457883710c6228c19581c1039a176c47f409b80fe2b8a04cd0eb11d5025e3628b94808f1a8c00286cd009d010e02385e1012e010c19083251229025e0a1831d00860c84023891b22ca0c9405185e10bca176c11d809714ce298c28883dd024a02641468a6081331e6471d409780860c8402385d1064a29a204ac5051601010e0238043012a0cac0518ad2812b178419580a30279024630b8fec8087028c0a1803f149217843698042811705740c040778c26377a039c2d9123501be07282751efa0a1a000c001175605240de406d838a27aa013c0271b0d01ae17882f31e3607f475a406594a204644df4063982a1b245b940618ec2143c17b405990721a3a013c02d004e0cbc1164057814603aa029c0a3029501460518516809f028c0a7404d822e12b2025c0511411007e00f818c806b0db482e401f911217844ae4017857a295a009c5790569003600686170026005c2a48c2702e20db404f8056802f004c2a48617009e0034025842300b200d40db827d003e197c00b404b8a92185c0068013009e17642f0804b059e2fcc05e8d6d0bdd012e2a48617001a004c02785d9003e0134029853900ae1ac410585e10b9a14dc20d80b50096018202bc6b90cda3dfa029c00d0bb2015c00985490c2e013c00f85cd0bc6082c0ff8017030e12ec32f90c9036e0d54029864d05321c7200bc617002e05ec22a404d802600342a48617009e176400f80b1021e005c2e68052802f185c24d817b002e1172009c5d9009a016400940578c2e152402b40598c2e1524211815f03d204b430381730c72048438e809c80af0064416821a80a7185c22d89510245004e2e68013001a185c2a4805708b6115402989510246468c3358a7280a309945814013809a152430b804f011e106c20f80b10a720184009801d059e07cc14480510e020162030c0b1011e185c33983670e02173402880598cb2015e2f082768027152430b804d009e02c429c80570b9a004a02bc6b10cda0d92009cbad0a92185c02780b10a6e107c20d808f082618dc33d82b90592194c2f080130ace))) (q (q (ReplayFast.packedGroup 6 0x240200cca8500322a9a027c6ab0019012e00b810a809305c46834047808e012469380bf1e35012605880c71a55011e78b8d2501823c4a01fcd171dde03047754035801a00d402984a4807b17440064021801a15344f840158bc200365f9800d097618ea009cd211dea031c77f400d9896003404680051736236c36480470bb2015c3e387ad0ed600844928013002a01cc01f80a680432fcc0108071236e331c47d804a801b023400280a1009221f401e8059004201c4259868d0bb21eb402387bd0eea1b942c08583001a300c31a83090b962ee403b821920d6108c35e8282808f2fcc0108071008e3e040288ccc807b0284009803d012612cc027800510fa02342ec87ad002a07340428ce700f2134a046c8db0bb21eb42f1801680a3141c02840478232011a009c013189500f662580218042023a00acbf30aa20db403d803d002a1544059836d02e2023431080df0cf214f42a08a3913b9037e0b8855106da2edc1b08365051e18f435980dd8ad215fa01ec0b30c2200f2046c36d011902ce0598bf2808f12cc269403f808e046401f40d79b463b541238e7c81ab1b2404940d3814e1d9c13440a5804602941148620815f101c05740d187b202ba066c3db015d032e1f780ae81930fd405740c787e602ba062c3f7015d03061fc80ae817f0ffc05740bd875e02ba05dc51d015d02d624580ae81630fc405740a9880202ba048c3dd015d01fe14983908077028c01d405b80b601fa01dc0430075023e2ec87ac810f3c9478b8e871d5a2cdc78d4067815e055c088837b19aa0ee2010cc4b011e2fcc1f28bf32142104c2b38545010e008460191450fca1ec43fc8066811f2fcc15790fb00ce4284209860d011e159c2128bc30a8a02bc496857f09fa06142da8483215a216c1188bb90019021e5f982af015e0eb41da82c680f3166c3e3866105b900866258bf3004201cc30c83d7011d01460ce804a80430734010401397e618641b5807900a2004a006c00d071101de0068b4a80e700344914071801a04ba033c00d19950186006852880b30034592404f801a2862024c00d1749011e0068ab2807f00344fa403d801a094c228817c801b45342ec800c807302c405a4015810e312a006c70b007e00540518047001a012200ac04f097600f4038803f002a01640338373009e165401c804917f603ec30986bf045605941548266807b013c00a805900ce155401f837300c220443ef80910542013c53c803d10ce1972038c03f002a016403386a3138a16aa02cc1c900b200fc02780770392013c038806110221f7c2ce83ad221a01c403088110fbe16643308765000a01ca02cc0050092018440887df0eca0162027c03f009e01245fd800d801a01c2027d14d0d46236c03088110fbe013c0e481bb0d9e00540f7404f807e00540338373015100562a4803f0c3e013c3b0801500c2204440280af0f7e245c05cd0fd014100fe8a680b919ee001405d803f014607b45d1403f81761a8c0248bfb033a183401f81e3174607b467b40bb8b2a204403085e3007102e605c81db039a33da05cc00500e2018440887650fbe028c35185990cc20b645cd405983d6016205bc3b1015d02ce2a88079189502ae28180ae81531864046404f87ae013a053c1cd05bd027e0628411015d01561e58055045a153c30f810c8127027c04985e116ed027e4148b7881271b145bd400d801a2a42048c00d15c1023e0068552811b00348dc4089801a07da043c00d220d020e006895e80f700345de4079801a1fda029c00d200901460068f5c809f003435c40398d9e43f402980af0e16028428d8039002a059c0f740398d0a1a2c569402b801a0a2a00cc487015d005e1da80ae801b003400b807b016e085404340178072005c00c86ad0056196403c402b810e02bc028800d041e013c33f86810796020c00b80190d621ab413780890056024403c4089815e020c00b800d003219f43408c93191601e410385cd0122320c05580ba810700340418215195e056c05b40838106022403c4083811202bc00b8cc1003232a413c8c81001a1ab43238659041e324410a8207195e3274421873f0eba3ebc638804f01050226006821500f6022203cc017001a199c33e80788107020c65a4079840e027a00bc017007308540064017810e014c04380b70072067400b404f8cfe1a047084017811a00e433e8683010e1a0405b82bf009e003403c80af0146199c335815b09f607742818c7b1972320400b84e905e232fc3078cb080a3020c049404f8cfe1ac434086ad014e02a420c82fe80730234043867d0d021a0c0288bfb010e023404780af0cfe19f434086830106013c65a86d1079600e42258cb918f617340a883dd0711023e00c800d0d621ab4638808f041e09ba047c0191952021c33e8683011e32441238a0305ae31ea047c20f0019023605c8086806f0fec057400d811e0034057803707f2055463c4037811a003663080af0cfe1a0400683cb0165003605780b3197219fc340822d015e0fdc215892f00321abc3358cbd195210ec22580e5197631c401b800d07420e140bb82a2817716a41c440b3839e0ffc1fc8cb2812732d40aa8c76810719fc33e86810d06020a047c5e3125d02360aa8c4e811701945724081935a045c605404b977e1162015c0af0d0202ac28a40198406006401580bd0cfe) (ReplayFast.packedGroup 6 0x240478007006200fc00e80411c7601ac002801500d20e2c0478007002200840208009006200fc00c819d02c6028410980388083024400740399c023b8c1cb80ac803315bc00c8af316222bec048855b1e71006605a891d15da012c57c4011802a23cc01e8063000a0054034838b011e001c05084b30072005c0048031007e067402781a10ce20104010801d02c6083c00c854f0e9e004406d4019879600646fd82d71d1100461c58075041e01142578010808b005c01382410db215040ba81d7090a2442020c009000a00f4034838b000e02842598039002e00c424183870f3a0764057403f82b6362488e8141004e027c07c8f65026214f201cc071171100c6003808f00120e2c00a8005006202ac05088f3006b013c338863a8063015c007402981560282007c0930da6024c03b8af2800f00241c58069002a001c07c8b1b0262003c00f8163004601a41c5800f003e013c3388059002a3d940a1803d041e081c005802900570b0c29d4029816237ac73c8e231dee03fc0d7804509c6065c02d80d100c5008e034838b001e007c02786710ae200547b281431c4a3c04271819702c6083c03a82071cf618ec6f6800b035e011407f831900b61c841cc87cf07a201842668ef0803f067402c8f710146009c00f8d1b017e3bc200fc0b101823462007c19d00b20e2c00a8f6500d23c3c77f800f1ee2028c0138012801f017c1c5803d1c52065c274806301a238a40a181631be2083c10380ff144639fc0058719035e011404e40078012050c1c58021001e056c109820f040e007c76b8df101d238a4010803d002a001c77f9057046e1194777862709863b2200fc03d07160084007820700160174107800902b601d40478069006e0324613804f0ce23bc47128ded1cf618ec01380ff008a06bc00e824107961b641cc842b1df6026c23187a70829002602c8008801f003c69080c51dfd003e05480c91a35002601490fd001215bc5e881a7071601a401e81ab0eae35f4011809f011e07e4116813f042e007c37b825e801343f4014803d071601a4053804f027e19cc015819f0aca012402084f10062003c004402b807a0e2c87e8029014e00740dc81f900d200140d1863f01ee03cc10b809f00aa3642014c38b002a03e4098804f0ce2135c1c58015206a03e401e8029007e068c1c58069007a005400280350056022422480390aae010c77c8f0301623c4201fc22303e202240dc4029805200541c580f9014e04fc7b2803d00d20e3400f820f012e13c41098207007e019c3718235109e08cc049401f871a007a01fc0a7071a0e2c034803d041e13c40338235010e035454340298716005407c90350106068a00fc005001e007c0048235007e024c18f8966803b00a400e403180a600c405480c91a4d014e6948f1901823c82018cd2b018a3c6a00ec023003a027c03e820f00d208541038011022a0e34018805900cd004604f82150042081c00a8213000a088c0298011000e1f547998f291d6216a45838b95063e2a9a008c22301923bc476e8f2d0c921cac05580570022024c03bc31f152d014e11180cb006e014c79d40738a8a0372020c067006300c478d8f2101963c5a018c0311e3202c478a4031806e0324789402980d22732011d0fd01f203cc03489cd013d000603489cd003a0004039807700f2008c1c68067008e06740cf807c804701a44e6802d00520074011819f0c7a067403e809f002a0292011c00100f219cc11785650045000603489cd006200b4014801d009e00541068085011a0854108809f014a031c03d836d0ca60104130819f0c7a40d4061822f0056155c0008a3e818f00f40278215011a021403489cd005a0e34023806709822a0a052c03d08f2033c06c8031005200744e680c7094a0674047813900fa0e4427e804700ce029403d40c7892623ca059c37b002e0ee2006c5d50019029e724800c81470a6c00640979b060032047d18b0019023619c800c810b0d0c00640798d36003203bc699001901ce34b800c8067171400640258d92310a010c00d004200cc0028025063e17844804033801a008401280a300e6178401940738d920082038c0a315fe0c7c5504021801a1744006916500e20e2c010801501263cd4048809680e30e2c0108b9900b2024c0488f3480b345940064021871600348b2800d012602ac05080210d5619c426b401180220a9c5784025801a179400685d10049015e8b4800c80a700e400b872a804b003478480571dfa03040588d1f1de6084c76a80250bb6081c1078301001639f4782805300b23bb414b828f1e1a3b1c2cb85a90ff5014e78480c11a3e015c02982ed02b60e4417a40539e12030468f82131daa002c02b82870e823ddc029815b1c4e37bc272894480b30e7c0ad8e27000637ba012c00d1e12030468f85e1042616cc6d18ed500ae083c73e80d7040e002c13a81af0b0a1bc46698025019a3c3411185e900b20a4414b8ec71dda06cc1be874680b30bb4321873702b60bd202bc00d1e1200f477e80c10162347c77991a709e2084c6d185e1040e083c1c08ed5001639f40838f0c80a70034002804300a6347c0a1916500ae389c0a68f0880af00348c5813e80a7003402982ed000a010c0a185e5109a469c10382131cfa368c00581e11da9014e00680050086050c8b2813f1c4e13cc6f74051802a)) (q (ReplayFast.packedGroup 5 0x1e047800b0d920024028800118662c2c00389a8801f43f4600400b807a002c00080028017000400a803d1729001e08b80bb05760062000d0fd00d2023c028838b002a0004007800b0022007c010801d00262c045738117002e001c6f48dd119c201bc6ee4013a1fa0074010801f002a0e2c03480510576008c01380a1171a005c00d8013142e020c4ea402785761b2461e80b9022e006600b8018804743f402882bb003a008400f8015071601a40118bf517b6045c05b8018804743f400e8021003e00540288581004602840268b5a804743f40288015071600840df82bb003e00243648c0b0102006200ec01500390086362801f002a0e2c028802100d21e0a010d0fd0142005c47187e50f8a226400e401f802a0e2c05c80bb003b002450f4007800e034a00dc00700d9006600384d48027001c3a24001842a0002008c20d0001003e1088000801708140004009810a0002003c31d0001000e3628b988003023c61380070e6e002406780d9071601a401e801500b2003c0018519027e00040fc800b00223bd41e584f101063d843d54011800e016400480cf071601a400a8a870022008406480a91de213c468d40119eca11ec24983cb175d002e001800f00b2001c39b80090716005400580b1006e2a1c0108f6508f63c0478186c11dd5002e007800701b200f41c580090006146400081f90016016409f804f0ce61cdc03484611dde38a431380b304fe065468381831be236940a28d210426083c0fa4003801e001c39b8009071601a4002819d0026058c008820f040e002c00c8eef1be238a473f86270006028405e806480330e2c058803700460082009c00f00b20e2c034815b0282009c00f80128023050c00780070e6e00241c58163041e081c00580111dea388c73c8ee9035e00a407a4011800e00241c580690021003e0038009071601a400780118796124c039400f80220674002801500d20e2c0048059001e00a405080070e6e006400b80b70036084c103815b0c4e022c5648de9072a37d200dc0070e6e0e2c034809f008e124c11c4019802206740028015007a01a41c5800900b2003c01480a1009e19bc33980070e6e036478b801902b644740a0802d003600bc04f80670dc211ec23b8099040100666fd800502c638dc10982f11dbe0e540564011800a005401e838b0012016400780290086001c39b80d90a3204fc01d800103f2189c2994007800e002601a8c26800f002402b8031000e023c004838b00d20054002803f0022006407c8f650262013c338800f0142024400e8095002e00ac794401d9c760bc41798f1b00fe3ad200cc011000a005401e80690716) (ReplayFast.packedGroup 1 0x38b000a0004003800d0066000c0128b948007001c01980010da6000a003c03d0016000400386c9001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26251 : (runProg 6 (evenMask 217) (s26251,get4 s26251 0) p26251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h64 h74 h79 h80 h84 h96 h99 h108 h109 h116 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s26251 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1002 84),Z5203,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1836,(R Z5782 u127 127),Z1836,Z1836⟩,⟨Z2764,(R (R (R Z7154 u74 74) u99 99) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4263 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z5366,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z6218 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7531,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4570,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1377,Z5496,Z1377,Z1377⟩,⟨Z2243,(R Z6802 u108 108),Z2243,Z2243⟩,⟨Z3382,(R Z7751 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4833 u96 96),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1566,(R Z5634 u96 96),Z1566,Z1566⟩,⟨(R u57 Z2509 57),Z6961,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1047,Z5252,Z1047,Z1047⟩,⟨Z1903,(R Z5842 u127 127),Z1903,Z1903⟩,⟨Z2821,(R Z7244 u108 108),Z2821,Z2821⟩⟩,⟨⟨Z289,(R Z4371 u96 96),Z289,Z289⟩,⟨(R Z1203 u20 20),Z5403,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2073,Z6494,Z2073,Z2073⟩,⟨(R Z3069 u127 127),Z7591,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z499,Z4659,Z499,Z499⟩,⟨Z1397,(R Z5517 u96 96),Z1397,Z1397⟩,⟨Z2259,(R Z6844 u108 108),Z2259,Z2259⟩,⟨Z3430,(R Z7787 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u80 Z802 80),Z4891,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u1 Z1674 1),(R Z5650 u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2602 116),(R Z6988 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4039,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,Z5301,Z1077,Z1077⟩,⟨Z1957,Z5864,Z1957,Z1957⟩,⟨(R Z2875 u127 127),(R Z7283 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4457 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1265 121),(R Z5431 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6698 u108 108),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3231,(R Z7636 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R Z545 u79 79),(R Z4731 u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1436,(R Z5589 u96 96),Z1436,Z1436⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6878 u108 108),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3503,(R Z7845 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z853 65),Z4964,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1751,Z5696,Z1751,Z1751⟩,⟨(R Z2665 u99 99),Z7024,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4214,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1119,(R Z5342 u96 96),Z1119,Z1119⟩,⟨Z1977,(R Z6014 u108 108),Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z7377 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4502,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1319,(R Z5463 u127 127),Z1319,Z1319⟩,⟨Z2194,(R (R Z6744 u74 74) u108 108),Z2194,Z2194⟩,⟨Z3325,(R Z7713 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z589 80),Z4799,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R Z1496 u125 125),(R Z5608 u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2425 u45 45),Z6903,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3551⟩,⟨⟨Z917,Z5014,Z917,Z917⟩,⟨Z1782,Z5748,Z1782,Z1782⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7107 u74 74),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3839,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1007 84),Z5220,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u116 Z1856 116),Z5786,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2770 u125 125),(R (R Z7167 u74 74) u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4278,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5372 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2043,Z6370,Z2043,Z2043⟩,⟨(R u57 Z3021 57),(R Z7542 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4582,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,Z5501,Z1384,Z1384⟩,⟨Z2247,Z6818,Z2247,Z2247⟩,⟨Z3388,(R Z7759 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4837 u96 96) u127 127),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1590,(R Z5638 u96 96),Z1590,Z1590⟩,⟨(R u121 Z2538 121),Z6973,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3976,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1054,Z5263,Z1054,Z1054⟩,⟨Z1920,(R Z5851 u127 127),Z1920,Z1920⟩,⟨Z2830,(R Z7253 u108 108),Z2830,Z2830⟩⟩,⟨⟨Z295,(R Z4419 u127 127),Z295,Z295⟩,⟨(R u84 Z1209 84),Z5410,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2079,(R Z6518 u108 108),Z2079,Z2079⟩,⟨(R (R Z3095 u52 52) u58 58),Z7596,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z514,Z4679,Z514,Z514⟩,⟨Z1404,(R Z5531 u127 127),Z1404,Z1404⟩,⟨Z2265,Z6851,Z2265,Z2265⟩,⟨Z3445,(R (R Z7799 u99 99) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R (R u80 (R Z808 u79 79) 80) u96 96),(R Z4897 u127 127),(R (R u80 (R Z808 u79 79) 80) u96 96),(R (R u80 (R Z808 u79 79) 80) u96 96)⟩,⟨(R u65 Z1703 65),Z5661,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z7002 u99 99),Z2632,Z2632⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4060,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5314 u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1962,(R Z5871 u127 127),Z1962,Z1962⟩,⟨Z2888,Z7291,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z318 71),(R Z4462 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),(R Z5437 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6721,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7648 u108 108),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z550,(R Z4750 u127 127),Z550,Z550⟩,⟨Z1461,(R Z5595 u96 96),Z1461,Z1461⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z6888 u74 74),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3519⟩,⟨⟨Z864,(R Z4981 u96 96),Z864,Z864⟩,⟨Z1757,Z5714,Z1757,Z1757⟩,⟨(R u116 Z2697 116),(R (R Z7046 u74 74) u99 99),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3716⟩⟩,⟨⟨⟨Z156,Z4220,Z156,Z156⟩,⟨Z1125,(R Z5347 u96 96),Z1125,Z1125⟩,⟨(R u7 Z1987 7),Z6062,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),(R Z7494 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4531,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1339 u74 74),Z5471,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2207,Z6753,Z2207,Z2207⟩,⟨Z3339,Z7733,Z3339,Z3339⟩⟩,⟨⟨(R Z621 u45 45),Z4807,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u126 Z1533 126),(R Z5614 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u109 Z2429 109),(R Z6913 u108 108),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3569⟩,⟨⟨(R Z940 u20 20),Z5027,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1790,Z5755,Z1790,Z1790⟩,⟨Z2719,(R (R Z7124 u74 74) u108 108),Z2719,Z2719⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5238 u96 96),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5805,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u126 Z2806 126),(R Z7208 u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z247,Z4303,Z247,Z247⟩,⟨(R u71 Z1171 71),Z5378,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2055,(R Z6386 u108 108),Z2055,Z2055⟩,⟨(R u57 Z3032 57),(R Z7557 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z450,Z4598,Z450,Z450⟩,⟨Z1388,(R Z5507 u127 127),Z1388,Z1388⟩,⟨Z2251,Z6829,Z2251,Z2251⟩,⟨Z3415,(R Z7765 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z719 7),Z4862,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z5642 u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2551 121),Z6977,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3999 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1064,(R Z5276 u127 127),Z1064,Z1064⟩,⟨Z1931,Z5855,Z1931,Z1931⟩,⟨Z2848,Z7262,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z302 7),(R Z4432 u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1221 84),(R Z5416 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2083,(R Z6586 u108 108),Z2083,Z2083⟩,⟨(R u126 Z3206 126),(R Z7608 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z519,(R Z4707 u127 127),Z519,Z519⟩,⟨Z1413,(R Z5558 u127 127),Z1413,Z1413⟩,⟨(R u109 Z2325 109),(R Z6859 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3455,(R Z7812 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z817 1),Z4931,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1723,Z5669,Z1723,Z1723⟩,⟨(R Z2637 u52 52),(R Z7012 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4099,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1106,Z5321,Z1106,Z1106⟩,⟨Z1968,Z5962,Z1968,Z1968⟩,⟨Z2914,Z7322,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4467 u96 96) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),(R Z5441 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6731 u74 74),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7674 u108 108),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z560,Z4784,Z560,Z560⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5599 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),(R Z6892 u74 74),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3530⟩,⟨⟨(R Z887 u20 20),(R Z4986 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1762,(R Z5724 u127 127),Z1762,Z1762⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z7091 u74 74) u108 108),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3750⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4238,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1129,(R (R Z5351 u96 96) u127 127),Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R Z6086 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z7508 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4547,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1347,Z5477,Z1347,Z1347⟩,⟨Z2228,Z6759,Z2228,Z2228⟩,⟨Z3355,(R Z7741 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u109 Z635 109),(R Z4813 u96 96),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u126 Z1545 126),(R Z5619 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2454,Z6926,Z2454,Z2454⟩,Z3575⟩,⟨⟨(R u84 Z945 84),(R Z5046 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1820,Z5772,Z1820,Z1820⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7133 u74 74) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5245 u96 96),Z1023,Z1023⟩,⟨(R Z1897 u45 45),(R Z5815 u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 Z2813 126),(R Z7223 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z270,Z4322,Z270,Z270⟩,⟨Z1177,Z5388,Z1177,Z1177⟩,⟨Z2067,(R Z6422 u99 99),Z2067,Z2067⟩,⟨(R u121 Z3047 121),(R Z7581 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z459,(R Z4619 u127 127),Z459,Z459⟩,⟨Z1392,(R Z5512 u96 96),Z1392,Z1392⟩,⟨Z2255,Z6840,Z2255,Z2255⟩,⟨Z3424,(R Z7777 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z725 7),Z4870,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,(R (R Z5646 u96 96) u127 127),Z1659,Z1659⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6982,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4012,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1073,Z5293,Z1073,Z1073⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5859 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2855,(R Z7273 u99 99),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z308 7),(R Z4447 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1235,Z5422,Z1235,Z1235⟩,⟨(R u121 Z2112 121),(R (R Z6638 u99 99) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7623 u108 108),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z540 u79 79),Z4724,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u84 Z1429 84),(R Z5580 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u109 Z2336 109),(R Z6866 u99 99),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3495,(R (R Z7827 u99 99) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z845 65),Z4950,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,Z5678,Z1734,Z1734⟩,⟨(R u116 Z2646 116),(R (R Z7018 u99 99) u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4119 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R Z5326 u127 127),Z1112,Z1112⟩,⟨Z1973,Z5990,Z1973,Z1973⟩,⟨(R Z2928 u128 128),(R Z7346 u99 99),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4486,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5452,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6738 u74 74),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3318,Z7697,Z3318,Z3318⟩⟩,⟨⟨(R Z571 u16 16),Z4790,(R Z571 u16 16),(R Z571 u16 16)⟩,⟨Z1481,(R Z5604 u96 96),Z1481,Z1481⟩,⟨Z2401,(R Z6896 u74 74),Z2401,Z2401⟩,Z3545⟩,⟨⟨(R u84 Z902 84),(R (R Z4990 u96 96) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1768,Z5739,Z1768,Z1768⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7099 u74 74),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3757⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4247,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1139 7),Z5356,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),(R (R Z6142 u74 74) u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),Z7523,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4554,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1370,Z5488,Z1370,Z1370⟩,⟨(R Z2238 u108 108),(R Z6772 u99 99),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3373,Z7747,Z3373,Z3373⟩⟩,⟨⟨Z657,(R Z4828 u96 96),Z657,Z657⟩,⟨Z1554,(R Z5623 u96 96),Z1554,Z1554⟩,⟨(R u80 Z2484 80),(R Z6952 u99 99),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3593⟩,⟨⟨Z969,Z5197,Z969,Z969⟩,⟨Z1827,(R Z5778 u127 127),Z1827,Z1827⟩,⟨Z2755,(R Z7146 u74 74),Z2755,Z2755⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5206,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1839 u52 52),Z5783,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2766 u125 125),(R (R Z7155 u74 74) u99 99),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4271,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z5367,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z6350,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7532 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4575,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,Z5497,Z1378,Z1378⟩,⟨Z2244,Z6808,Z2244,Z2244⟩,⟨Z3384,(R Z7753 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z680 80),(R Z4834 u96 96),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1574,(R Z5635 u96 96),Z1574,Z1574⟩,⟨(R u57 Z2512 57),(R Z6964 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1049,Z5256,Z1049,Z1049⟩,⟨(R u109 Z1905 109),Z5848,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2825,Z7249,Z2825,Z2825⟩⟩,⟨⟨Z292,Z4383,Z292,Z292⟩,⟨(R Z1204 u20 20),Z5406,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2076,(R Z6506 u99 99),Z2076,Z2076⟩,⟨Z3071,Z7592,Z3071,Z3071⟩⟩,⟨⟨Z500,Z4666,Z500,Z500⟩,⟨Z1398,(R Z5518 u96 96),Z1398,Z1398⟩,⟨Z2260,Z6845,Z2260,Z2260⟩,⟨Z3437,(R Z7791 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R (R u80 (R Z805 u79 79) 80) u96 96),Z4892,(R (R u80 (R Z805 u79 79) 80) u96 96),(R (R u80 (R Z805 u79 79) 80) u96 96)⟩,⟨(R u65 Z1692 65),(R (R Z5651 u96 96) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,Z6996,Z2611,Z2611⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4042,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,(R Z5302 u127 127),Z1079,Z1079⟩,⟨Z1959,(R Z5867 u127 127),Z1959,Z1959⟩,⟨(R Z2876 u127 127),Z7284,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4458 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1268 121),(R Z5433 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),(R Z6713 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7637,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z546,Z4735,Z546,Z546⟩,⟨(R u84 Z1440 84),(R Z5591 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6884 u74 74),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3505,Z7847,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z854 65),(R Z4966 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1753,(R Z5697 u127 127),Z1753,Z1753⟩,⟨(R u116 Z2693 116),Z7026,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4215,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1121,(R Z5343 u96 96),Z1121,Z1121⟩,⟨(R u7 Z1981 7),Z6026,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R (R Z7379 u99 99) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4510 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1336,Z5466,Z1336,Z1336⟩,⟨Z2196,(R Z6745 u74 74),Z2196,Z2196⟩,⟨Z3326,(R (R Z7714 u99 99) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R Z4800 u96 96),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨(R Z1497 u125 125),(R Z5610 u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2426,Z6905,Z2426,Z2426⟩,Z3563⟩,⟨⟨Z932,Z5019,Z932,Z932⟩,⟨Z1787,(R Z5749 u127 127),Z1787,Z1787⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7110 u74 74),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5221 u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1857,(R Z5787 u127 127),Z1857,Z1857⟩,⟨(R Z2771 u125 125),(R (R Z7169 u74 74) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4291,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),Z5373,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2047,(R Z6374 u99 99),Z2047,Z2047⟩,⟨(R u57 Z3022 57),(R Z7547 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4587 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,(R Z5502 u127 127),Z1385,Z1385⟩,⟨Z2248,Z6819,Z2248,Z2248⟩,⟨Z3390,Z7760,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z693 80),Z4839,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5639 u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u121 Z2544 121),Z6974,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3983,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1056,(R Z5267 u127 127),Z1056,Z1056⟩,⟨Z1924,(R Z5852 u127 127),Z1924,Z1924⟩,⟨Z2836,Z7256,Z2836,Z2836⟩⟩,⟨⟨Z296,(R Z4422 u96 96),Z296,Z296⟩,⟨Z1212,(R Z5411 u127 127),Z1212,Z1212⟩,⟨Z2080,Z6530,Z2080,Z2080⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7598 u99 99),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z515,Z4683,Z515,Z515⟩,⟨Z1406,Z5545,Z1406,Z1406⟩,⟨Z2266,(R Z6852 u108 108),Z2266,Z2266⟩,⟨Z3446,(R Z7800 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R (R u80 (R Z809 u79 79) 80) u96 96),Z4901,(R (R u80 (R Z809 u79 79) 80) u96 96),(R (R u80 (R Z809 u79 79) 80) u96 96)⟩,⟨(R u65 Z1704 65),(R Z5662 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2633,Z7003,Z2633,Z2633⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4071 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5317,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1963,(R Z5872 u127 127),Z1963,Z1963⟩,⟨(R u116 Z2905 116),Z7308,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4463 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R Z5438 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,(R Z6724 u99 99),Z2136,Z2136⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7652,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z554,Z4772,Z554,Z554⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5596 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z6889 u74 74),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3521⟩,⟨⟨Z873,(R Z4982 u96 96),Z873,Z873⟩,⟨Z1759,Z5715,Z1759,Z1759⟩,⟨(R u116 Z2698 116),(R (R Z7049 u74 74) u108 108),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3725⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4227,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1126,(R Z5348 u96 96),Z1126,Z1126⟩,⟨(R u7 Z1990 7),Z6070,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z7503,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4539,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1340 u74 74),(R Z5472 u127 127),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2210,Z6754,Z2210,Z2210⟩,⟨Z3351,(R Z7734 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R Z625 u45 45),Z4810,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u126 Z1535 126),(R Z5615 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2432,Z6919,Z2432,Z2432⟩,Z3570⟩,⟨⟨(R Z941 u20 20),Z5040,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1791,Z5758,Z1791,Z1791⟩,⟨Z2735,(R Z7129 u74 74),Z2735,Z2735⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5242 u96 96),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1871,Z5809,Z1871,Z1871⟩,⟨(R u126 Z2807 126),(R Z7211 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z267,Z4308,Z267,Z267⟩,⟨(R u71 Z1172 71),Z5380,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2058,Z6398,Z2058,Z2058⟩,⟨(R u57 Z3033 57),(R Z7561 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z452,Z4602,Z452,Z452⟩,⟨Z1389,(R Z5508 u127 127),Z1389,Z1389⟩,⟨Z2252,(R Z6832 u99 99),Z2252,Z2252⟩,⟨Z3417,(R Z7769 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z720 7),Z4865,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5643 u96 96),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2556,(R Z6978 u108 108),Z2556,Z2556⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4002,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1067,Z5279,Z1067,Z1067⟩,⟨Z1937,(R Z5856 u127 127),Z1937,Z1937⟩,⟨Z2849,Z7264,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z304 7),(R Z4434 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1224,(R Z5417 u127 127),Z1224,Z1224⟩,⟨(R u57 Z2086 57),(R Z6602 u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3207 126),(R Z7613 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z522,Z4711,Z522,Z522⟩,⟨(R u84 Z1422 84),(R Z5571 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u109 Z2326 109),(R Z6863 u99 99),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,(R Z7814 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z823 1),Z4942,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,Z5670,Z1724,Z1724⟩,⟨(R u116 Z2640 116),Z7013,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4111,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,Z5322,Z1107,Z1107⟩,⟨Z1969,Z5974,Z1969,Z1969⟩,⟨(R u116 Z2916 116),Z7326,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4471,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1288,(R (R Z5442 u96 96) u127 127),Z1288,Z1288⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6734 u74 74),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7675,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z561,(R Z4786 u96 96),Z561,Z561⟩,⟨Z1475,(R Z5601 u96 96),Z1475,Z1475⟩,⟨(R u126 Z2391 126),(R Z6893 u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3531⟩,⟨⟨(R u84 Z891 84),(R Z4987 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1763,Z5732,Z1763,Z1763⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7095 u74 74),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3752⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4239,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1132 7),Z5352,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z6098,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z7513,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4548,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1349,Z5478,Z1349,Z1349⟩,⟨Z2234,(R Z6760 u108 108),Z2234,Z2234⟩,⟨Z3357,Z7743,Z3357,Z3357⟩⟩,⟨⟨(R u109 Z644 109),(R Z4825 u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u126 Z1546 126),(R Z5620 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2459,Z6931,Z2459,Z2459⟩,Z3579⟩,⟨⟨(R u84 Z947 84),(R Z5053 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1822,(R Z5773 u127 127),Z1822,Z1822⟩,⟨(R Z2745 u61 61),(R Z7137 u74 74),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,(R (R Z5246 u96 96) u127 127),Z1032,Z1032⟩,⟨(R u109 Z1899 109),(R Z5816 u127 127),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u126 Z2815 126),Z7226,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z272,Z4334,Z272,Z272⟩,⟨Z1182,Z5397,Z1182,Z1182⟩,⟨Z2068,Z6426,Z2068,Z2068⟩,⟨(R u121 Z3048 121),Z7588,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z461,Z4650,Z461,Z461⟩,⟨Z1393,(R Z5514 u96 96),Z1393,Z1393⟩,⟨Z2256,(R Z6841 u99 99),Z2256,Z2256⟩,⟨Z3425,(R (R Z7778 u99 99) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u80 Z795 80),Z4873,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u1 Z1663 1),(R Z5647 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6983,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4014,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1074,Z5296,Z1074,Z1074⟩,⟨Z1951,Z5860,Z1951,Z1951⟩,⟨(R Z2872 u127 127),(R (R Z7274 u99 99) u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4450 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1239 57),Z5425,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6658 u108 108),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u64 Z3219 64),Z7624,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4726 u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1430,(R Z5586 u127 127),Z1430,Z1430⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6868 u99 99),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3498,(R (R Z7829 u99 99) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z847 65),(R Z4951 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1736,(R Z5679 u127 127),Z1736,Z1736⟩,⟨(R u116 Z2648 116),(R Z7019 u99 99),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4199,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,Z5331,Z1114,Z1114⟩,⟨Z1974,Z5994,Z1974,Z1974⟩,⟨(R u57 Z2940 57),Z7362,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4491,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5453 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2187 u74 74),(R Z6740 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3319,(R Z7698 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z577 80),Z4796,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1485,(R Z5605 u96 96),Z1485,Z1485⟩,⟨Z2407,(R (R Z6897 u74 74) u108 108),Z2407,Z2407⟩,Z3546⟩,⟨⟨(R u84 Z904 84),Z4992,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1771,Z5740,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7101 u74 74),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4248,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1141 7),Z5357,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),(R (R Z6154 u74 74) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7524 u99 99),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4562,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,Z5491,Z1372,Z1372⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6775 u108 108),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3375,(R Z7748 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4829 u96 96),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1557,(R (R Z5624 u96 96) u127 127),Z1557,Z1557⟩,⟨(R u80 Z2489 80),Z6953,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3594⟩,⟨⟨(R u84 Z997 84),Z5198,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1829,Z5779,Z1829,Z1829⟩,⟨Z2757,(R (R Z7148 u74 74) u108 108),Z2757,Z2757⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5207 u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1842 u52 52),Z5784,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2767 u125 125),(R (R Z7159 u74 74) u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4275,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z5368,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,Z6358,Z2041,Z2041⟩,⟨(R u57 Z3019 57),Z7533,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4578,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,(R Z5498 u127 127),Z1379,Z1379⟩,⟨Z2245,(R Z6811 u99 99),Z2245,Z2245⟩,⟨Z3385,Z7754,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z681 80),(R Z4835 u96 96),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1578,(R Z5636 u96 96),Z1578,Z1578⟩,⟨(R u57 Z2515 57),Z6965,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3927,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1051,Z5261,Z1051,Z1051⟩,⟨(R u109 Z1911 109),(R Z5849 u127 127),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2826,(R Z7250 u99 99),Z2826,Z2826⟩⟩,⟨⟨Z293,Z4399,Z293,Z293⟩,⟨(R Z1205 u20 20),(R Z5407 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2077,Z6510,Z2077,Z2077⟩,⟨(R u64 Z3078 64),(R Z7593 u108 108),(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z503,(R Z4670 u127 127),Z503,Z503⟩,⟨Z1400,(R Z5519 u96 96),Z1400,Z1400⟩,⟨Z2262,Z6848,Z2262,Z2262⟩,⟨Z3441,(R Z7793 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R Z4893 u127 127),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R u65 Z1694 65),(R (R Z5652 u96 96) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z6997 u108 108),Z2613,Z2613⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4055,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,(R Z5309 u127 127),Z1082,Z1082⟩,⟨Z1960,(R Z5868 u127 127),Z1960,Z1960⟩,⟨(R Z2877 u127 127),(R Z7287 u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4459 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1270 121),(R Z5434 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z6714,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7639 u108 108),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z548,Z4741,Z548,Z548⟩,⟨(R Z1443 u96 96),(R Z5592 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z6885 u74 74),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3506,(R Z7850 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z856 65),(R Z4979 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,(R Z5706 u127 127),Z1755,Z1755⟩,⟨(R u116 Z2694 116),(R Z7031 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4216,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1123,(R Z5345 u96 96),Z1123,Z1123⟩,⟨(R u7 Z1984 7),(R Z6030 u74 74),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7387,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4515,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1337 u74 74),Z5467,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2198,(R Z6747 u74 74),Z2198,Z2198⟩,⟨Z3327,(R Z7723 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z599,Z4803,Z599,Z599⟩,⟨(R Z1498 u125 125),(R Z5611 u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2427 u45 45),Z6906,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3564⟩,⟨⟨Z935,(R Z5020 u127 127),Z935,Z935⟩,⟨Z1788,(R Z5752 u127 127),Z1788,Z1788⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z7114 u74 74) u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5234 u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 Z1860 116),(R Z5788 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2800 126),Z7203,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4294,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z5375,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,Z6378,Z2052,Z2052⟩,⟨(R u57 Z3030 57),(R (R Z7548 u99 99) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4588 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,(R Z5505 u127 127),Z1386,Z1386⟩,⟨Z2249,(R Z6822 u99 99),Z2249,Z2249⟩,⟨Z3412,Z7762,Z3412,Z3412⟩⟩,⟨⟨(R Z703 u74 74),Z4847,(R Z703 u74 74),(R Z703 u74 74)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z5640 u96 96),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2548 121),(R Z6975 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3988,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1058,Z5271,Z1058,Z1058⟩,⟨Z1925,Z5853,Z1925,Z1925⟩,⟨Z2837,(R Z7258 u99 99),Z2837,Z2837⟩⟩,⟨⟨Z297,(R Z4430 u96 96),Z297,Z297⟩,⟨(R u84 Z1215 84),(R Z5414 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2081,Z6550,Z2081,Z2081⟩,⟨(R u126 Z3204 126),(R Z7601 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z517,Z4688,Z517,Z517⟩,⟨Z1407,Z5549,Z1407,Z1407⟩,⟨Z2267,(R Z6856 u99 99),Z2267,Z2267⟩,⟨Z3449,(R Z7802 u99 99),Z3449,Z3449⟩⟩,⟨⟨Z811,(R Z4902 u127 127),Z811,Z811⟩,⟨Z1712,Z5663,Z1712,Z1712⟩,⟨(R Z2634 u52 52),(R Z7005 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4072 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,Z5318,Z1103,Z1103⟩,⟨Z1965,Z5954,Z1965,Z1965⟩,⟨(R u116 Z2910 116),(R Z7313 u99 99),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4464 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R Z5439 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,Z6725,Z2151,Z2151⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7656 u108 108),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z555,Z4774,Z555,Z555⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5597 u96 96) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),(R Z6890 u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3524⟩,⟨⟨Z882,(R Z4984 u96 96),Z882,Z882⟩,⟨Z1760,(R Z5716 u127 127),Z1760,Z1760⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7083 u74 74),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3729⟩⟩,⟨⟨⟨Z163,Z4230,Z163,Z163⟩,⟨Z1127,(R Z5349 u96 96),Z1127,Z1127⟩,⟨(R u7 Z1992 7),(R Z6074 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),(R Z7505 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4543,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1341,Z5474,Z1341,Z1341⟩,⟨Z2213,Z6756,Z2213,Z2213⟩,⟨Z3352,Z7736,Z3352,Z3352⟩⟩,⟨⟨Z631,Z4811,Z631,Z631⟩,⟨(R u126 Z1536 126),(R (R Z5616 u96 96) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u109 Z2438 109),Z6920,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3572⟩,⟨⟨(R Z942 u20 20),(R Z5041 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1818,Z5759,Z1818,Z1818⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7130 u74 74) u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5243 u96 96),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1893 u45 45),(R Z5810 u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 Z2809 126),Z7217,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z268,(R Z4311 u127 127),Z268,Z268⟩,⟨(R u71 Z1174 71),(R Z5381 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2059,Z6406,Z2059,Z2059⟩,⟨(R u57 Z3034 57),Z7568,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z453,Z4610,Z453,Z453⟩,⟨Z1390,(R Z5509 u96 96),Z1390,Z1390⟩,⟨Z2253,(R Z6835 u108 108),Z2253,Z2253⟩,⟨Z3420,Z7771,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z722 7),Z4866,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1611,(R Z5644 u96 96),Z1611,Z1611⟩,⟨Z2560,Z6979,Z2560,Z2560⟩,Z3645⟩⟩,⟨⟨⟨Z35,Z4010,Z35,Z35⟩,⟨Z1070,(R Z5284 u127 127),Z1070,Z1070⟩,⟨(R (R Z1945 u46 46) u54 54),Z5857,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2852,(R Z7265 u99 99),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z305 7),(R Z4443 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1227 84),Z5419,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2097 57),(R Z6614 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3208 126),(R (R Z7614 u99 99) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z529,Z4715,Z529,Z529⟩,⟨Z1423,Z5575,Z1423,Z1423⟩,⟨(R u109 Z2330 109),(R Z6864 u99 99),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3458,(R (R Z7823 u99 99) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),Z4946,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,(R Z5671 u127 127),Z1726,Z1726⟩,⟨(R u116 Z2643 116),(R Z7016 u99 99),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4115,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,Z5324,Z1108,Z1108⟩,⟨Z1971,Z5978,Z1971,Z1971⟩,⟨Z2920,Z7335,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z328 71),Z4474,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1290,Z5444,Z1290,Z1290⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6735 u74 74),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7692,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z562,Z4787,Z562,Z562⟩,⟨Z1476,(R Z5602 u96 96),Z1476,Z1476⟩,⟨(R u126 Z2393 126),(R (R Z6894 u74 74) u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3533⟩,⟨⟨(R u84 Z892 84),(R Z4988 u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1764,Z5736,Z1764,Z1764⟩,⟨(R u116 Z2703 116),(R Z7096 u74 74),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4240,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1135 7),Z5353,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R Z6130 u74 74),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R Z7515 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4551 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1358,Z5479,Z1358,Z1358⟩,⟨(R (R Z2236 u99 99) u108 108),Z6761,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3359,(R Z7744 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z646 u79 79),(R Z4826 u96 96),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R Z1547 u96 96),(R Z5621 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u64 Z2462 64),Z6947,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3589⟩,⟨⟨(R u84 Z948 84),(R Z5056 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1823,Z5776,Z1823,Z1823⟩,⟨Z2749,(R (R Z7141 u74 74) u108 108),Z2749,Z2749⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,Z5247,Z1044,Z1044⟩,⟨Z1900,Z5839,Z1900,Z1900⟩,⟨(R u126 Z2816 126),Z7227,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z286,Z4350,Z286,Z286⟩,⟨Z1197,Z5401,Z1197,Z1197⟩,⟨Z2070,(R Z6434 u108 108),Z2070,Z2070⟩,⟨(R u121 Z3058 121),Z7589,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z462,Z4651,Z462,Z462⟩,⟨Z1394,(R Z5515 u96 96),Z1394,Z1394⟩,⟨Z2257,Z6842,Z2257,Z2257⟩,⟨Z3427,(R Z7779 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u80 Z797 80),Z4874,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u1 Z1666 1),(R Z5648 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6985 u99 99),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4022,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1075,Z5298,Z1075,Z1075⟩,⟨Z1952,(R Z5861 u127 127),Z1952,Z1952⟩,⟨(R Z2873 u127 127),(R Z7275 u99 99),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4451 u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1242 57),Z5426,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),(R Z6674 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3220 64),(R Z7627 u108 108),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z543,(R Z4727 u127 127),Z543,Z543⟩,⟨(R u84 Z1434 84),(R Z5587 u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6870 u108 108),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3500,(R Z7831 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z849 65),(R Z4953 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,Z5691,Z1743,Z1743⟩,⟨Z2652,Z7022,Z2652,Z2652⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4207,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1116,(R Z5340 u96 96),Z1116,Z1116⟩,⟨Z1975,Z5998,Z1975,Z1975⟩,⟨(R u57 Z2941 57),(R Z7366 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,Z4494,Z334,Z334⟩,⟨(R (R Z1313 u30 30) u58 58),Z5457,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z6741 u74 74) u99 99),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3321,(R Z7705 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z578 80),Z4797,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1487,(R Z5606 u96 96),Z1487,Z1487⟩,⟨(R Z2422 u45 45),(R Z6898 u74 74),(R Z2422 u45 45),(R Z2422 u45 45)⟩,Z3547⟩,⟨⟨(R u84 Z905 84),(R Z5001 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1773,Z5741,Z1773,Z1773⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z7103 u74 74) u108 108),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3775⟩⟩,⟨⟨⟨Z189,(R Z4251 u127 127),Z189,Z189⟩,⟨(R u7 Z1143 7),Z5361,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z6178,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7526,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,Z4563,Z387,Z387⟩,⟨Z1373,Z5492,Z1373,Z1373⟩,⟨(R (R Z2240 u99 99) u108 108),Z6796,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3378,(R Z7749 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4831 u96 96),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1559,(R Z5632 u96 96),Z1559,Z1559⟩,⟨(R u80 Z2495 80),(R Z6955 u108 108),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3595⟩,⟨⟨(R u84 Z998 84),Z5199,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1831,Z5780,Z1831,Z1831⟩,⟨Z2758,(R Z7151 u74 74),Z2758,Z2758⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5208,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1844 u52 52),(R Z5785 u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2769 u125 125),(R (R Z7163 u74 74) u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4276,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z5371,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2042,Z6362,Z2042,Z2042⟩,⟨(R u57 Z3020 57),(R Z7535 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4579,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,Z5500,Z1381,Z1381⟩,⟨Z2246,(R Z6814 u108 108),Z2246,Z2246⟩,⟨Z3386,(R Z7755 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u80 Z682 80),(R Z4836 u96 96),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1579,(R (R Z5637 u96 96) u127 127),Z1579,Z1579⟩,⟨(R u57 Z2518 57),Z6972,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3939,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1053,Z5262,Z1053,Z1053⟩,⟨(R u109 Z1914 109),Z5850,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2827,Z7252,Z2827,Z2827⟩⟩,⟨⟨Z294,Z4411,Z294,Z294⟩,⟨(R Z1207 u20 20),Z5409,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2078,Z6514,Z2078,Z2078⟩,⟨(R u64 Z3090 64),Z7594,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z512,(R Z4671 u127 127),Z512,Z512⟩,⟨Z1401,(R (R Z5520 u96 96) u127 127),Z1401,Z1401⟩,⟨Z2264,(R Z6849 u99 99),Z2264,Z2264⟩,⟨Z3443,(R Z7798 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R (R u80 (R Z807 u79 79) 80) u96 96),Z4896,(R (R u80 (R Z807 u79 79) 80) u96 96),(R (R u80 (R Z807 u79 79) 80) u96 96)⟩,⟨(R u65 Z1695 65),Z5660,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,Z7001,Z2629,Z2629⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4059,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,(R Z5312 u127 127),Z1088,Z1088⟩,⟨Z1961,(R Z5870 u127 127),Z1961,Z1961⟩,⟨Z2878,(R Z7289 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z317 7),(R Z4460 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),(R Z5436 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6719,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7647,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z549,Z4749,Z549,Z549⟩,⟨Z1447,(R Z5594 u96 96),Z1447,Z1447⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z6887 u74 74),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3517⟩,⟨⟨Z859,(R Z4980 u96 96),Z859,Z859⟩,⟨Z1756,(R Z5707 u127 127),Z1756,Z1756⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7043 u74 74),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3715⟩⟩,⟨⟨⟨Z141,Z4218,Z141,Z141⟩,⟨Z1124,(R Z5346 u96 96),Z1124,Z1124⟩,⟨(R u7 Z1986 7),Z6050,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),Z7491,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4518,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1338 u74 74),Z5470,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2200,Z6750,Z2200,Z2200⟩,⟨Z3337,(R Z7727 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z620,Z4804,Z620,Z620⟩,⟨(R Z1499 u125 125),(R Z5613 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2428 109),(R Z6910 u99 99),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3568⟩,⟨⟨(R Z938 u20 20),Z5022,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1789,Z5754,Z1789,Z1789⟩,⟨(R u116 Z2713 116),(R Z7120 u74 74),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5237 u96 96),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 Z1863 116),Z5800,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 Z2803 126),Z7204,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4299,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),Z5376,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2053,Z6382,Z2053,Z2053⟩,⟨(R u57 Z3031 57),Z7556,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z436 u74 74),Z4594,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1387,Z5506,Z1387,Z1387⟩,⟨Z2250,(R Z6825 u108 108),Z2250,Z2250⟩,⟨Z3413,(R Z7763 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),(R Z4848 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z5641 u96 96),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2550 121),Z6976,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3995,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1060,Z5275,Z1060,Z1060⟩,⟨Z1928,Z5854,Z1928,Z1928⟩,⟨Z2838,(R Z7261 u108 108),Z2838,Z2838⟩⟩,⟨⟨Z298,(R Z4431 u96 96),Z298,Z298⟩,⟨(R u84 Z1220 84),Z5415,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2082,(R Z6554 u108 108),Z2082,Z2082⟩,⟨(R u126 Z3205 126),(R Z7605 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z518,(R Z4691 u127 127),Z518,Z518⟩,⟨Z1410,(R Z5550 u127 127),Z1410,Z1410⟩,⟨(R u109 Z2323 109),Z6858,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3454,(R Z7808 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z814 1),(R Z4903 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1715,Z5665,Z1715,Z1715⟩,⟨(R Z2635 u52 52),(R Z7009 u99 99),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4084,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1104,Z5320,Z1104,Z1104⟩,⟨Z1966,(R Z5958 u74 74),Z1966,Z1966⟩,⟨(R u116 Z2911 116),Z7314,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4466 u96 96) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),(R Z5440 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6727 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R Z7669 u99 99) u108 108),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z556,Z4782,Z556,Z556⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5598 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),(R Z6891 u74 74),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3527⟩,⟨⟨(R Z885 u20 20),(R Z4985 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1761,Z5718,Z1761,Z1761⟩,⟨(R u116 Z2700 116),(R Z7084 u74 74),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3732⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4232,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1128,(R Z5350 u96 96),Z1128,Z1128⟩,⟨(R u7 Z1993 7),Z6078,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z7506,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4546,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1346,Z5476,Z1346,Z1346⟩,⟨Z2214,(R Z6757 u99 99),Z2214,Z2214⟩,⟨Z3353,(R Z7737 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u109 Z632 109),(R Z4812 u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u126 Z1544 126),(R Z5618 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6925 u99 99),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3574⟩,⟨⟨Z943,Z5045,Z943,Z943⟩,⟨Z1819,(R Z5760 u127 127),Z1819,Z1819⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7132 u74 74),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1017 84),(R Z5244 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1894,Z5814,Z1894,Z1894⟩,⟨(R u126 Z2812 126),(R Z7220 u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z269,(R Z4318 u96 96),Z269,Z269⟩,⟨(R u71 Z1175 71),Z5387,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2064,Z6410,Z2064,Z2064⟩,⟨(R u121 Z3046 121),Z7578,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z456,Z4614,Z456,Z456⟩,⟨Z1391,(R Z5511 u96 96),Z1391,Z1391⟩,⟨Z2254,Z6839,Z2254,Z2254⟩,⟨Z3422,(R Z7772 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),(R Z4867 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u64 Z1624 64),(R Z5645 u96 96),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6981,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4011,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,Z5292,Z1072,Z1072⟩,⟨(R (R Z1948 u46 46) u54 54),Z5858,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2854,(R Z7268 u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z306 7),(R Z4445 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1232 u96 96),Z5421,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2099 57),(R Z6634 u99 99),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3209 126),(R Z7615 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z535,Z4722,Z535,Z535⟩,⟨(R u84 Z1428 84),(R Z5576 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u109 Z2332 109),(R (R Z6865 u99 99) u108 108),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3489,(R Z7824 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z843 65),Z4947,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,Z5673,Z1729,Z1729⟩,⟨(R u116 Z2644 116),(R Z7017 u99 99),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3690⟩⟩,⟨⟨⟨Z88,Z4116,Z88,Z88⟩,⟨Z1110,Z5325,Z1110,Z1110⟩,⟨Z1972,Z5986,Z1972,Z1972⟩,⟨(R u116 Z2923 116),Z7337,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4478,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1302,Z5447,Z1302,Z1302⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z6737 u74 74),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3317,(R Z7693 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z566,Z4789,Z566,Z566⟩,⟨Z1478,(R Z5603 u96 96),Z1478,Z1478⟩,⟨(R u126 Z2394 126),(R Z6895 u74 74),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3534⟩,⟨⟨(R u84 Z901 84),(R Z4989 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1767,(R Z5737 u127 127),Z1767,Z1767⟩,⟨(R u116 Z2704 116),(R Z7097 u74 74),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4243,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1137 7),Z5354,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),(R Z6138 u74 74),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),(R Z7518 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4552 u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1364,(R Z5480 u127 127),Z1364,Z1364⟩,⟨(R (R Z2237 u99 99) u108 108),Z6769,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3372,Z7745,Z3372,Z3372⟩⟩,⟨⟨Z652,(R Z4827 u96 96),Z652,Z652⟩,⟨Z1553,(R Z5622 u96 96),Z1553,Z1553⟩,⟨Z2482,Z6950,Z2482,Z2482⟩,Z3591⟩,⟨⟨(R u84 Z952 84),(R Z5195 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1825,Z5777,Z1825,Z1825⟩,⟨Z2751,(R (R Z7145 u74 74) u99 99),Z2751,Z2751⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,Z5248,Z1046,Z1046⟩,⟨(R u109 Z1902 109),Z5841,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u126 Z2818 126),(R Z7241 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z288,Z4359,Z288,Z288⟩,⟨Z1202,(R Z5402 u127 127),Z1202,Z1202⟩,⟨Z2072,Z6462,Z2072,Z2072⟩,⟨(R u121 Z3060 121),(R Z7590 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z465,Z4654,Z465,Z465⟩,⟨Z1395,(R Z5516 u96 96),Z1395,Z1395⟩,⟨Z2258,Z6843,Z2258,Z2258⟩,⟨Z3428,(R Z7783 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z799 80),(R Z4875 u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u1 Z1672 1),(R (R Z5649 u96 96) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2598 116),Z6986,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4027,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,Z5300,Z1076,Z1076⟩,⟨Z1954,(R Z5862 u127 127),Z1954,Z1954⟩,⟨Z2874,(R Z7279 u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z312 7),(R Z4455 u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u57 Z1248 57),Z5429,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),(R Z6690 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3221 64),Z7634,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4730 u127 127),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u84 Z1435 84),(R Z5588 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6874 u108 108),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3501,(R Z7837 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z851 65),Z4960,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,Z5694,Z1744,Z1744⟩,⟨Z2657,(R Z7023 u108 108),Z2657,Z2657⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4211,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R Z5341 u96 96),Z1118,Z1118⟩,⟨Z1976,(R Z6002 u99 99),Z1976,Z1976⟩,⟨(R u57 Z2945 57),(R Z7370 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4499,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5458,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2189,(R Z6743 u74 74),Z2189,Z2189⟩,⟨Z3323,(R Z7708 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z580,(R Z4798 u127 127),Z580,Z580⟩,⟨(R Z1495 u125 125),(R (R Z5607 u96 96) u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2423 u45 45),(R Z6900 u74 74),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3550⟩,⟨⟨Z915,(R Z5011 u127 127),Z915,Z915⟩,⟨Z1779,(R Z5742 u127 127),Z1779,Z1779⟩,⟨(R u116 Z2709 116),(R Z7106 u74 74),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3776⟩⟩,⟨⟨⟨Z194,Z4259,Z194,Z194⟩,⟨(R u7 Z1146 7),Z5363,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z6194,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7527 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4567,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,Z5494,Z1375,Z1375⟩,⟨(R Z2241 u99 99),(R Z6799 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3380,(R (R Z7750 u99 99) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4832 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1560,(R Z5633 u96 96),Z1560,Z1560⟩,⟨(R (R Z2501 u108 108) u128 128),Z6959,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3606⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5202,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1833,Z5781,Z1833,Z1833⟩,⟨Z2761,(R (R Z7153 u74 74) u99 99),Z2761,Z2761⟩,Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26251 ok26251)
