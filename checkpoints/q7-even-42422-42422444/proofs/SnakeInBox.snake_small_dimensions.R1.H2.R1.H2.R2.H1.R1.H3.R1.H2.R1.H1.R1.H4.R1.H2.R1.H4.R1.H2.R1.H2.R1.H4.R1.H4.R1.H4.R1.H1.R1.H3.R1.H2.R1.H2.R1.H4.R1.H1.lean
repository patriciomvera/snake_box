import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s41468 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 925793) (lf 6124994653782087483412) (lf 90117)) (node (lf 53328528777233) (lf 981883683873701940) (lf 53328528777233) (lf 53328528777233)) (node (lf 34638576115755) (lf 963886874261880872) (lf 34638576115755) (lf 34638576115755)) (node (lf 12618104422856248672326) (lf 1144040757645852736) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 1269899) (lf 3375401) (lf 6272631657866327261206) (lf 1269899)) (node (lf 819750800901554310) (lf 1053952273296474184) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15235326147) (lf 9150611975841031946284) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195735) (lf 9371954913417183887446) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1812111379) (lf 3244369) (lf 7674728324857902694426) (lf 1812111379)) (node (lf 4228243495) (lf 9150359765465805717532) (lf 4228243495) (lf 4228243495)) (node (lf 114912455614661) (lf 918834384642506806) (lf 114912455614661) (lf 114912455614661)) (node (lf 13208400242012121219110) (lf 909809593067159560) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 85231410240267290920763402) (lf 9060024331) (lf 8781442906086034505770) (lf 85231410240267290920763402)) (node (lf 1499191) (lf 1008900880973791272) (lf 1499191) (lf 1499191)) (node (lf 14966972615) (lf 9150593969139103825978) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712696983758) (lf 936859778536783880) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 1204359) (lf 3227913) (lf 6493974571253223391252) (lf 1204359)) (node (lf 2886000675) (lf 100064618741814) (lf 2886000675) (lf 2886000675)) (node (lf 1532077) (lf 1117015860944044072) (lf 1532077) (lf 1532077)) (node (lf 135804653068439) (lf 8265123239698251857992) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 6346382602072256233604) (lf 3260721) (lf 7674638250666331865110) (lf 6346382602072256233604)) (node (lf 10920688686960707141640) (lf 1008923970718318603) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 117111478853827) (lf 981883680853590068) (lf 117111478853827) (lf 117111478853827)) (node (lf 9371954918371161129118) (lf 1053965465624068192) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 3556941843) (lf 3473755) (lf 7453313356075991760928) (lf 3556941843)) (node (lf 62126769446959) (lf 837755296893321244) (lf 62126769446959) (lf 62126769446959)) (node (lf 99740291233317385855918090) (lf 9371864823832450269238) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407143297191) (lf 828750296124751880) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1286173) (lf 963856091493089308) (lf 7674737344151785357360) (lf 1286173)) (node (lf 101717107957911) (lf 1035926877187244072) (lf 101717107957911) (lf 101717107957911)) (node (lf 101553901350691461298454544) (lf 1053952271081603136) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023651) (lf 8191020978444014092300) (lf 2023651) (lf 2023651)))) (node (node (node (lf 2483134469) (lf 3162391) (lf 6789167512429386874900) (lf 2483134469)) (node (lf 55528894308389) (lf 109955995140103) (lf 55528894308389) (lf 55528894308389)) (node (lf 96114251527134608588390430) (lf 6863008545114027376684) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 136354475983048) (lf 9372062992111659581512) (lf 136354475983048) (lf 136354475983048))) (node (node (lf 1433745) (lf 3440955) (lf 6125039693076896153626) (lf 1433745)) (node (lf 8633859947400709554314) (lf 1144037459110920203) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412634141899923931268) (lf 8412670159695316156468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181492323) (lf 738667307118723080) (lf 7181492323) (lf 7181492323))) (node (node (lf 7822230220957683957892) (lf 3408231) (lf 6789194542823244169252) (lf 7822230220957683957892)) (node (lf 1466419) (lf 1144000075715313692) (lf 1466419) (lf 1466419)) (node (lf 44535388921869) (lf 1116992771199991862) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630363545429098570) (lf 828753594659684360) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10805813397) (lf 109960223064104) (lf 7674755362948341383224) (lf 10805813397)) (node (lf 9076626847213796245654) (lf 963872580610506792) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107603027) (lf 1035944469373550656) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 7305604284502109274124) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 581639) (lf 3375389) (lf 8191246162823429537812) (lf 581639)) (node (lf 1026919682631049348) (lf 126452897726528) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 35738356228129) (lf 1053936877918748716) (lf 35738356228129) (lf 35738356228129)) (node (lf 122060489179290) (lf 1026937270790029396) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 5435957261) (lf 3162439) (lf 7010528444612839030810) (lf 5435957261)) (node (lf 97318390292621) (lf 900805692213231644) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023060679) (lf 9371972909123995729972) (lf 127008023060679) (lf 127008023060679)) (node (lf 1603336999258325028) (lf 882786895388639240) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1543675913) (lf 3359091) (lf 7305703377987562766374) (lf 1543675913)) (node (lf 1387139475112869924) (lf 8412724189696705167388) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 5436465223) (lf 8486403096093294919738) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574823) (lf 882806686598234120) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805829783) (lf 954857688062918700) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023605) (lf 7516717096) (lf 66524816023605) (lf 66524816023605)) (node (lf 186922681647172) (lf 1053962166686400576) (lf 186922681647172) (lf 186922681647172)) (node (lf 140204310388959) (lf 7453250294686092181516) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 7231799298206673846292) (lf 155659)) (node (lf 87046201075363972919820304) (lf 98963563118603) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1414164371814629402) (lf 981902372551442472) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14430134471) (lf 136347495825472) (lf 14430134471) (lf 14430134471))) (node (node (lf 42333143965709) (lf 3162411) (lf 7674584207470803320854) (lf 42333143965709)) (node (lf 8486322024707295297670) (lf 109960491827272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161633475) (lf 1144008871808729132) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862863) (lf 1035945569556414550) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 5570224147) (lf 3375445) (lf 6789140497428692369440) (lf 5570224147)) (node (lf 11879702695) (lf 7379508363183486566428) (lf 11879702695) (lf 11879702695)) (node (lf 14027399367) (lf 1026920777310011446) (lf 14027399367) (lf 14027399367)) (node (lf 15504007335) (lf 720660604922314760) (lf 15504007335) (lf 15504007335))) (node (node (lf 120407194837147) (lf 117656804573195) (lf 7674674290458467172394) (lf 120407194837147)) (node (lf 34638307680279) (lf 94565516541992) (lf 34638307680279) (lf 34638307680279)) (node (lf 53331750412361) (lf 9371981919621785370682) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372022478413690945710) (lf 5682263784414951669772) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 1335435) (lf 3195149) (lf 7305631310497920057364) (lf 1335435)) (node (lf 11476967587) (lf 102258876825611) (lf 11476967587) (lf 11476967587)) (node (lf 1417373) (lf 1053968763756265512) (lf 1417373) (lf 1417373)) (node (lf 14430150857) (lf 9371927884122838220872) (lf 14430150857) (lf 14430150857))) (node (node (lf 7527046286980775231620) (lf 3391797) (lf 7674674279463350894614) (lf 7527046286980775231620)) (node (lf 32438613270563) (lf 1144031962157006934) (lf 32438613270563) (lf 32438613270563)) (node (lf 125908377182403) (lf 1053941275965259828) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510338129) (lf 1117018059967430756) (lf 6510338129) (lf 6510338129))) (node (node (lf 5704687637) (lf 3244383) (lf 7305793446681575456800) (lf 5704687637)) (node (lf 62126769446953) (lf 837755300114546716) (lf 62126769446953) (lf 62126769446953)) (node (lf 129206509478091) (lf 8265105215404137693238) (lf 129206509478091) (lf 129206509478091)) (node (lf 15504023753) (lf 909815090625380360) (lf 15504023753) (lf 15504023753))) (node (node (lf 18143888187405) (lf 85769423388683) (lf 7305766438277950718008) (lf 18143888187405)) (node (lf 135802102669479) (lf 837769590141796392) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556937) (lf 954875276826345536) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859763) (lf 6272568601973985820684) (lf 1859763) (lf 1859763)))) (node (node (node (lf 4630814725) (lf 3293463) (lf 7010591491709087449108) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 116557292929088) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866551) (lf 9371765739143089799212) (lf 140200551866551) (lf 140200551866551)) (node (lf 52232909840411) (lf 1035940071998275660) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1695883) (lf 3162431) (lf 7231844337501482516506) (lf 1695883)) (node (lf 1417261) (lf 1117019160485757030) (lf 1417261) (lf 1417261)) (node (lf 47833655337027) (lf 9371900851529957670964) (lf 47833655337027) (lf 47833655337027)) (node (lf 15772459235) (lf 828739301008310280) (lf 15772459235) (lf 15772459235))) (node (node (lf 3691241495) (lf 3391851) (lf 7453277329477995986980) (lf 3691241495)) (node (lf 12282405043) (lf 900805694897848348) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082885) (lf 918836583665762362) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411962027) (lf 999890383049900040) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302559) (lf 117653515862027) (lf 8191291226307494019142) (lf 1302559)) (node (lf 35737953558581) (lf 1053944574500093992) (lf 35737953558581) (lf 35737953558581)) (node (lf 6107586579) (lf 1144030862041055296) (lf 6107586579) (lf 6107586579)) (node (lf 17114783959) (lf 6125039685380314759180) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 2751537157) (lf 3522845) (lf 6272586621870053474326) (lf 2751537157)) (node (lf 30239724216359) (lf 7516717067) (lf 30239724216359) (lf 30239724216359)) (node (lf 35737953509409) (lf 900814490990870572) (lf 35737953509409) (lf 35737953509409)) (node (lf 53332690034775) (lf 9371981933915436531796) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 3288604689) (lf 3293511) (lf 8191120065332397817882) (lf 3288604689)) (node (lf 11879686309) (lf 1026906483658653724) (lf 11879686309) (lf 11879686309)) (node (lf 8486430125394151096454) (lf 1144013269855240244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789605) (lf 999880487445102600) (lf 15369789605) (lf 15369789605))) (node (node (lf 3825393673) (lf 3539315) (lf 7305739406784581795878) (lf 3825393673)) (node (lf 1387139475112755220) (lf 9150611967044938924060) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 6375989323) (lf 9150503897146556252218) (lf 6375989323) (lf 6375989323)) (node (lf 61030076833839) (lf 999900278654697480) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12819095707) (lf 1008900880973791243) (lf 12819095707) (lf 12819095707)) (node (lf 4362543145) (lf 954873077803057192) (lf 4362543145) (lf 4362543145)) (node (lf 186922681532436) (lf 1026943867054456896) (lf 186922681532436) (lf 186922681532436)) (node (lf 140204243271902) (lf 7674638245168773726220) (lf 140204243271902) (lf 140204243271902))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 6051225691885624573972) (lf 548883)) (node (lf 1008894837821505680) (lf 1144013269854748683) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12819325083) (lf 1117010363385823272) (lf 12819325083) (lf 12819325083)) (node (lf 14967038103) (lf 918844282663174216) (lf 14967038103) (lf 14967038103))) (node (node (lf 81000833945388945089052676) (lf 3309867) (lf 7305658333195195957270) (lf 81000833945388945089052676)) (node (lf 31339370061863) (lf 1008918475777507404) (lf 31339370061863) (lf 31339370061863)) (node (lf 55531042021443) (lf 837768491032854580) (lf 55531042021443) (lf 55531042021443)) (node (lf 122610245099679) (lf 9150593986731289870426) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 14161191059) (lf 3490133) (lf 6789167519026456641568) (lf 14161191059)) (node (lf 12819226795) (lf 8486313007608072929308) (lf 12819226795) (lf 12819226795)) (node (lf 1712329) (lf 1116992771199598646) (lf 1712329) (lf 1712329)) (node (lf 16577781959) (lf 882790193923571720) (lf 16577781959) (lf 16577781959))) (node (node (lf 120407194820755) (lf 85770966990876) (lf 7231952435987167510576) (lf 120407194820755)) (node (lf 65424633159703) (lf 98960341893160) (lf 65424633159703) (lf 65424633159703)) (node (lf 62128917192781) (lf 9372062984415078187066) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792661942320) (lf 6272559594774731063308) (lf 1657386792661942320) (lf 1657386792661942320)))) (node (node (node (lf 1597603) (lf 3326221) (lf 6493992585651732906004) (lf 1597603)) (node (lf 12013854883) (lf 954865381221548043) (lf 12013854883) (lf 12013854883)) (node (lf 35738356244511) (lf 1144050653250650152) (lf 35738356244511) (lf 35738356244511)) (node (lf 16711868617) (lf 9150611991234194735176) (lf 16711868617) (lf 16711868617))) (node (node (lf 385031) (lf 3522869) (lf 7305793441184017317910) (lf 385031)) (node (lf 90067113590792198824411146) (lf 1144034161180262490) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125908377215173) (lf 7527172400960118521908) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321425) (lf 9372063008604333998182) (lf 15101321425) (lf 15101321425))) (node (node (lf 117110136283283) (lf 3514795) (lf 8191246169420499304480) (lf 117110136283283)) (node (lf 91882494649641645491191824) (lf 963856087936139292) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 129207314800843) (lf 8412724203990356328502) (lf 129207314800843) (lf 129207314800843)) (node (lf 16644882660) (lf 765702099425329160) (lf 16644882660) (lf 16644882660))) (node (node (lf 1279039888305586188) (lf 1144000075715018763) (lf 7453367412465659838520) (lf 1279039888305586188)) (node (lf 100617327796375) (lf 1026920777309929512) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008921229322191048) (lf 1035940071326974016) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523817079) (lf 7453160222693544607756) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 11074183301) (lf 3490073) (lf 7674674278363839266836) (lf 11074183301)) (node (lf 125906229502117) (lf 117657073008704) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551833759) (lf 9150422824656682041388) (lf 140200551833759) (lf 140200551833759)) (node (lf 1558297154224209946) (lf 1144026463994773580) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 1433759) (lf 3350935) (lf 6493992588950267789338) (lf 1433759)) (node (lf 26941055082509) (lf 136347495825419) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630687899719) (lf 8265123228703135580212) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007363) (lf 675621309442588680) (lf 15504007363) (lf 15504007363))) (node (node (lf 118209782145171) (lf 3162479) (lf 7231952429390097743908) (lf 118209782145171)) (node (lf 12550856883) (lf 8412670146501176623132) (lf 12550856883) (lf 12550856883)) (node (lf 114362968260804) (lf 1008908577555349562) (lf 114362968260804) (lf 114362968260804)) (node (lf 130857656139946) (lf 909820588183601160) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 6375612447) (lf 128652189450280) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558569) (lf 112155286831144) (lf 35737953558569) (lf 35737953558569)) (node (lf 14295916691) (lf 1035945568885194816) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 7231844329804901122060) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4899282953) (lf 3195173) (lf 6125039690877872898070) (lf 4899282953)) (node (lf 88859811084653856798556166) (lf 136347495432203) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5033730115) (lf 954857686519414828) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701855) (lf 1117009263874408532) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 11879456909) (lf 3162443) (lf 7453277323980437848090) (lf 11879456909)) (node (lf 1433647) (lf 1144000075715117084) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 7822257256844736544822) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 738672804676943880) (lf 1892455) (lf 1892455))) (node (node (lf 3825475593) (lf 3449251) (lf 8781478932684030279718) (lf 3825475593)) (node (lf 12148170917) (lf 9372062967922403770396) (lf 12148170917) (lf 12148170917)) (node (lf 7449862223) (lf 9150539925943575281722) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332299202606) (lf 909834881834975240) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14966841503) (lf 1144008872681259052) (lf 14966841503) (lf 14966841503)) (node (lf 136901614297269) (lf 1053952271081603112) (lf 136901614297269) (lf 136901614297269)) (node (lf 14295802005) (lf 1117015860944044096) (lf 14295802005) (lf 14295802005)) (node (lf 1148553160883421374) (lf 7305739392490930634764) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 7231817312605183361044) (lf 1138821)) (node (lf 123156108116112) (lf 981884783385329718) (lf 123156108116112) (lf 123156108116112)) (node (lf 105015911211163) (lf 119854284357672) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976631495) (lf 954873079682203720) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 112710479126669) (lf 3522861) (lf 6789167513528898502678) (lf 112710479126669)) (node (lf 26940786647049) (lf 1144030862645379156) (lf 26940786647049) (lf 26940786647049)) (node (lf 55531042086981) (lf 900818886352961588) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699579551) (lf 1144034160576168026) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 12013756563) (lf 3490135) (lf 7305703374689027883040) (lf 12013756563)) (node (lf 16040583343) (lf 819740898383806492) (lf 16040583343) (lf 16040583343)) (node (lf 58829979623499) (lf 9150485880549023481910) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526567) (lf 999883785980035080) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 8043492070650799079562) (lf 85771235622940) (lf 8191183127821809025072) (lf 8043492070650799079562)) (node (lf 93696104703966975552176150) (lf 963869282075574312) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 62128917192721) (lf 981894675969933376) (lf 62128917192721) (lf 62128917192721)) (node (lf 811091) (lf 7231790286609372577804) (lf 811091) (lf 811091)))) (node (node (node (lf 1409359877) (lf 3260687) (lf 6789149498030877360148) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 1008908580172857402) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 34638576148511) (lf 8264952087519248678956) (lf 34638576148511) (lf 34638576148511)) (node (lf 16711950537) (lf 9150639012831959007304) (lf 16711950537) (lf 16711950537))) (node (node (lf 81605370723245044590002182) (lf 3506487) (lf 7674737329858134196246) (lf 81605370723245044590002182)) (node (lf 129204227498147) (lf 123154362925152) (lf 129204227498147) (lf 129204227498147)) (node (lf 125907840311429) (lf 9150485879449511854132) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709957996704) (lf 666609712007053320) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 810733704834072708) (lf 3457381) (lf 7305658340891777351716) (lf 810733704834072708)) (node (lf 97318457409680) (lf 1035913683047809052) (lf 97318457409680) (lf 97318457409680)) (node (lf 8634058124478226456714) (lf 1026920778115612726) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16644866248) (lf 891802890870751240) (lf 16644866248) (lf 16644866248))) (node (node (lf 86322065875085) (lf 100059182333963) (lf 7453376419664914595896) (lf 86322065875085)) (node (lf 135801968320663) (lf 1144014369366392872) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008921229322158224) (lf 963886874261880896) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798679) (lf 6272586616372495335436) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1105927) (lf 3244315) (lf 7453367392674450538516) (lf 1105927)) (node (lf 1026919682631049378) (lf 123151745286155) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1144019321196232862) (lf 963864884029161516) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 122610245001371) (lf 981901274516242516) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1187857) (lf 3178821) (lf 6789149501329412243482) (lf 1187857)) (node (lf 1351104630041640972) (lf 774704900767809564) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 98531217821732469624815622) (lf 1008905280094470196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8634112179769926238370) (lf 747678904554258440) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 963870385950048390) (lf 3309935) (lf 8781478931584518651940) (lf 963870385950048390)) (node (lf 12550824083) (lf 9371900838335818137628) (lf 12550824083) (lf 12550824083)) (node (lf 112713499443340) (lf 102262098100282) (lf 112713499443340) (lf 112713499443340)) (node (lf 1957999) (lf 936845484885409800) (lf 1957999) (lf 1957999))) (node (node (lf 4228112407) (lf 837764098019508268) (lf 4228112407) (lf 4228112407)) (node (lf 66524279136297) (lf 123151745286184) (lf 66524279136297) (lf 66524279136297)) (node (lf 14698569923) (lf 1144031961552699456) (lf 14698569923) (lf 14698569923)) (node (lf 2039993) (lf 7453223273088327909388) (lf 2039993) (lf 2039993)))) (node (node (node (lf 221195) (lf 3227943) (lf 7231844335302459260950) (lf 221195)) (node (lf 100617059360931) (lf 918844284475113544) (lf 100617059360931) (lf 100617059360931)) (node (lf 6644359235) (lf 9150566939844758159404) (lf 6644359235) (lf 6644359235)) (node (lf 105784551419033653416149022) (lf 9150566962934502342742) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 14027202705) (lf 3342667) (lf 7453313352777456877594) (lf 14027202705)) (node (lf 7449485359) (lf 7822194192156302082076) (lf 7449485359) (lf 7449485359)) (node (lf 44535120437257) (lf 8486340043499488362550) (lf 44535120437257) (lf 44535120437257)) (node (lf 65428391780423) (lf 828744798566531080) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1261038684136964104) (lf 3187075) (lf 8781587019075087368230) (lf 1261038684136964104)) (node (lf 12416622741) (lf 94562295316520) (lf 12416622741) (lf 12416622741)) (node (lf 16040730831) (lf 8265123232001670463546) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485263) (lf 909835981346619400) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 6509830175) (lf 98965375156276) (lf 6509830175) (lf 6509830175)) (node (lf 136351858475188) (lf 1008918473160097832) (lf 136351858475188) (lf 136351858475188)) (node (lf 47834326425623) (lf 1117018059967332416) (lf 47834326425623) (lf 47834326425623)) (node (lf 1040449) (lf 8191264172823892541452) (lf 1040449) (lf 1040449)))))) (node (node (node (node (node (lf 286725) (lf 925761) (lf 6493929535256949604372) (lf 286725)) (node (lf 4362346513) (lf 981883680853491723) (lf 4362346513) (lf 4362346513)) (node (lf 34638576050203) (lf 1026937269984591912) (lf 34638576050203) (lf 34638576050203)) (node (lf 12618104422856248672278) (lf 128650377510976) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 1400971) (lf 3408169) (lf 6493992586751244533782) (lf 1400971)) (node (lf 1035923583015338118) (lf 109958679560199) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13624729795) (lf 9371972904725949218860) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862875) (lf 8486529212276024311894) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 5570207763) (lf 3260753) (lf 8781587012478017601562) (lf 5570207763)) (node (lf 7449468967) (lf 6715425576528734748700) (lf 7449468967) (lf 7449468967)) (node (lf 13490512069) (lf 954863182198341686) (lf 13490512069) (lf 13490512069)) (node (lf 13208400242012120989734) (lf 936831191234035720) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 85232590831888008332066826) (lf 94567060045835) (lf 7010591503803715354666) (lf 85232590831888008332066826)) (node (lf 34638441930791) (lf 1026915279751708712) (lf 34638441930791) (lf 34638441930791)) (node (lf 16040714439) (lf 9371954898024021098554) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712696983726) (lf 999913472794427400) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 1335431) (lf 3293449) (lf 6789122476433113088020) (lf 1335431)) (node (lf 3422871587) (lf 1116992772206690358) (lf 3422871587) (lf 3422871587)) (node (lf 1532061) (lf 125351842578472) (lf 1532061) (lf 1532061)) (node (lf 135804116066455) (lf 8486484168583169130568) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 7526974222789667537028) (lf 3309873) (lf 7010591492808599076886) (lf 7526974222789667537028)) (node (lf 10920724719606218129416) (lf 1035945571099918422) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 125907571876035) (lf 1008905279020466228) (lf 125907571876035) (lf 125907571876035)) (node (lf 9371954918370892693662) (lf 9150639026026098540640) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 3557007381) (lf 3490139) (lf 7674674284960909033504) (lf 3557007381)) (node (lf 35737416605737) (lf 7379535384781250838556) (lf 35737416605737) (lf 35737416605737)) (node (lf 99740291233317385788735498) (lf 954863184077553718) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805189808295) (lf 855771894291628040) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 18143888236565) (lf 981870486713761803) (lf 8781541988576371720240) (lf 18143888236565)) (node (lf 105015777091751) (lf 98963563118632) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912858317001) (lf 109958679560256) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023635) (lf 8781316788803793485836) (lf 2023635) (lf 2023635)))) (node (node (node (lf 4630618117) (lf 3211543) (lf 6789194534027151147028) (lf 4630618117)) (node (lf 55528894341157) (lf 109960223064128) (lf 55528894341157) (lf 55528894341157)) (node (lf 96114251522628260181950494) (lf 819749694476828716) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 136354475966664) (lf 954875278705459276) (lf 136354475966664) (lf 136354475966664))) (node (node (lf 1695889) (lf 3473723) (lf 6272613645666841002010) (lf 1695889)) (node (lf 8633913991695816810634) (lf 1117018060974129252) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8412670170696942895236) (lf 8486457135990288580660) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6913024067) (lf 747674506507681800) (lf 6913024067) (lf 6913024067))) (node (node (lf 954862087519248516) (lf 3457383) (lf 7010555471708161441828) (lf 954862087519248516)) (node (lf 3691421747) (lf 7822320292945868685340) (lf 3691421747) (lf 3691421747)) (node (lf 42336231399437) (lf 1144014369366868022) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545429098538) (lf 882796790993436680) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10805813389) (lf 116557292929064) (lf 8191291218610912624696) (lf 10805813389)) (node (lf 9076653869361651826838) (lf 981886979388424232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6107619411) (lf 1053958868151468096) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 7453178237092054122508) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1237127) (lf 3391773) (lf 7674755343157132083220) (lf 1237127)) (node (lf 1368103) (lf 126450682822667) (lf 1368103) (lf 1368103)) (node (lf 35738356162593) (lf 94565516705836) (lf 35738356162593) (lf 35738356162593)) (node (lf 120410617757850) (lf 9150611997831264501844) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 2214731785) (lf 3211591) (lf 7305676349792728727578) (lf 2214731785)) (node (lf 11611234469) (lf 954848888546983964) (lf 11611234469) (lf 11611234469)) (node (lf 127007486173379) (lf 1035926877858742324) (lf 127007486173379) (lf 127007486173379)) (node (lf 1603336999258325028) (lf 891794094777597960) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 3825393685) (lf 3391859) (lf 8781442903887011250214) (lf 3825393685)) (node (lf 1387139475112869908) (lf 8486511165991677591580) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 6376005711) (lf 900822187572265018) (lf 6376005711) (lf 6376005711)) (node (lf 62129856897071) (lf 891813885987192840) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12819112095) (lf 954857684640038923) (lf 12819112095) (lf 12819112095)) (node (lf 3825639465) (lf 136347495432232) (lf 3825639465) (lf 3825639465)) (node (lf 186922681647124) (lf 119854284357696) (lf 186922681647124) (lf 186922681647124)) (node (lf 140204310388927) (lf 6789194529629104635916) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 286731) (lf 3195139) (lf 7305586274501646270484) (lf 286731)) (node (lf 123705863954589) (lf 1116991672695062580) (lf 123705863954589) (lf 123705863954589)) (node (lf 1414162721943142426) (lf 1008923970718318632) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14430134423) (lf 139646433361984) (lf 14430134423) (lf 14430134423))) (node (node (lf 42333143932933) (lf 3195179) (lf 6494001593950499291158) (lf 42333143932933)) (node (lf 26940786663461) (lf 1117002666804314119) (lf 26940786663461) (lf 26940786663461)) (node (lf 15235375299) (lf 819754092523339828) (lf 15235375299) (lf 15235375299)) (node (lf 140202833862815) (lf 1117010363386036310) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 10134659219) (lf 3391829) (lf 7305649331493499338784) (lf 10134659219)) (node (lf 12819243183) (lf 8043591149838238384156) (lf 12819243183) (lf 12819243183)) (node (lf 1646791) (lf 1035927976698970166) (lf 1646791) (lf 1646791)) (node (lf 16577847527) (lf 765696601867108360) (lf 16577847527) (lf 16577847527))) (node (node (lf 102814874558611) (lf 123154362793995) (lf 7674737340853250474026) (lf 102814874558611)) (node (lf 30239992635415) (lf 1116987273641295912) (lf 30239992635415) (lf 30239992635415)) (node (lf 62128917192783) (lf 9150639005135377612858) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211025) (lf 5903624713299868942348) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 1597579) (lf 3244301) (lf 7674566191972782178324) (lf 1597579)) (node (lf 12013838499) (lf 102263910039610) (lf 12013838499) (lf 12013838499)) (node (lf 102266662387868) (lf 1117021358502264872) (lf 102266662387868) (lf 102266662387868)) (node (lf 16711868629) (lf 8486511190180933402696) (lf 16711868629) (lf 16711868629))) (node (node (lf 253969) (lf 3424565) (lf 8191183113528157863958) (lf 253969)) (node (lf 58827831877675) (lf 1144031961552699403) (lf 58827831877675) (lf 58827831877675)) (node (lf 117111747322053) (lf 98963563216948) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332689952801) (lf 1144039658134306916) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 46732801187861) (lf 3277151) (lf 7674728328156437577760) (lf 46732801187861)) (node (lf 62126769446929) (lf 9150422815860589019164) (lf 62126769446929) (lf 62126769446929)) (node (lf 129206375243971) (lf 9150548930943806783542) (lf 129206375243971) (lf 129206375243971)) (node (lf 16711999689) (lf 936836688792256520) (lf 16711999689) (lf 16711999689))) (node (node (lf 1279039888305635348) (lf 1116978478555529244) (lf 7674701319752812838968) (lf 1279039888305635348)) (node (lf 135802102669463) (lf 100059853537320) (lf 135802102669463) (lf 135802102669463)) (node (lf 114912724066449) (lf 963882476215304256) (lf 114912724066449) (lf 114912724066449)) (node (lf 1728691) (lf 6493929530858903093260) (lf 1728691) (lf 1728691)))) (node (node (node (lf 10000375941) (lf 3326231) (lf 7231952420594004721684) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 116553870213131) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866543) (lf 837764092986343468) (lf 140200551866543) (lf 140200551866543)) (node (lf 50033349713947) (lf 9150621000632472748108) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1302663) (lf 3211583) (lf 7305631313796454940698) (lf 1302663)) (node (lf 26941055131685) (lf 1117021359509012586) (lf 26941055131685) (lf 26941055131685)) (node (lf 56629748359235) (lf 8043744285419708792884) (lf 56629748359235) (lf 56629748359235)) (node (lf 15369789635) (lf 882782497342062600) (lf 15369789635) (lf 15369789635))) (node (node (lf 5838725143) (lf 3441003) (lf 8191147092427720228900) (lf 5838725143)) (node (lf 12550840499) (lf 9150485866255372320796) (lf 12550840499) (lf 12550840499)) (node (lf 114912724082829) (lf 954865381221597242) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411765419) (lf 792726996127137800) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214846491) (lf 123154362794024) (lf 8781587036667273412678) (lf 2214846491)) (node (lf 31339772813353) (lf 102262098051112) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430150867) (lf 981902372551442496) (lf 14430150867) (lf 14430150867)) (node (lf 17114783927) (lf 6272613637970259607564) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4899020805) (lf 3178785) (lf 6789095455934860443670) (lf 4899020805)) (node (lf 56628540153895) (lf 9329049664) (lf 56628540153895) (lf 56628540153895)) (node (lf 11806208975238511067168) (lf 9371846803936382615596) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 69825498701915) (lf 1053958868554301524) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 5436088337) (lf 3342663) (lf 8781415875692177211418) (lf 5436088337)) (node (lf 11879686285) (lf 1035913683047612444) (lf 11879686285) (lf 11879686285)) (node (lf 8486466154191170060422) (lf 9372062981116543303732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 125909316706469) (lf 1071938082556772360) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 2214764553) (lf 3252619) (lf 7453313359374526644262) (lf 2214764553)) (node (lf 12416622771) (lf 9150638988642703196188) (lf 12416622771) (lf 12416622771)) (node (lf 7449731147) (lf 9371864826031473524794) (lf 7449731147) (lf 7449731147)) (node (lf 69826438291503) (lf 1071957873766367240) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14966579355) (lf 1026915282100977708) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023593) (lf 963880277192015912) (lf 66524816023593) (lf 66524816023593)) (node (lf 14295916741) (lf 1035951066443415616) (lf 14295916741) (lf 14295916741)) (node (lf 140204243271870) (lf 8781442889593360089100) (lf 140204243271870) (lf 140204243271870))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 6125012668180596998164) (lf 548899)) (node (lf 123156108132508) (lf 100064618348598) (lf 123156108132508) (lf 123156108132508)) (node (lf 12550758555) (lf 1008926169741606952) (lf 12550758555) (lf 12550758555)) (node (lf 16577650887) (lf 9150503904843137646664) (lf 16577650887) (lf 16577650887))) (node (node (lf 81000834017446539126980612) (lf 3440941) (lf 7674593214670058078230) (lf 81000834017446539126980612)) (node (lf 26940786663433) (lf 963886874261880843) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734412161093) (lf 7822257255745224917044) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202699612367) (lf 9150612001129799385178) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 10403111059) (lf 3539285) (lf 7305676353091263610912) (lf 10403111059)) (node (lf 16040452267) (lf 810733702350274588) (lf 16040452267) (lf 16040452267)) (node (lf 1663051) (lf 1144014369366474806) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 891797393312530440) (lf 16577781927) (lf 16577781927))) (node (node (lf 120409073901723) (lf 810733703893778460) (lf 7305739412282139934768) (lf 120409073901723)) (node (lf 93694038668630720082395158) (lf 900818886352863272) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62128917192777) (lf 918844280247222336) (lf 62128917192777) (lf 62128917192777)) (node (lf 974947) (lf 6493920523659648335884) (lf 974947) (lf 974947)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 6789140490831622602772) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 963872583899070522) (lf 15235080355) (lf 15235080355)) (node (lf 69823350956091) (lf 6715425585324827770924) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101239497) (lf 1035937872975020104) (lf 15101239497) (lf 15101239497))) (node (node (lf 385055) (lf 3359031) (lf 7453367393773962166294) (lf 385055)) (node (lf 90068884478223274941366282) (lf 1144034160575987723) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125907571875973) (lf 7822320306140008218676) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101321377) (lf 1117021358502314090) (lf 15101321377) (lf 15101321377))) (node (node (lf 117108525670533) (lf 3375461) (lf 8781587015776552484896) (lf 117108525670533)) (node (lf 91882494649641645491159056) (lf 981870486714056732) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 129207314768067) (lf 8486511180285328752694) (lf 129207314768067) (lf 129207314768067)) (node (lf 15436906696) (lf 792723697592205320) (lf 15436906696) (lf 15436906696))) (node (node (lf 88521223397525) (lf 98965106622504) (lf 7674728341350577111096) (lf 88521223397525)) (node (lf 105015642742935) (lf 1053942375476805672) (lf 105015642742935) (lf 105015642742935)) (node (lf 8265082710607389065360) (lf 112157702848576) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147495) (lf 7674521151578461880332) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 13221666949) (lf 3522841) (lf 8191183112428646236180) (lf 13221666949)) (node (lf 125905692565637) (lf 119852807749643) (lf 125905692565637) (lf 125905692565637)) (node (lf 860289795624386718) (lf 9371783753541599313964) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1558295504352788506) (lf 8486466160781729382484) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 1695903) (lf 3408193) (lf 6789140494130157486106) (lf 1695903)) (node (lf 11068262641749675245580) (lf 136348770959472) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 56630687883331) (lf 981883682330198068) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007331) (lf 693635708220506120) (lf 15504007331) (lf 15504007331))) (node (node (lf 118209782210711) (lf 3244399) (lf 7305739405685070168100) (lf 118209782210711)) (node (lf 12282388643) (lf 8486457122796149047324) (lf 12282388643) (lf 12282388643)) (node (lf 936861435992506508) (lf 1026922976333267002) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 130857655943338) (lf 828759092217905160) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 2080595991) (lf 9060614184) (lf 2080595991) (lf 2080595991)) (node (lf 4362543159) (lf 116553870213160) (lf 4362543159) (lf 4362543159)) (node (lf 14698602707) (lf 1053959967663112256) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 7305631306099873546252) (lf 2039929) (lf 2039929)))) (node (node (node (lf 79791760605864921497911300) (lf 3227941) (lf 6493974572352735019030) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 136348770959424) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5570601027) (lf 9150539918246993887276) (lf 5570601027) (lf 5570601027)) (node (lf 52232909938767) (lf 1144030862041284692) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 14026940557) (lf 3195211) (lf 7010591495007622332442) (lf 14026940557)) (node (lf 3288719403) (lf 6641602571436743295004) (lf 3288719403) (lf 3288719403)) (node (lf 44535120453701) (lf 7896044233139708969014) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808365639) (lf 747680004065902600) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1261038684136980500) (lf 3473785) (lf 7305793449980110340134) (lf 1261038684136980500)) (node (lf 12148170901) (lf 810742494416699432) (lf 12148170901) (lf 12148170901)) (node (lf 14027448523) (lf 9371900854828492554298) (lf 14027448523) (lf 14027448523)) (node (lf 110621361574202983892762670) (lf 936856480001851400) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1318945) (lf 837768495797583924) (lf 1318945) (lf 1318945)) (node (lf 12416630964) (lf 109958679560232) (lf 12416630964) (lf 12416630964)) (node (lf 117112082825364) (lf 1144037459110920256) (lf 117112082825364) (lf 117112082825364)) (node (lf 1040505) (lf 7453313345080875483148) (lf 1040505) (lf 1040505))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 7305604288900155785236) (lf 1204357)) (node (lf 1335331) (lf 1008906381149601846) (lf 1335331) (lf 1335331)) (node (lf 102816351084699) (lf 1117012562409111592) (lf 102816351084699) (lf 102816351084699)) (node (lf 122609976631447) (lf 9150539933640156676168) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 112711552868493) (lf 3178801) (lf 6789194535126662774806) (lf 112711552868493)) (node (lf 31338833158153) (lf 1144030862041055243) (lf 31338833158153) (lf 31338833158153)) (node (lf 55531042021381) (lf 918833285130879028) (lf 55531042021381) (lf 55531042021381)) (node (lf 9371954918371161194702) (lf 9372063002007264231514) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 14161240211) (lf 3359067) (lf 7010591498306157215776) (lf 14161240211)) (node (lf 1450033) (lf 7822239228152575868956) (lf 1450033) (lf 1450033)) (node (lf 58829979639883) (lf 9371846809433940754486) (lf 58829979639883) (lf 58829979639883)) (node (lf 127008828350631) (lf 738678302235164680) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 8043618172539944263818) (lf 900805696709787676) (lf 8781478938181588418608) (lf 8043618172539944263818)) (node (lf 93696104730989123407757334) (lf 981883680853491752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 101553310987325458780586000) (lf 1008916274136809536) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 7305577262904345001996) (lf 811059) (lf 811059)))) (node (node (node (lf 2483101701) (lf 3293455) (lf 7305658332095684329492) (lf 2483101701)) (node (lf 1351717) (lf 1053944576715079738) (lf 1351717) (lf 1351717)) (node (lf 69823216705591) (lf 810742498443296812) (lf 69823216705591) (lf 69823216705591)) (node (lf 123159665344712) (lf 9371999941716876279880) (lf 123159665344712) (lf 123159665344712))) (node (node (lf 1187979) (lf 3522871) (lf 8191246163922941165590) (lf 1187979)) (node (lf 129205167038635) (lf 123152819290123) (lf 129205167038635) (lf 129205167038635)) (node (lf 125908377182341) (lf 9371846808334429126708) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 675616911396012040) (lf 1859683) (lf 1859683))) (node (node (lf 954848892909928580) (lf 3506533) (lf 6789167521225479897124) (lf 954848892909928580)) (node (lf 97318457409680) (lf 1053928081825726492) (lf 97318457409680) (lf 97318457409680)) (node (lf 8634058124478159274122) (lf 9150611981338590085174) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 936838887815544840) (lf 1925227) (lf 1925227))) (node (node (lf 10537361557) (lf 9060220968) (lf 7674737348549831868472) (lf 10537361557)) (node (lf 7010591510958326464662) (lf 102258876825640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008921229187940496) (lf 981901273039798336) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986798647) (lf 6789095450437302304780) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 73735) (lf 3277083) (lf 7674728321559367811092) (lf 73735)) (node (lf 1026915284114751620) (lf 123154631229504) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1144019320927797406) (lf 1008900880973955116) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 120410684874907) (lf 9150566961834990714964) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1140957193) (lf 3195205) (lf 7453232287984164061210) (lf 1140957193)) (node (lf 1351106279510409228) (lf 810733698323644444) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 98531217821735768226848774) (lf 9150593965840568942644) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876069) (lf 792714901499052040) (lf 1876069) (lf 1876069))) (node (node (lf 963870386419851398) (lf 3342703) (lf 7674728330355460833316) (lf 963870386419851398)) (node (lf 6863008549520194945170) (lf 8265123215508996046876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114362968211596) (lf 1116994970222854202) (lf 114362968211596) (lf 114362968211596)) (node (lf 62129856929895) (lf 999895880608120840) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6375596055) (lf 94562295316491) (lf 6375596055) (lf 6375596055)) (node (lf 8120639543) (lf 125351036977192) (lf 8120639543) (lf 8120639543)) (node (lf 14698569875) (lf 1008926169741606976) (lf 14698569875) (lf 14698569875)) (node (lf 2089087) (lf 6789149493632830849036) (lf 2089087) (lf 2089087)))) (node (node (node (lf 352267) (lf 3260711) (lf 7305631311597431685142) (lf 352267)) (node (lf 127005338427555) (lf 963880280480464968) (lf 127005338427555) (lf 127005338427555)) (node (lf 13356277955) (lf 8412724198492798189612) (lf 13356277955) (lf 13356277955)) (node (lf 105785658228184424664121374) (lf 8412724221582542372950) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 936845490254913676) (lf 3490125) (lf 7674674281662374150170) (lf 936845490254913676)) (node (lf 3154468903) (lf 8264916049926136627228) (lf 3154468903) (lf 3154468903)) (node (lf 1477224663142154308) (lf 837769593765707830) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 61029808136231) (lf 855766396733407240) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269787) (lf 3219847) (lf 6789194546121779052586) (lf 1269787)) (node (lf 101716973625493) (lf 900814488306286632) (lf 101716973625493) (lf 101716973625493)) (node (lf 13893198023) (lf 981886980865081402) (lf 13893198023) (lf 13893198023)) (node (lf 140203773485231) (lf 936857579513495560) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2214830097) (lf 954862086109429812) (lf 2214830097) (lf 2214830097)) (node (lf 16644513974) (lf 1026932871938015272) (lf 16644513974) (lf 16644513974)) (node (lf 65427317907527) (lf 1144039658134208576) (lf 65427317907527) (lf 65427317907527)) (node (lf 991345) (lf 8781587004781436207116) (lf 991345) (lf 991345)))))) (node (node (node (node (node (lf 548869) (lf 794689) (lf 6789077440436839301140) (lf 548869)) (node (lf 6509830161) (lf 1008905281637974068) (lf 6509830161) (lf 6509830161)) (node (lf 32439015923739) (lf 116555749425192) (lf 32439015923739) (lf 32439015923739)) (node (lf 12618104419007622332438) (lf 1117021358502264896) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 1663115) (lf 3457321) (lf 6789140491931134230550) (lf 1663115)) (node (lf 1035927981061849222) (lf 109960223391816) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14161600707) (lf 1035922479812231212) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195679) (lf 9150611998930776129622) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1812127763) (lf 3293521) (lf 6125057710773940551712) (lf 1812127763)) (node (lf 7449600047) (lf 6862999529118679597084) (lf 7449600047) (lf 7449600047)) (node (lf 13490512069) (lf 963870381587300406) (lf 13490512069) (lf 13490512069)) (node (lf 16040911075) (lf 999881586956746760) (lf 16040911075) (lf 16040911075))) (node (node (lf 85232590957989897477251082) (lf 109960223064075) (lf 7231952432688632627242) (lf 85232590957989897477251082)) (node (lf 31339772698647) (lf 1035922479140667432) (lf 31339772698647) (lf 31339772698647)) (node (lf 16040845519) (lf 9150611983537613340730) (lf 16040845519) (lf 16040845519)) (node (lf 1076488969238724782) (lf 1071971067906097160) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 1597575) (lf 3326217) (lf 7010483405318030360596) (lf 1597575)) (node (lf 6644097059) (lf 1144014369970962486) (lf 6644097059) (lf 6644097059)) (node (lf 1482925) (lf 1117018059967332392) (lf 1482925) (lf 1482925)) (node (lf 9076798001593970114710) (lf 981894677446475848) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 7527046280383705464964) (lf 3326257) (lf 7231952421693516349462) (lf 7527046280383705464964)) (node (lf 1400875) (lf 117656804786262) (lf 1400875) (lf 1400875)) (node (lf 117111747289283) (lf 1026919677798383668) (lf 117111747289283) (lf 117111747289283)) (node (lf 9371950412022486253726) (lf 1117015860944175200) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 5704491029) (lf 3162463) (lf 8191183119025716002848) (lf 5704491029)) (node (lf 62125695672361) (lf 7822257242551085383708) (lf 62125695672361) (lf 62125695672361)) (node (lf 113813212455107) (lf 9150539923744552026166) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870067985174806694) (lf 882793492458504200) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 18143888236557) (lf 1008892087498440732) (lf 8781587024572645507120) (lf 18143888236557)) (node (lf 105015777091735) (lf 1116991671687872552) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085573325) (lf 1117002666804314176) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 5903633720499123699724) (lf 2023603) (lf 2023603)))) (node (node (node (lf 2483200005) (lf 3227927) (lf 7305703368091958116372) (lf 2483200005)) (node (lf 55528894275589) (lf 109960491499584) (lf 55528894275589) (lf 55528894275589)) (node (lf 105015911309487) (lf 8412535047308448284716) (lf 105015911309487) (lf 105015911309487)) (node (lf 1794139) (lf 9150539935839179931724) (lf 1794139) (lf 1794139))) (node (node (lf 1302667) (lf 3506491) (lf 6789122479731647971354) (lf 1302667)) (node (lf 8633913990596238000266) (lf 126452897808486) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412670172896167501956) (lf 954862084565925940) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913024035) (lf 765688905285599240) (lf 6913024035) (lf 6913024035))) (node (node (lf 1237015) (lf 3539303) (lf 7231916400593078714404) (lf 1237015)) (node (lf 3959857203) (lf 8043681221830785957916) (lf 3959857203) (lf 3959857203)) (node (lf 44535388872717) (lf 9372062982216054931510) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545428901930) (lf 891803990382395400) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10537312397) (lf 116553870016523) (lf 8191246189211708604484) (lf 10537312397)) (node (lf 9076653868811560468630) (lf 1008908577555300392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839151171) (lf 116555749425216) (lf 5839151171) (lf 5839151171)) (node (lf 16712130743) (lf 8781343810401557757964) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1368199) (lf 3440925) (lf 8191291198819703324692) (lf 1368199)) (node (lf 30239321546787) (lf 128652189450304) (lf 30239321546787) (lf 30239321546787)) (node (lf 4362592305) (lf 1116987273641459756) (lf 4362592305) (lf 4362592305)) (node (lf 999919527894007962) (lf 8634112170965712289876) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 3288473609) (lf 3227975) (lf 7453250302382673575962) (lf 3288473609)) (node (lf 95119232770189) (lf 963856087935942684) (lf 95119232770189) (lf 95119232770189)) (node (lf 127008023044291) (lf 1053941276368257076) (lf 127008023044291) (lf 127008023044291)) (node (lf 195719848296484) (lf 909808493555515400) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 2214780937) (lf 3424627) (lf 7010591501604692099110) (lf 2214780937)) (node (lf 11363446580124630417428) (lf 1008892085954936860) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 7449747535) (lf 9150485882748046737466) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574767) (lf 909828284765110280) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14966595743) (lf 963864887317676076) (lf 14966595743) (lf 14966595743)) (node (lf 66524279119913) (lf 139646432968744) (lf 66524279119913) (lf 66524279119913)) (node (lf 1531270608053633044) (lf 1117012562409111616) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204310257855) (lf 7010555458514021908492) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 548875) (lf 3227907) (lf 7674521155976508391444) (lf 548875)) (node (lf 123705863938193) (lf 1116991672963498036) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819325107) (lf 1026938369496236072) (lf 12819325107) (lf 12819325107)) (node (lf 14967038151) (lf 1144050653250650176) (lf 14967038151) (lf 14967038151))) (node (node (lf 42334217805837) (lf 3244331) (lf 6789149499130388987926) (lf 42334217805837)) (node (lf 31338833174565) (lf 1144024265844047944) (lf 31338833174565) (lf 31338833174565)) (node (lf 8338874188302428700867) (lf 7822239241346715402292) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099727) (lf 8412724223781565628506) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 10403094675) (lf 3424597) (lf 6789149504627947126816) (lf 10403094675)) (node (lf 16040468655) (lf 8264952078723155656732) (lf 16040468655) (lf 16040468655)) (node (lf 14027399365) (lf 1053942375476887606) (lf 14027399365) (lf 14027399365)) (node (lf 16040911047) (lf 792718200033984520) (lf 16040911047) (lf 16040911047))) (node (node (lf 120407060603027) (lf 126452897726475) (lf 8781587021274110623786) (lf 120407060603027)) (node (lf 34638307581975) (lf 1144008871808172072) (lf 34638307581975) (lf 34638307581975)) (node (lf 53331750395977) (lf 1116994970223247418) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 6051198665889813790732) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1335443) (lf 3260685) (lf 8191075026037589147668) (lf 1335443)) (node (lf 15235063971) (lf 900822189384204346) (lf 15235063971) (lf 15235063971)) (node (lf 1564735) (lf 136347495825448) (lf 1564735) (lf 1564735)) (node (lf 15101255881) (lf 1008916275210747976) (lf 15101255881) (lf 15101255881))) (node (node (lf 647185) (lf 3473717) (lf 8781478923887937257494) (lf 647185)) (node (lf 58827831894059) (lf 1008926169741606923) (lf 58827831894059) (lf 58827831894059)) (node (lf 125907840344261) (lf 1116991671687970868) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338081) (lf 9150639029324633423974) (lf 6510338081) (lf 6510338081))) (node (node (lf 83418980840616371454885892) (lf 3318163) (lf 8191237162221244547104) (lf 83418980840616371454885892)) (node (lf 91880723694654925561987088) (lf 900805692213428252) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 129207314784459) (lf 9371909859828724056118) (lf 129207314784459) (lf 129207314784459)) (node (lf 16711983305) (lf 999887084514967560) (lf 16711983305) (lf 16711983305))) (node (node (lf 1279039888305635340) (lf 1116978478823964700) (lf 8781505964177399201848) (lf 1279039888305635340)) (node (lf 105015642841255) (lf 981884780365135912) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085556881) (lf 981896874993221696) (lf 123709085556881) (lf 123709085556881)) (node (lf 135255098540210) (lf 7231799293808627335180) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 11074117765) (lf 3408153) (lf 7305739396888977145876) (lf 11074117765)) (node (lf 125905692565667) (lf 117656804573248) (lf 125905692565667) (lf 125905692565667)) (node (lf 140200551866527) (lf 7379535393577343860780) (lf 140200551866527) (lf 140200551866527)) (node (lf 1558297154224275530) (lf 9150639015030982262860) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 1433735) (lf 3277119) (lf 7453205266386399789082) (lf 1433735)) (node (lf 26941055131661) (lf 136347495825415) (lf 26941055131661) (lf 26941055131661)) (node (lf 47834058006599) (lf 9150548929844295155764) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369789603) (lf 909804095508938760) (lf 15369789603) (lf 15369789603))) (node (node (lf 5838921751) (lf 3457387) (lf 8781442902787499622436) (lf 5838921751)) (node (lf 12148170915) (lf 9371846795140289593372) (lf 12148170915) (lf 12148170915)) (node (lf 112713566560397) (lf 963872580610555962) (lf 112713566560397) (lf 112713566560397)) (node (lf 129207851638955) (lf 828755793682972680) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 2214846487) (lf 125353654517800) (lf 2214846487) (lf 2214846487)) (node (lf 3825655861) (lf 1116994970222805032) (lf 3825655861) (lf 3825655861)) (node (lf 14698586323) (lf 1008923970718318656) (lf 14698586323) (lf 14698586323)) (node (lf 16577781975) (lf 6789122472035066576908) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2751602697) (lf 3277089) (lf 7231817313704694988822) (lf 2751602697)) (node (lf 56628540137507) (lf 136347495432199) (lf 56628540137507) (lf 56628540137507)) (node (lf 1597507) (lf 9150503889449974857772) (lf 1597507) (lf 1597507)) (node (lf 69825498701911) (lf 9150639019429028773972) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 5436219409) (lf 3408201) (lf 6789194537325686030362) (lf 5436219409)) (node (lf 11611185293) (lf 85769423487004) (lf 11611185293) (lf 11611185293)) (node (lf 8486466157489772093574) (lf 7379535399074901999670) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15369543845) (lf 693636807732150280) (lf 15369543845) (lf 15369543845))) (node (node (lf 3825475605) (lf 3375481) (lf 7674674288259443916838) (lf 3825475605)) (node (lf 101716973740197) (lf 1116978477548830748) (lf 101716973740197) (lf 101716973740197)) (node (lf 6375989319) (lf 8265096210403906191418) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 891817184522125320) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12819095703) (lf 94565516541963) (lf 12819095703) (lf 12819095703)) (node (lf 8120705081) (lf 981894675969933352) (lf 8120705081) (lf 8120705081)) (node (lf 14295916693) (lf 1053965465221333056) (lf 14295916693) (lf 14295916693)) (node (lf 140204243140798) (lf 7010591487311040937996) (lf 140204243140798) (lf 140204243140798))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 6789095454835348815892) (lf 77978150488493595035746308)) (node (lf 1008894837821505680) (lf 900819990092513334) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 105015911276715) (lf 1026940568519524392) (lf 105015911276715) (lf 105015911276715)) (node (lf 14430036119) (lf 9371864833728054919240) (lf 14430036119) (lf 14430036119))) (node (node (lf 86321394720901) (lf 3457325) (lf 8781397859094644441110) (lf 86321394720901)) (node (lf 31338833174537) (lf 981901273039798283) (lf 31338833174537) (lf 31338833174537)) (node (lf 55530505183301) (lf 837768494254080052) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202699612319) (lf 9150639022727563657306) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 12013723795) (lf 3359063) (lf 6789194540624220913696) (lf 12013723795)) (node (lf 12819226791) (lf 9150395794262824747036) (lf 12819226791) (lf 12819226791)) (node (lf 50033081294923) (lf 8486403093894271664182) (lf 50033081294923) (lf 50033081294923)) (node (lf 15503777959) (lf 909811792090447880) (lf 15503777959) (lf 15503777959))) (node (node (lf 120409073868947) (lf 810733698323546123) (lf 7453313364872084783152) (lf 120409073868947)) (node (lf 93696104730989123407855654) (lf 918833285130780712) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750363153) (lf 954873077803057216) (lf 53331750363153) (lf 53331750363153)) (node (lf 974931) (lf 6789068428839538032652) (lf 974931) (lf 974931)))) (node (node (node (lf 1089541) (lf 3211535) (lf 7305649324896429572116) (lf 1089541)) (node (lf 12013887651) (lf 981886982408585274) (lf 12013887651) (lf 12013887651)) (node (lf 69823350956087) (lf 810742495222071340) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711950549) (lf 9371981927318366765128) (lf 16711950549) (lf 16711950549))) (node (node (lf 647199) (lf 3408183) (lf 7674728322658879438870) (lf 647199)) (node (lf 90068884532267569981440010) (lf 1026943869403299936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 125908377247941) (lf 8486403092794760036404) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025113761) (lf 9372063010803357253738) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 117110136348821) (lf 3391845) (lf 6494001601647080685604) (lf 117110136348821)) (node (lf 97318457409680) (lf 1008892084880932892) (lf 97318457409680) (lf 97318457409680)) (node (lf 8043708269824413548682) (lf 1008906379606097974) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136354878750920) (lf 828752495148040200) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 88521223397517) (lf 98965375057960) (lf 8191237175415384080440) (lf 88521223397517)) (node (lf 135802505322663) (lf 100063074762792) (lf 135802505322663) (lf 135802505322663)) (node (lf 941365585509941392) (lf 1117004865827602496) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147479) (lf 6051225687487578062860) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 13221798021) (lf 3162395) (lf 8781478922788425629716) (lf 13221798021)) (node (lf 125906229436549) (lf 119856096297024) (lf 125906229436549) (lf 125906229436549)) (node (lf 1144019321196298414) (lf 900814488306450476) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 122610245066955) (lf 9150548947436481200212) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1695919) (lf 3440961) (lf 7453223280784909303834) (lf 1695919)) (node (lf 1351106279510458404) (lf 139647037456496) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 98530627489893313900199942) (lf 9150566944242804670516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772442819) (lf 720657306387382280) (lf 15772442819) (lf 15772442819))) (node (node (lf 819742003734659206) (lf 3260783) (lf 7674674287159932289060) (lf 819742003734659206)) (node (lf 12282388627) (lf 954848890426392604) (lf 12282388627) (lf 12282388627)) (node (lf 936861435992506508) (lf 1035930175722225722) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 129207784521898) (lf 882802288551657480) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 4228112411) (lf 136348502523944) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023607) (lf 117653516058664) (lf 66524816023607) (lf 66524816023607)) (node (lf 14430134467) (lf 117655261069376) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161144) (lf 6789140486433576091660) (lf 206716307161144) (lf 206716307161144)))) (node (node (node (lf 1138699) (lf 3162407) (lf 6789122477532624715798) (lf 1138699)) (node (lf 88859811120685952419553286) (lf 139647037456448) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5033746499) (lf 963864885774172204) (lf 5033746499) (lf 5033746499)) (node (lf 69825364451415) (lf 9372062998708729348180) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 11879587985) (lf 3244363) (lf 7231952423892539605018) (lf 11879587985)) (node (lf 3288719399) (lf 774704902110019612) (lf 3288719399) (lf 3288719399)) (node (lf 40136939708425) (lf 8264979114614571089974) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808365607) (lf 765694402843820040) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1261038683465875464) (lf 3506553) (lf 7674728331454972461094) (lf 1261038683465875464)) (node (lf 99517816152213) (lf 819749693805658152) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027448519) (lf 8043744288718243676218) (lf 14027448519) (lf 14027448519)) (node (lf 140203773485287) (lf 999906875724562440) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 2214846493) (lf 98965106720820) (lf 2214846493) (lf 2214846493)) (node (lf 136351858475188) (lf 1117002666804314152) (lf 136351858475188) (lf 136351858475188)) (node (lf 1761367) (lf 1053967664244621376) (lf 1761367) (lf 1761367)) (node (lf 1040497) (lf 7674674273965792755724) (lf 1040497) (lf 1040497))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 6051252713483388846100) (lf 1335429)) (node (lf 2617548835) (lf 1008906378532012043) (lf 2617548835) (lf 2617548835)) (node (lf 855786745484361882) (lf 1026943867054456872) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 118211661586583) (lf 9371900862525073948744) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 112710479093893) (lf 3211569) (lf 7231916392896497319958) (lf 112710479093893)) (node (lf 31339370061833) (lf 981902375571374166) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926090784102505085681668) (lf 954862082686713908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8265145767599913156766) (lf 1026943867859796064) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 7748434236364146507923) (lf 3391835) (lf 7231952427191074488352) (lf 7748434236364146507923)) (node (lf 26941189365801) (lf 819740901605031964) (lf 26941189365801) (lf 26941189365801)) (node (lf 99739700883462732043010058) (lf 8265060179407863906358) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941383) (lf 747685501624123400) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 8043618171440365453450) (lf 954848891969896476) (lf 7305793455477668479024) (lf 8043618171440365453450)) (node (lf 105015777091763) (lf 1008905279020367912) (lf 105015777091763) (lf 105015777091763)) (node (lf 101553901283135817486237712) (lf 1026930672914726976) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 7453151215494289850380) (lf 679987) (lf 679987)))) (node (node (node (lf 4630585349) (lf 3326223) (lf 7674593213570546450452) (lf 4630585349)) (node (lf 29140078370853) (lf 1116994971229945914) (lf 29140078370853) (lf 29140078370853)) (node (lf 96111964126363120197550110) (lf 9150395803058917769260) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136354475983060) (lf 1117002666804641864) (lf 136354475983060) (lf 136354475983060))) (node (node (lf 1187975) (lf 3359035) (lf 7674755344256643710998) (lf 1187975)) (node (lf 129205167022243) (lf 1117015861950873696) (lf 129205167022243) (lf 129205167022243)) (node (lf 8412670172896167502018) (lf 918833287546896436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913040483) (lf 693631310173929480) (lf 6913040483) (lf 6913040483))) (node (node (lf 954862087519248530) (lf 3539301) (lf 7010528450110397169700) (lf 954862087519248530)) (node (lf 11879694480) (lf 85769423683612) (lf 11879694480) (lf 11879694480)) (node (lf 1679437) (lf 9371972910223507357750) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 999889283538255880) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10537361549) (lf 4295294987) (lf 8191246182614638837816) (lf 10537361549)) (node (lf 9076653869361651925158) (lf 900822184887795752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728595) (lf 1008922871206674496) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 7010456379322219577356) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 188423) (lf 3293467) (lf 7453376399873705295892) (lf 188423)) (node (lf 1026919682161262724) (lf 125353386082368) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 9371806279240076607646) (lf 1026915279751872556) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122060489244874) (lf 1008922872280514644) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 2214731789) (lf 3227973) (lf 6494019610548032061466) (lf 2214731789)) (node (lf 97318390292645) (lf 837755296490520604) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821735768159698950) (lf 1026919678603984948) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 195719848542276) (lf 828743699054886920) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 7896026205551422750854) (lf 3457393) (lf 6789167522324991524902) (lf 7896026205551422750854)) (node (lf 1482805) (lf 981870488190664732) (lf 1482805) (lf 1482805)) (node (lf 1695823) (lf 1144016568389730362) (lf 1695823) (lf 1695823)) (node (lf 69826572574827) (lf 1071953475719790600) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 6375858207) (lf 94567328645164) (lf 6375858207) (lf 6375858207)) (node (lf 35737953542185) (lf 126450682822696) (lf 35737953542185) (lf 35737953542185)) (node (lf 8043744303020015894674) (lf 1026940568519524416) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523604031) (lf 6789167508031340363788) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 614411) (lf 3309863) (lf 7674566193072293806102) (lf 614411)) (node (lf 127005875298467) (lf 981894679258415176) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624713411) (lf 1008900882047959084) (lf 13624713411) (lf 13624713411)) (node (lf 105785658228184424395685918) (lf 8486511197877514797142) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1204243) (lf 3178833) (lf 8191183115727181119514) (lf 1204243)) (node (lf 4228243499) (lf 8412490002516081475612) (lf 4228243499) (lf 4228243499)) (node (lf 1477220814650114056) (lf 9150422830154240180278) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 65427854647335) (lf 882787994900283400) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 50031738724379) (lf 3416479) (lf 7010555475006696325162) (lf 50031738724379)) (node (lf 12148056213) (lf 954857684640038952) (lf 12148056213) (lf 12148056213)) (node (lf 14966972619) (lf 9150566947541339553850) (lf 14966972619) (lf 14966972619)) (node (lf 140203773452495) (lf 999907975236206600) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 4362346525) (lf 954862082686615563) (lf 4362346525) (lf 4362346525)) (node (lf 16644513972) (lf 112157702848552) (lf 16644513972) (lf 16644513972)) (node (lf 52232641372183) (lf 126451354222656) (lf 52232641372183) (lf 52232641372183)) (node (lf 991329) (lf 5903633724897170210836) (lf 991329) (lf 991329)))))) (node (node (node (node (node (lf 548871) (lf 3162371) (lf 7010438369321756573716) (lf 548871)) (node (lf 6510092321) (lf 1026919680415924276) (lf 6510092321) (lf 6510092321)) (node (lf 1414164371814629418) (lf 1117009263874179112) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967038163) (lf 1144042956669141056) (lf 14967038163) (lf 14967038163))) (node (node (lf 1155085) (lf 3522857) (lf 7305649325995941199894) (lf 1155085)) (node (lf 1035927981531652230) (lf 109958679560203) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15235342531) (lf 1116987273641852972) (lf 15235342531) (lf 15235342531)) (node (lf 140202833862871) (lf 9371972927815693402198) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 3422740499) (lf 3342673) (lf 6493992592248802672672) (lf 3422740499)) (node (lf 11879702699) (lf 810733699129049116) (lf 11879702699) (lf 11879702699)) (node (lf 14027399367) (lf 1008906378532094006) (lf 14027399367) (lf 14027399367)) (node (lf 15504007367) (lf 1071939182068416520) (lf 15504007367) (lf 15504007367))) (node (node (lf 85232590957989897410068490) (lf 112159246352395) (lf 7305739408983605051434) (lf 85232590957989897410068490)) (node (lf 34638307680295) (lf 1053936877918584872) (lf 34638307680295) (lf 34638307680295)) (node (lf 1712209) (lf 9371972912422530613306) (lf 1712209) (lf 1712209)) (node (lf 1144045712428351662) (lf 5534689831825006821388) (lf 1144045712428351662) (lf 1144045712428351662)))) (node (node (node (lf 1204363) (lf 3178765) (lf 7231844334202947633172) (lf 1204363)) (node (lf 11208532131) (lf 102263641604154) (lf 11208532131) (lf 11208532131)) (node (lf 1482909) (lf 1144039658134208552) (lf 1482909) (lf 1482909)) (node (lf 15101255893) (lf 9150566955237920948296) (lf 15101255893) (lf 15101255893))) (node (node (lf 7527046286980976582794) (lf 3375413) (lf 7305739397988488773654) (lf 7527046286980976582794)) (node (lf 32438747504683) (lf 1117010364392734806) (lf 32438747504683) (lf 32438747504683)) (node (lf 125907840311491) (lf 1035926877187342388) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 1144037459111051360) (lf 1843297) (lf 1843297))) (node (node (lf 3556941829) (lf 3211615) (lf 8781478929385495396384) (lf 3556941829)) (node (lf 62126769446957) (lf 8264979100320919928860) (lf 62126769446957) (lf 62126769446957)) (node (lf 120410416455883) (lf 9371900852629469298742) (lf 120410416455883) (lf 120410416455883)) (node (lf 16711999717) (lf 891800691847462920) (lf 16711999717) (lf 16711999717))) (node (node (lf 15944730714125) (lf 1008892084880637963) (lf 7231979461982978293816) (lf 15944730714125)) (node (lf 101717107859607) (lf 1144013269854748712) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085573321) (lf 1144024264971190336) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 6051207673089068548108) (lf 1859795) (lf 1859795)))) (node (node (node (lf 4630683653) (lf 3277079) (lf 7674638249566820237332) (lf 4630683653)) (node (lf 88253503491431971867082756) (lf 112159514787904) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911309471) (lf 9150404810258172526636) (lf 105015911309471) (lf 105015911309471)) (node (lf 52232909905947) (lf 8486511192379956658252) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 1433739) (lf 3522875) (lf 7010483408616565243930) (lf 1433739)) (node (lf 8633913991695749628042) (lf 126451354222603) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1630279) (lf 9150539922645040398388) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 792710503452475400) (lf 15504023779) (lf 15504023779))) (node (node (lf 3691175955) (lf 3359083) (lf 7305703376888051138596) (lf 3691175955)) (node (lf 3959873587) (lf 8265042150715703230492) (lf 3959873587) (lf 3959873587)) (node (lf 1495239061920104516) (lf 900822184887844922) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411962059) (lf 936839987327189000) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 720662262378037388) (lf 117656804573224) (lf 8191291225207982391364) (lf 720662262378037388)) (node (lf 1515577) (lf 1026922976333217832) (lf 1515577) (lf 1515577)) (node (lf 6107586627) (lf 1117009263874179136) (lf 6107586627) (lf 6107586627)) (node (lf 17114783975) (lf 6051252709085342334988) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1630343) (lf 3490077) (lf 5903651740395191353366) (lf 1630343)) (node (lf 56627600613411) (lf 9060614208) (lf 56627600613411) (lf 56627600613411)) (node (lf 4362592289) (lf 1144008871808335916) (lf 4362592289) (lf 4362592289)) (node (lf 1826911) (lf 1035944470044786772) (lf 1826911) (lf 1826911))) (node (node (lf 5435957257) (lf 3260743) (lf 7674611231267590848538) (lf 5435957257)) (node (lf 11611234445) (lf 1008892084880736284) (lf 11611234445) (lf 11611234445)) (node (lf 7896134315035445444742) (lf 1116991671688364084) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369789637) (lf 936830091722391560) (lf 15369789637) (lf 15369789637))) (node (node (lf 3825475607) (lf 3506547) (lf 7231952430489609371686) (lf 3825475607)) (node (lf 1387137825643986964) (lf 9150593952646429409308) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5302214727) (lf 9371846811632964010042) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 936849882931986440) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10671579287) (lf 1008900883591462956) (lf 10671579287) (lf 10671579287)) (node (lf 8120639541) (lf 918844280247222312) (lf 8120639541) (lf 8120639541)) (node (lf 1531270608053633044) (lf 1144034160575987776) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140203773386943) (lf 7453277316283856453644) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 286739) (lf 3293443) (lf 8191029990041315360788) (lf 286739)) (node (lf 88521290514576) (lf 1144013270459334708) (lf 88521290514576) (lf 88521290514576)) (node (lf 12819325099) (lf 117655261069352) (lf 12819325099) (lf 12819325099)) (node (lf 16577716439) (lf 7822338331533634011208) (lf 16577716439) (lf 16577716439))) (node (node (lf 80999653353768227677749252) (lf 3260715) (lf 7231871356900223533078) (lf 80999653353768227677749252)) (node (lf 22542605918217) (lf 963882479503720524) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 8412535051706494795828) (lf 1613893) (lf 1613893)) (node (lf 140202699612375) (lf 1008926170815397978) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 12013707411) (lf 3473749) (lf 7305658338692754096160) (lf 12013707411)) (node (lf 11745452199) (lf 8412526031313100505116) (lf 11745452199) (lf 11745452199)) (node (lf 1646789) (lf 100063074844726) (lf 1646789) (lf 1646789)) (node (lf 16040911015) (lf 828746997589819400) (lf 16040911015) (lf 16040911015))) (node (node (lf 120409073885339) (lf 136348502523915) (lf 7010591507102250238000) (lf 120409073885339)) (node (lf 65425170161703) (lf 819754091852234792) (lf 65425170161703) (lf 65425170161703)) (node (lf 62127843418185) (lf 1144016568390123578) (lf 62127843418185) (lf 62127843418185)) (node (lf 7583965233) (lf 6124985642184786214924) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1597587) (lf 3293453) (lf 6272631656766815633428) (lf 1597587)) (node (lf 11476983971) (lf 954865384644313146) (lf 11476983971) (lf 11476983971)) (node (lf 35738356244535) (lf 139646433361960) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711950551) (lf 1026930673720262728) (lf 16711950551) (lf 16711950551))) (node (node (lf 385035) (lf 3506485) (lf 7305766419586253045782) (lf 385035)) (node (lf 58827831861283) (lf 1117012563415990362) (lf 58827831861283) (lf 58827831861283)) (node (lf 112713432342661) (lf 1144013269854847028) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510223393) (lf 1117019159479058534) (lf 6510223393) (lf 6510223393))) (node (node (lf 117108525670547) (lf 3342687) (lf 7674737335355692335136) (lf 117108525670547)) (node (lf 91882494582086001678942224) (lf 954848888547180572) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 120410416439491) (lf 981884781841825846) (lf 120410416439491) (lf 120410416439491)) (node (lf 136354878750920) (lf 747687700647411720) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1279038238836817932) (lf 1144000076319801372) (lf 7305793459875714990136) (lf 1279038238836817932)) (node (lf 105015642841239) (lf 1008906378532012072) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085524113) (lf 1008918473160097856) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 7305586270103599759372) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221601413) (lf 3473689) (lf 7453313349478921994260) (lf 13221601413)) (node (lf 125906229436579) (lf 117653516058635) (lf 125906229436579) (lf 125906229436579)) (node (lf 140200551833775) (lf 837764096207568940) (lf 140200551833775) (lf 140200551833775)) (node (lf 1558297154224275482) (lf 1117004865827897420) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 1695879) (lf 3309887) (lf 6272631660065350516762) (lf 1695879)) (node (lf 24741897609229) (lf 136348502524016) (lf 24741897609229) (lf 24741897609229)) (node (lf 56630151028807) (lf 9371909858729212428340) (lf 56630151028807) (lf 56630151028807)) (node (lf 15772475619) (lf 936825693675814920) (lf 15772475619) (lf 15772475619))) (node (node (lf 84023517546408279781031942) (lf 3539307) (lf 7010591500505180471332) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 8412634117704157593628) (lf 12148170899) (lf 12148170899)) (node (lf 114912724033677) (lf 981886979388473402) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857656139978) (lf 891806189405683720) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 4228128799) (lf 126453166161960) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136309) (lf 109955995140136) (lf 66524279136309) (lf 66524279136309)) (node (lf 14295916739) (lf 1026938369496236096) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 7010483400919983849484) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4899086345) (lf 3178789) (lf 6051252714582900473878) (lf 4899086345)) (node (lf 88858040197222780681601030) (lf 136348502523968) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4765294659) (lf 8412670155297269645356) (lf 4765294659) (lf 4765294659)) (node (lf 53332690001951) (lf 9371999948313946046548) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 10805715085) (lf 3457353) (lf 7231916395095520575514) (lf 10805715085)) (node (lf 792728653582860428) (lf 1116978477548240924) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8486466157489704943750) (lf 7527109351664846848054) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 125909249589412) (lf 720658405899026440) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 3825377289) (lf 3408249) (lf 8191183122324250886182) (lf 3825377289)) (node (lf 101716973740181) (lf 1144000075715706908) (lf 101716973740181) (lf 101716973740181)) (node (lf 7449731143) (lf 954865383100809274) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332567638062) (lf 891820483057057800) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14966579351) (lf 1116987273641295879) (lf 14966579351) (lf 14966579351)) (node (lf 8120639529) (lf 1026930672914726952) (lf 8120639529) (lf 8120639529)) (node (lf 117112149942421) (lf 123152819290176) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203706269886) (lf 7231952416195958210572) (lf 140203706269886) (lf 140203706269886))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 7010456383720266088468) (lf 1106053)) (node (lf 123156108132496) (lf 963870384875814966) (lf 123156108132496) (lf 123156108132496)) (node (lf 105015911276699) (lf 1053962166686400552) (lf 105015911276699) (lf 105015911276699)) (node (lf 16577650839) (lf 8486457146985404858440) (lf 16577650839) (lf 16577650839))) (node (node (lf 95118293082253) (lf 3506477) (lf 6494019608349008805910) (lf 95118293082253)) (node (lf 31339370061861) (lf 116557561593940) (lf 31339370061861) (lf 31339370061861)) (node (lf 55531042054213) (lf 9150422829054728552500) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202699579599) (lf 1117012562409291866) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 14161207443) (lf 3408215) (lf 7231916398394055458848) (lf 14161207443)) (node (lf 16040452263) (lf 9371756723147742019612) (lf 16040452263) (lf 16040452263)) (node (lf 50032947060803) (lf 900819988549009462) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407143526599) (lf 936833390257324040) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 6862900449933387776138) (lf 85766202163211) (lf 7674674293757002055728) (lf 6862900449933387776138)) (node (lf 93696104730989123407855638) (lf 954862082686615592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62127843385361) (lf 963880277192015936) (lf 62127843385361) (lf 62127843385361)) (node (lf 974899) (lf 7010429357724455305228) (lf 974899) (lf 974899)))) (node (node (node (lf 872488965) (lf 3244303) (lf 7674584206371291693076) (lf 872488965)) (node (lf 15235113123) (lf 981886979388424203) (lf 15235113123) (lf 15235113123)) (node (lf 34638576148527) (lf 7822230229749414133804) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711852233) (lf 1053952271484534856) (lf 16711852233) (lf 16711852233))) (node (node (lf 647215) (lf 3424567) (lf 8191237156723686408214) (lf 647215)) (node (lf 129204361732267) (lf 1035951068658057312) (lf 129204361732267) (lf 129204361732267)) (node (lf 117111747289221) (lf 900818889037381684) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101206689) (lf 1144050653250650224) (lf 15101206689) (lf 15101206689))) (node (node (lf 117110136283269) (lf 3424613) (lf 6789149506826970382372) (lf 117110136283269)) (node (lf 11879694508) (lf 1026906483658850332) (lf 11879694508) (lf 11879694508)) (node (lf 8634004080183119200394) (lf 9371954895824997842998) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16644882632) (lf 882795691481792520) (lf 16644882632) (lf 16644882632))) (node (node (lf 10805813403) (lf 100064618266664) (lf 8781532985775163473976) (lf 10805813403)) (node (lf 135802505322647) (lf 1116992771199516712) (lf 135802505322647) (lf 135802505322647)) (node (lf 1008921229322190992) (lf 1144026463994478656) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147447) (lf 6125012663782550487052) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 882795696851353733) (lf 3195163) (lf 7305793440084505690132) (lf 882795696851353733)) (node (lf 810742502000967812) (lf 123154362794048) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1144019321196298398) (lf 954857684640202796) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 122610245066907) (lf 9371909876321398472788) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 7600842271574581133446) (lf 3547567) (lf 6272640667264605274138) (lf 7600842271574581133446)) (node (lf 1351106279510458380) (lf 139646433361931) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 98531217785703672605851654) (lf 8412724202890844700724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442787) (lf 738671705165299720) (lf 15772442787) (lf 15772442787))) (node (node (lf 963857191810515078) (lf 3285391) (lf 8191183121224739258404) (lf 963857191810515078)) (node (lf 12550824099) (lf 9150539909450900865052) (lf 12550824099) (lf 12550824099)) (node (lf 114362968260748) (lf 1053944574500143162) (lf 114362968260748) (lf 114362968260748)) (node (lf 1071985919098699946) (lf 891809487940616200) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 6375596059) (lf 139647037456424) (lf 6375596059) (lf 6375596059)) (node (lf 3825655849) (lf 119852807749672) (lf 3825655849) (lf 3825655849)) (node (lf 14430134419) (lf 1117010363385823296) (lf 14430134419) (lf 14430134419)) (node (lf 2040055) (lf 7010501415318493364236) (lf 2040055) (lf 2040055)))) (node (node (node (lf 106507) (lf 3211559) (lf 7010483406417541988374) (lf 106507)) (node (lf 88859811120685952352403462) (lf 139646432968715) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5570617411) (lf 981879284283686956) (lf 5570617411) (lf 5570617411)) (node (lf 69825364418639) (lf 981902374027870294) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 14027071633) (lf 3260747) (lf 7305739400187512029210) (lf 14027071633)) (node (lf 4228259887) (lf 7527046286976412385308) (lf 4228259887) (lf 4228259887)) (node (lf 44535120453641) (lf 8412553067204515938358) (lf 44535120453641) (lf 44535120453641)) (node (lf 56631493189671) (lf 792716001010696200) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1261038684136980488) (lf 3539321) (lf 7674737338654227218470) (lf 1261038684136980488)) (node (lf 12416622757) (lf 837764092583575592) (lf 12416622757) (lf 12416622757)) (node (lf 14966989007) (lf 9371909862027747311674) (lf 14966989007) (lf 14966989007)) (node (lf 131407411994831) (lf 1071964470836232200) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 4362346527) (lf 98960341893131) (lf 4362346527) (lf 4362346527)) (node (lf 136351858475188) (lf 954875276826345512) (lf 136351858475188) (lf 136351858475188)) (node (lf 52232641470535) (lf 125351842578496) (lf 52232641470535) (lf 52232641470535)) (node (lf 1040481) (lf 7453376395475658784780) (lf 1040481) (lf 1040481))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 6125039689778361270292) (lf 1597573)) (node (lf 2885984291) (lf 1035927978913873974) (lf 2885984291) (lf 2885984291)) (node (lf 1532085) (lf 123152819290152) (lf 1532085) (lf 1532085)) (node (lf 122609976533143) (lf 963880278936961096) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 112711552835717) (lf 3244337) (lf 7305703369191469744150) (lf 112711552835717)) (node (lf 10920724719606218145828) (lf 1008923973335646294) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 97926681079912863791333380) (lf 963869282075672628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9371954918371161194654) (lf 1035951067114553440) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1220629) (lf 3440987) (lf 7305739403486046912544) (lf 1220629)) (node (lf 62125695688745) (lf 9150404801462079504412) (lf 62125695688745) (lf 62125695688745)) (node (lf 99740291179273090748661770) (lf 918834387058524214) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941351) (lf 792721498568917000) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 8043618172539877081226) (lf 954848888546885643) (lf 7674728336952530599984) (lf 8043618172539877081226)) (node (lf 101717107957927) (lf 1026919677798285352) (lf 101717107957927) (lf 101717107957927)) (node (lf 101553901350691461298487312) (lf 1035937872303685696) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1666396739890462770) (lf 7674512144379207122956) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 1409392645) (lf 3178773) (lf 6494019607249497178132) (lf 1409392645)) (node (lf 55528357437477) (lf 1144016568389681163) (lf 55528357437477) (lf 55528357437477)) (node (lf 96114251527134608856825886) (lf 9371756731943835041836) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 136353804878024) (lf 1144024264971518024) (lf 136353804878024) (lf 136353804878024))) (node (node (lf 1302673) (lf 3391803) (lf 6051252716781923729434) (lf 1302673)) (node (lf 6862972516324592599178) (lf 1144037459715145824) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7822338331541218279556) (lf 9150503893848021368884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181475939) (lf 720652908340805640) (lf 7181475939) (lf 7181475939))) (node (node (lf 954862087049461892) (lf 3359079) (lf 7453250307880231714852) (lf 954862087049461892)) (node (lf 11879678096) (lf 1116978477548437532) (lf 11879678096) (lf 11879678096)) (node (lf 44535388921925) (lf 9371981917422762115126) (lf 44535388921925) (lf 44535388921925)) (node (lf 58830516477995) (lf 792724797103849480) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 88521223348365) (lf 9328656424) (lf 8781541992974418231352) (lf 88521223348365)) (node (lf 9076653869361651925142) (lf 954865381221548072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839167571) (lf 1026937269984591936) (lf 5839167571) (lf 5839167571)) (node (lf 17114800375) (lf 7231817308207136849932) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 319495) (lf 3326235) (lf 7674737328758622568468) (lf 319495)) (node (lf 8412526040113556504708) (lf 125353654517824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356228145) (lf 1035922479140831276) (lf 35738356228145) (lf 35738356228145)) (node (lf 122060489244826) (lf 9150593983432754987092) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 3288473613) (lf 3342661) (lf 6789167515727921758234) (lf 3288473613)) (node (lf 11879686315) (lf 85766202261532) (lf 11879686315) (lf 11879686315)) (node (lf 127007486189767) (lf 9150611980239078457396) (lf 127007486189767) (lf 127007486189767)) (node (lf 195719848542244) (lf 855765297221763080) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 2214780949) (lf 3482023) (lf 6789194543922755797030) (lf 2214780949)) (node (lf 31339638579237) (lf 9150566931048665137180) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465227) (lf 7527172404258653405242) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929871) (lf 855785088431357960) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10805829787) (lf 900814492802809900) (lf 10805829787) (lf 10805829787)) (node (lf 4362543157) (lf 128649974513704) (lf 4362543157) (lf 4362543157)) (node (lf 1744981) (lf 1035947767908483136) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 7010528436916257636364) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1155211) (lf 3326247) (lf 8191075027137100775446) (lf 1155211)) (node (lf 127005875364007) (lf 1008916276754251848) (lf 127005875364007) (lf 127005875364007)) (node (lf 14161584323) (lf 1026915280557473836) (lf 14161584323) (lf 14161584323)) (node (lf 105785658223678075989245982) (lf 1008923971792142422) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 1543675923) (lf 3211601) (lf 7453340374375221149722) (lf 1543675923)) (node (lf 7449468971) (lf 774704905331245084) (lf 7449468971) (lf 7449468971)) (node (lf 1477224663142137864) (lf 900819985864589366) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13208400242012121219142) (lf 891795194289242120) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 50031738740763) (lf 3383707) (lf 7453277332776530870314) (lf 50031738740763)) (node (lf 828761849185206420) (lf 963864884028997672) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16040714443) (lf 1008908578629353530) (lf 16040714443) (lf 16040714443)) (node (lf 140203773452463) (lf 1071965570347876360) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6509830173) (lf 954862086377865268) (lf 6509830173) (lf 6509830173)) (node (lf 1531963) (lf 1117004865827602472) (lf 1531963) (lf 1531963)) (node (lf 65426780905495) (lf 1117019159478976576) (lf 65426780905495) (lf 65426780905495)) (node (lf 991297) (lf 6051207677487115059220) (lf 991297) (lf 991297)))))))
set_option maxRecDepth 524288 in
private def p41468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19d433992a908854cce27892daa66307943598210a65f1adc109532d8d66084a277c06709dd4cae35086a30ba6198a467c92d119d495e3d187ec91f3234447c485592f2215243ec2f501be495c166887ca65301dc06f82d10082023a993c08103d64c6a992c22726470c5c987c065261d4c860f080d6a63f089c12d488b91160ad28efc08323bd20e667d84331a8502e641c80b8a63b1fec74c531b81f24c662bb80d6a62f21d40495315861a0cf2989c4f726231e342ce530f8e1e0a0a986c07b24ed4c2e470881ca613016c03e881325c54c1e42b88e2a5bb019428492dca60b14f42da53038dfe4c064b18940a5a711d49695275a4ea02e297fc2fb24ad4bf607c92f6a5f713c42dc52f991c623ce4bd88f2a5ef020c18380d68a73021429c483380b602e44198979103a01cc00192c8a5eb1aa433d52f38fbe19fa29dc0850a754bc6032830901ad4bbe27c859aa5db075403c810525d70e3493b52dfa5be14ea974c03701254b9e061833ca5c7157c02d847525c54b9602d92e389ee135a41bc83701714b8647e859ca5bf009406b4837906e208403952dd8e2a13b296dc6b70b7120f641e80b8a5b317c432152d7817e4b560688338a5a71cf429151e98d5647a2968c83301714b2692c8270a5534b2405c496392fa258c3cf487d811e4aa443e4ba988662ea2967c821113d4b362318332a5971aac2d05275a4ea09d2964c839119b255c46652c7817e034419e52c585920cd2933c0150172499c4054891925a2242961c0d50b714b0603181ef0c22055a46ec96b11b94afe28784be91d7234447552bda4864a7a43ac87501714aee02682e5257308a412b4835906a02e2934c403017249a40c051e9817216848f48832a56f03c419a5271844e49c2755c7f31d554936085806324994ad6410882a8563100c15852b386161162958c07b056122fe4be88bea55f241c4688830a55b02fc19e52ab91224aa6496882ea54f0c2419e48119022241a952c30905014a8e456888592be221248ec97d123920ee41d80b8921725f448552a1868a0d8a904c34508112226444920906594a7e1a28360a4a303bc928529d8af2035a94dc5850d41496e03181ed24b54a4e1a29292a5330acc445c0b924ce222a94bc97911114a5611086fb04ed21e64b58878904325ac410527780ba02e493b814ea5270d8491d8408917b25fc45e529181ee1adc10b489d91162274197482992f620a2947d253065d497e3cf925f12654a3643b928b92f6222a93ad27510f14a0602f9280a4e7072c0d280b9012221d64198979104d204e47588118172204c41e480990ea21f44048811103a23a49395289906e02e2939d27300e54a1e23792858172135c41b88e592d62392941c87d125a23a2940c22104e149fe23a85fd09b90cc619880b8a4fb023c1968829113b25ec44e527b810a15cc06b484592d6211293cc0e908d2495293bc84524eb25ac41b433190760cc4451c811114549ce00284d6a4a301fc0df9250908325e44205271862a01941d1828090b7255c42d5261a4c221d2937c315078149b64bc887490af25ec42b48e192f22382935c0b924d3215c933c97b1069499642d895711ed066e040819aa4c7042c0aa4847908e255c43d526192f2207292fc97f12c109860418260a3f302148fc525d902221f24a4c97d1291496e1d28154a4b321f405c88111075098618882c284b3096400e8260833f02040cf5257844209ba0cfc113033d495619692538172226c4bc8832a4a3012c050524f80ca0c541138280a49b07b40aa495d80ca0c541138282902b20544ae524b803e00c412b44578102067a22ac45701a2115245dc0d308b1206640c88baa47748ec45e5249846208cc3d652478132156a922c17d0355490e4b788a992fa22a2920c7b909a2180291fc22d006548f61948c7e916725fc459523b92fe229a91cc5c10bc548de0a6839692cb25943cf523590ca24364b8890c9237246c4bf8860a4671efc3f5492382321eb2428c8af02f2205e40b88509037206c48d864c918b248c49888c4a46325fc48d522f82fa102a916c64f0f3e247c4b88964a4571804914c909122b25fc48a522782460d8a912c865115725c445546d9805a00bc36c5223846e0c4c16052218f7a0534301521f86220afa90ec30f058116ee25a85508b6316c406185baa43716fc2f05219803600bc25f521784520b8c15f52158c3e186408e521386ea043c09c51e38906478a908c0850af6120c29d520f821604e2906c7070f59482e09c802d04b948264bc889a919325e446452078186034c108520580ce13a43e684e6a407239c4ab8846a40313a48ffc7070e221eb28fec0c9019e00ca116c22b045a1eb28fdc0670af6139a8fcc57d0a7547de3ec8642a3eb161406b51f382221772492c1e50d3908664bc89248427086405f8212a3e331942108d5a8d6b1ad48f7c5770b7147b607a833ca3d7166c47091e992f223f28f3c30d0f0d478e042857b0a691a7e042847d23c514062ba80670a0211ec274469b8d3e034c34d51e583ca1ad42bb86a0a3c715242b98534a3c309541278032a3bf0c4c16151dd845e0afa8edc5190e8924d64be8934a3b3146432945a78b4e16bc06b51d7823606628eac5cf0ba200ca8e9c347085e101a8e8c22f061e0a228e7c5c30c990f561ea83eb1769473613583d1053d) (q (ReplayFast.packedGroup 6 0x4ac0d74a63958e200c531542d917a2182a15c2bb0ea150a61a2840aa84f08a416054258afe1e12a11c5c10ca550863e487f0a83f017c47488e524ba4a240058270a83b01f42b58930a83701fc07780d6a833006c12b541788f6140c2735301a6021c02a0ac04f0145110e2018442a82714e429d847d0ab5504641488e29fd3039c06d80e51fd14c2e26b930b00e54c660f280f72631480e02e85fd12be480c0a7540f8d9e1d3a21ec2f708c620ec467843ca81b0c34a05c5790f0950260899336a80f0204344868301ae00840cc54058d1a500e2e9865ca803079c0898196a3af195c8eb53ff83ce05529fec6ed0a1e13029fdc5d30d0219729fcc10d03be06cc0cb53f7884e09629fac47b0c3e4e329f9c0e10086151404953f1832e066c08d865c913b0b2c10f889ca7df108c05053ed83c2085a9f5c51125954fa607c8338a67b1b5c99e53e78e2e1c743d653e58fb61a929d8c41f07e50cee9d8820e85d70bac19d53e38f961fa29f0c487090a1eb29efc1c1041d4f7603d82fd111620f400993db91d61352934c07b05fa49a29ecc4270275222e03d82fd0806222a930d26104e11e7e3cf8406a7af0c2c9e453d58aea13a29e9c50709d94f461858334a79f21e413753cd81ea4eda9e5d26104dd4f2607c833ca78f160427753c58a0a13a29e1c56312614f060138154a77f018c0f680d6a77b03c419e53bb805a04e29dcc7c90d0e1fb29dbc1e1041d4ed63bc87e8a767108c10753b188520cd29d7c1ed06160e94229536185f6088403d805f251220ec43c889126c14eb61868338a643018c99053ab81a2083a9d4c0f5273d4e9e3228186a74b07c422953a3880607540c053a183c6083a9cfc30b06794e7618581f1263547d60f891f4a73711bc26a53998bea055a9cbc8d110fd4cfe0f68063267d4e560ab802f09cd4e4e98984c2a6db16149b65391876e0ebc3d651f5863247d29c7c6c90ea94e362c084e6a6db1f9c9b65343859e4d0a9c5c6e90f594e261a28406a70f151404853858fb20fea9c1c03104b94e062ba84e686db0db412e537f81de083a9bec6ed26f71f6439c53798de21cda9bbc38107e94dce498883d103a23ac9b95375845a096a9b9c07326e3001426a536f8bfa053a970c93125c11e7e463879ea6db0c643c3536b838a02829b4c92d0edd4d569aa8452a6cf18440ad536588f613ba9b1c38124ed4d8613782b507024d7e1ff8452a6bb1874900535b87fe06029acc82100e54d5e22a84530f924d5618c87e8a6a711bc26b53518f921fa244ec2f3113a0aca9a7c47b0a0a130a9a6c8fd0b354ce60269338a6971f9c18c845aa6931bb4261534781e6153c052534591220aca9a1c041043e023c95582b2911301ec165821f11114c5e197880306594c4e240847f0f594c260eb8930a5e7070c10752ef88a6115418c92ed8f924ba634387e8a4fb037c02082d124f94b969648156a5a7170424985e0a5a31854966c50b09d94b2e3ec8736a5931f441de43c38c2a139a1ddc3bb0f4a0f0a94ad28309ad22261798888a4fb01dc93e487d80ee21f293fc077262d49d602f92c8a4e7017c93a520b81ba49ca900c067240125fe076931292fb159c984480980c22022158c07b056125ee07392ee92f3158c965497185ee4b324b5c07d25a525a62b892f292cf0c04976496580c24a524afc56924fd256e028920a92b31584972495780ee4ba2039c05b00e5060603c818084df017c137409380ee024a159c07b0565060e03c8182830f01e40c344d980c2136226bc06109ad023e03b808e8a3f01f428f44d580c2135226ec06109b9136e03084da830b01e40c2427380be09ca13bc05f04ed09c602f827084eb017c13a414f80ba053a28ec07d0a39148603e8520812301dc04842b580f60ad2291c07d0a4525464b88964916f25c445b493792e224da431c97d10c520364b5880c90e725ac439493192f24b42403c979100d23c64bc895091af25e447848c791ae231a458c8d71161226646b8898910f235c443486991ae21a2429c8d710a524664988918922324c448848fb926223ea433c93110cd25364af894c9287257c4a148ef92be23ba49cc95f1271203e4bf880e928f25fc4a3493f92fe24fa468c8d112b524be468892e920f234448348df91a2237a496c92d12b124ae4ab892a90db255c436480b92f6202a46dc97b11b521c64bd88708f3f25a43cf496192ce1e7a407c9610f3d00564078014901b203400a480b90160052403c80700294d0620181d505fa10f297fc05f25fd4b762ba92dca54b019495252238106488a90ec0832439487e041921ea427014490952178106485a35ac0f70d6914d60428534815301fc05440a580fe0292140c065050114de042853685130194144428580ca0a12141c06505050a1e0328286858f020c16342bf81060afa160c08305810b0e04182c2a3bb020c8ee42c581060b12274c06709d10556031815482b7018c0ad415d80c60572051c07f0145028603f80a0814f01fc053415980c605620abc06302ad475e04091d6833302040cc41978102065a0cec081033913ae03384ea89db019c27644e780ce139a8fdc48323f5474603291d0a67f0c6494e488991120aca931c06324c54cf636a8032a67722b444ac95f11294ce60e180ef00fe0bb4050533780c607840aa533585ee03a4231832ca553) (ReplayFast.packedGroup 6 0xfa41f189f4ab37018cacd90a91ece0594891559b80c6566c78181671e55566e0b8816920f956660338f632b2f0a4c8c95595802e008cac9c25d2b23109412d558f94fe56364028a42a453033c05e85b8a44316fcac592292441562e094946aab130bd493a4809901209c2ac3c2c708420b02ac2c1e72b0718540ab5581843a55fe1818270a6b3166c9ac8900aafb237447a557ba3fa13a2abcc58309d155de38a94e0aaeb034c0618216aae71534ab8c47d0a6955be3e587eaaadb195c22b556ba4920a02ab4c649030d559e0e98105029d559602e81db1075558e2ea956189161eb2aafc2fb04ed55760dc8142aab707640a755598a4e5012aabc3e907be2e92aaac4bb00a21bba660c1bb02852d466fe87751c05253e2bf8747091614da463d4310d711ece4a689208f271ecc3da87b70f2e1e4c3fe87fb0ffe2d444a788c71bde375466093b9085a1a1c6f18d0f28ca11240bd84091ab133069dc92ed085a37f468787750892380c6ac840708120aac0be8c6308522cf25a8cdef1baa2d449dc92ed06321d645338dfd14d6343c3be877508a2112406b8e031ab21d043a185190a260aac6d98c630b5a026c2ab4b51a5da1d646fe8de30eea4fec70185130e8127ee45889770fa926764ce812302522d424cecb0f024a33024c9c9fb132604a44ce49fb824a048c4fd555380c6055c01380d6aaa30194141802901ad48b61a3817d2459553e327891b923606b2aa6c7c70fd1552e2e595498fa21eb2371c4970bd2243c489893911621b8c3cd8364aa8f125caa2c6bf0db91e563ca879729f9550e2e9865d12961892aa0c1e3291954fe1208365115a22bc49c89110dbe1e642f154618d924e3ca30874e91f714b42ac45478a8e23ec49d44c58d7e13143a0553d8d7e24cc4a38740aa77128c2598032aa73013c05455378b6a42d2a9ac75b0d824c02a99cf4122ce13d48b45531a2ba45ac39e9170aa5f1afc36f945da8ba24f2930d26100e554b684d915f071a463aa95c909122a180aa94c2ab029a41a2a93c08500fe155aa92c12528d5548e11f86e4aa4318c4399551f810a0204330551daa3a3ecc29f8facaa3b15042a190b4aa370bec49845538b72154a80bc0c90176021403f9016aa333eec16790d2aa2f1dd43a94a978ff62a5a4b0c9612a2b24442f0551392222582a88d023202a06947ca550f8dbe543649c88aca44f0d0c913550b86860d8a8a1c771125a20ea28bd01d034a3e3228ac5150a2e499a7f2c2cf05963f927ebcfd7059a450a503ca07047a090c4e64a07936a08fc5035509847e3f3aa83c08501021a0c33055058a321932a7cc085010253e2a81c50909d148de3de9236aa031ef40a681250c0648a42f154ff8b8204a4a7ec5e329f70d8c868c8b11225433e03f808301023ed486782cd21a153e62e68662a78303149e054f78cce1fb2a7ac7050f5953ce155840b0e86230e4a688c2a9e324e436e54ef847e51b27e7c6bf0dbd3ef67de94ef204a069c7e750c7917e22d27decfbd218d405e2dc85569f7b405c0d48fbca9df068c0d28f96a9db204c26a54eb861e08bc14154e9861253825fbcc0317ee12545f454e78f261e6430054e5846a08dc3d654e380f60bcc41d54e1844e0a0aa6fd45f29bb10a405154db8ace11d426e92f90a45536635986a2a9af017c10e8806a78b11ec9e254d58ad611d437d84dca9a71bec26d54d1a8ca14eaa67c07d0ad224c2a66c30103ba4a22a65c0df01d23afaa64c28f043a091aa63c3af02a953160f48419032d530e07a94c183c6035aa5fc0f5297b079406b54bb8b0613b2a5cc5750b6952de18382dd296b08a415f54b383c65072202c40512c552c608281d300ba20d49449277101621e42698276a95f00bca4091d5027552b63fd87f31c7d52aea5494ab0fea1fe470454ab9d6e200c70654a98ff61fcc3ff8e0aa94f174ca2254a580aa4e4aa51c5410a7e3e62974d2e907f552863ff88031d65527e4018e96a5d31f0c97481e3276552762c187e8873703dc0778f9e87270e4c3cb839aa937183424387e90e2e13a2a4cc3810f4a4ba41a583f2a92f00dc2a08090a92b192428e549380a204faa48c827011d523e3908288a5d3078c22992e90182085aa0ec30b08a5001e2b5873d05fe03842a08091104e4a5c46b851f0a42001c009941d02fe0ad2a46c0830622035aa45c7512421522607f81051f11521e1768256a90b046422b548380aa00ca974c45308aa0c6497454818da251fe3e787aca8fb0bcc10f82cb056551ee3c68332a8f31854a3bc1e702260572a3ac60d28e71604276494b8af6252aa38c1e908320c44229433f8c4e18b425f4337867e030419b546f84d60f448b2546d8d7a1b7aa35c5bf0bc551a649f8932a8cf24d436f54658ba6197a0a1c10d032d04f60a1801b0279518e24785e0a8c30c4c90b45b781e616da4a5c48309d1131636e8937129512f625e801f0989517e07980a4a8bb22c41b0545b921624d436e87990bc151662e685f2a8af12d42f954558fa21892a29c7d1077d51461a4837ea89f12d4377544da4764a82a25c90d11815126364874ea88f14b432e5445831e197aa21c07900fa508c2e09441923e24342f1543f895a156aa1ec31108b150ee24786dca87304cc2f954378d9a1b2c01954358b9a1972a19c7a30cb950c6106820b01ad50be18c8784958f))) (q (ReplayFast.packedGroup 6 0x4d44d781fd14e94186807906109ea13e40338063238e1ac435b90bb02ca44c28e3c06700c6472485c86b302ca44ba830c10720c2403a8e2d12909ee44aa896c5f12b914186010801720c242de2f895c6a0c3019c031906109ee471485886b32c05418683091c7216a1acc832c1652255418635886b7216e0594896502d89e21cda815c42913cd403e96c89851dd31bf455e4ac3817a4bea37ec7fb1571041e37e810700ce3b8c96c8ac28dfb041c0338ee320c2018c80586b3044b05948144107820e4b642788225245213d427b86fd20b52b0e03889ca8dfb1bf481b898b8dda565237ec065207a0a3c4e54225820e13dc1124477819e02f42da422580c60894832900f0d6e40b2112c0630d621accad9902a820f041c112862f130908960838ee925b217d40328ed900c63b44303860f044a1a1c34086b30d623b5477381cd01d6158423c95f71da601e4082896724ee3b7c1c095ce844b13c455e961f1dce158437e847726f2262c1128ab688ef032c05e80eb08ed1bf60318ed1019602f40e68477842e3b52112c47900ca3b640318ed100b2588c23b8eeb068253d2083cee909e2041c4c28640820f019476c80631da23b7406780590d663b540e686b11dce57ac2b084f301d61f6408384d10bf217fc1128479044601dc03e80791d723b9476986592ae511e60328ed9019a02f417a833d1db5088e0e6883b24ba088a112cedd0fb2019476c821d044a042476b893312da1bb437087d51585088e0a6827682130894111880e820f019476c80631da201644c48aa72c4611e4180838d251249dc4728011020e042426e86fd0dee588223cd6191dd511de94488e509ba004423c847724ee0e44b1056238df60c0c94488e509ba004423c847724ee0e441c596218faa203c4b656199dbe1fcc3f38aa8a5b31a9cafd92d92c323b9cb0fc4f12451586635384f1019e02f496c85b92bf63d9c4c29616ac2b1ce439b86c70ddd581e17a805910764974af1826ea5b357ec278898500c6581c96c961509ea5864b0ed22902ca42d2b0dc079241558664c292d9019e02f42dc95ab2255585606780bd00ce58542dc95ab225d585e1bc83fcac2b033c05e806700c616e40b290b8ac270dec1fe560991e621dab03d5fb09e2033c05e80672c0e16e482f5607abf613c427a922920b6581cb049595206d5826032903d051e5822b03c065207a26143769037051e581ab08d2292c19583e8528165223958368dd960b89ea46ca9a4c025002e4d22b04c9852c0f1ff44ea5605a30e0b348c950cbac0a432c0d38fd2ac0b06a40d18fc08f2f1e743cb8600ac070594894507b80ce018c83d8161205158062e59456abff14b43a755fd80ca019c7a2830306023dfc3f38f6cabf7164c4c29598abf311d428e55f7819600840cc95e78846115aae7c0cd0196116aae2c37907ed56e63fe880514dd56a6ad38ed51d72069476955a7ab4e3afc0d38f08ab4f06a40d18ebcab43090c37255998ffa2b3a54fc0cb017a085cae5498780ee01f44c38ec90a9a3d924c2c0cb017a56843ec8985153e56e4acc82172b4e13dc2798f610be2572aad3c7d92b51566627880cd017a019c0328025002e569c7b191692bde130caee833d2b31569e27880cd017a0194012801709ee13cc7a08f6109865774376833d2b4d56e63ec80cb017a008400b8a57042e572cad484f709e63c847b081fd0be257144d255b5abde3d8aac7d5e714352a7e54f959d2bb6284c892c3e9136d2a7e1e983d7137526163ec80cb017a008400b82172b962614aed958f027d261606580bd042e1f6406689850c621cac19e8a9f2b72284c4db83e92bae445254fc06500c62a7c52689bb14c205341eb826b21192a7e06580bd042e019403183d3224a2a7c103814d2ba64232892c06500c6443483a814d2b9d261606580bd042e1f64ad0806700ca018c02c8a43130a56d450a83d3223e44347909075224a15841c680e70292053488d934b224e0c0c40994d2ab1f18dcac755f58026000c98555f38d7a1b72af8c4f9216157be27b84f9235d57b60318f6102c63bf2af5c0672bd613dc27c9056abd7019c77184f31dc1572e03195caabd3200456a55e78b262882af2c49b1015578e0a4814724cd5786a088090abbf13dc8de55dd8e5a27042c989d2abb71f141f8959ea2c327d41208a5ca273019c0328f4522720a648b055d984825172aebca1306522882a2ed45d28d94b3e967832eabab0d0c12086bd28da1eec92f55d394362adc13589caab9f2a8c50b826b138d572eae195cb2b9e3b74ae8c1671da1573e031816d2b9b057c77c55cb80c6570c7778ed502c63c82ae4c021002e571e09d95c5884e04faae1d5c302e205940b59004ab87570c81181691ff9570e0b0816f20e9570613b8847029d56fe0b78161215156f60b29124a05b05840b2902cab77018c7828f2d02be3ba2adcca1b040e284aadbc8a906c556d653f8207148556ce0b2816b20192a7e54f8207149956863ec95a0945f08f479949f3945e04a44f955b182524a84ad7c8af122251aaad6d0d12541568e032806308920d441e255a1ab461444ad055ab819602f410b55a980ce018c8538f6302ca447aad3cf3505163d4aad2c293051e4502ad0c0cb017a5682ad1c0cf019602f42dc95a1842e566aacfc06500c60d241e0559dab3a26ec1ef89b2ab3b) (q (ReplayFast.packedGroup 6 0x44047f4919f00f209b42659588844b2a8c3ec84f1004a005c19d84bf0be2005411280cf017a018c2cb8aa509ee16d480685fd14692a962788597002e009419d84bf0be2089400a80631da217f454784f1019e02f42da8aa50b1e3b9a2cbc0150cce019c03184f1004a005c19d84bf0bd618943e8938515450cee896833a88f3018c0e881db1ddd0cee00a822515460cec23c85970bfa1a9c2b6848f09e21f647be8ee71dca13fc2a786b711de3ae476a897301ba2a645678aa71dd6189c9a48ed69efb2a8c00a8225067611e42cb85fd03b615b403283911efa3ffc2a7854d207a411c831807d08ea09b27ffcf9f0d6e3ff60b28f8a9efb15b429e859703b61f641c88f7d0d6e036c01b81db09e2019402c87390dda3ff40388165203e1e5c80e4ffd82ca40827becf7d208d165e29e856d019a018c806854f0d6e3e1c7fe81d10b2e4f24801459780c63b4406d803700ca400402c801700460a4c17a879724fe165c7ff447986760894278801500c611e42fe9229201911e619d8015044a15b4278806500c611e4914900d207a076c81a8f9f0a9a418c23a82eb208e01f4136c2f50526039402c928900d62394b0384dd001e09b493b42eb819a02f4175503589e248a429e8f7d0722411a7bec0db006e019481e8059002e008c14982f50f2e49fc81b859785921bb412d4479a4523b9a19dc015044a15b455184f100c613dc76885fd1efa12d419d86a723ed0cee77286ed1dae11e40318ed103b614f406680cb017a01642cb859f01d603b476a833b1db52046214820e8b3f20442cf45978b2e3baa772c07700fa3ae42a68ee49dd7019476c821d08f2018c76881db00b220f4497867d1dd649d414583911db53bae3ed80cf019a1bc43b087871dd53df65518f798fb23c4e278873884972ae43138aa4844b2a8c00a80671e2644b482f87d9044a164cacc422580ce3b8c7be87d900c6402c0ed856301ce019481d84f100b208947bc928910e621e439c86db0dda40d401d828f043a092c7bfc26f06ba4dda112c0671dc6018c80582250c8a019c7718f7d0fb2018c80581db0ac6039c2788667019602f402c8f7f107a24bc33c85f50c7e17ac822c65f202b06dc107500f843a09ba7bfc0bd00ce005c03b807d00f23e6c82e901b036a15340514f7d80ca019c81d82f5072241127bcc0cf00ce01dc03e8f9b2ae641727b7c2ab23a53db603380630f4e1e843124f139e2644b403386b700c63b8c112900a9e9f109c1fe4f3988460662789d12d00ce018c8058ee32b560892557c91311620da2551caa3155e5722551caa309e2033c05e85b90d6e572a565c64920292abe55184f10be22abc8118ab18d6e48a2557c063200a059476e4aa380ce2a8c2f88aa99dba413427b905095472a8c896905095472a8c27b95c91db92a8e033912d20992a663ea87f30ff61e4c56a4a3d8f561e943124a35949a1ffc5534a33819a4f22511c5fd138d17160108017084a171250cc22124e9285ea8686e4941f0bec9404a0b80ce018c0b290b094030c6c1499138931f008400b8379038204e24c4c421032d258e168928e8f2f0bd410e82d10f2d1f9605e801726d51e5e93f8093099e20ac43c82708deb0a2cac446018042005c09c44fd819a008c16482bf09fa3b041658ec48b8b10a409c44fd859a0b4479841078eea1faa00ad00f020e418400a86b106de3da21c8c0cd017a0cf200ac10720c200541c884f306de44b47b04473819a02f419a4391820e41847b3836f8fb2585a111cf810a863b3a00ad06100ce3dec1b7879720c2019c7b187d9201e3df43598f2701d6041c0328f4500c63bfc27880cf0196016401085f50c7e1a942f895fd1ede00541c8898f155e282c0a685c314461f2cad18457147a3c4c9508345115a229c4a688bd122a539c9208ac908e61d642b287eb044610b4110840688e7019c7bf87e70eea3db456584030e850e463da87d512de25b445489150c02170c500814d2542286451a838b8f96568a00ac0671efa032c06785f50d4a57f407580631dfe07340328f451ec6033405e8059026a0deca038f391e26012410e8079020a0e2c3da87d512e625b44a189150c0217144068015251249740a6856504ee539c37f438b935607f4537436fa0c2019c7b187d9201e041c1b78a17154d0dbe3cb906100ce3d8c3ec900f1efa1acc79380eb020e01947a280631dfe033c065805906de0e041c8838b071a1f547b6896f12e6242c47784fd0fe6283c35289892bfa1f9c3f28f7f0aca1bd44b1847307ee0dec79c8049043a578a37ac06700ca1aec37a87251545283e3138687153248e4558436f80ce1acc79380eb00c63bfc0e680cf01960dbc7b68a0f0d4a285e31395c8941f019c0318eff0196008434395fd0fce1f944c48a171efe568c2b2845724ee0414789436f80ce1acc79380eb00ca3d140318eff1ec603340658021004610b41b78687142e55bc3e595a31466115c78989670806157c7a78f790e960b1a1b7c0cf019601940318021002e1a94313860f027e0dbc1e287f314491e5e83080671ec61f648078f7d0d061a043cb8aa70fe62aa23cbd06100ce041c7b1900f1efa1acc79387d90d0213c431f879714de07f44d5813507f91e5e8308067020e3d8c8078f7d0d663c9c3ec86830d0213c431f87b50faa25bc4b688a9122a1e5c3f98363141e) (ReplayFast.packedGroup 6 0x87417a828b06761e5c4158149279d0dae070803f010e13dc2c384f101fe009400b84c3097e3c9c3ec86e70c7e17d478c811f0d72181c30786810f5a57dc1b581c713253c6629e80cb017a1acc10781a1036e109c04883f710560e044229567029e076c78c4f2789e247da78ac6b11dcb191434e4a9190e63b945488a8f0bfa57ea772c58d0b1e2ae2770c65903313b6620792169d9f01e403b807b019a032c01080231d9e3af47628413057e10a40cb4ecf80f201f405e80171312537c2a58f14946b4ac444894e294030e04a38459780ca165c7a149e58bba1eb2300c7a30f560f1219fc015023e572c43984f100c60cfc77c84f7156256fa19fc015023e572c43980cb017a0584300833f0bfa3da44c3c6b3042d180600a811f2b9621cc27895ed09e62ac47b3433f940200540b0811f2b9621cc27880cb017a2ac47b38561146a3cd454f820f0d663da40ed833f0a7a261c0d080651e82033402c8023038610a42118ec9057e038404886011e990cfe35980cf019a009400b8023097e0cfc2f58a8f038606dc21484231d92197c4f282bf0a8214d41678f50946b005408f84f126922a7c31386351469280600a8161023e572c01f80451d924ce479a498d817a005c2a794de90e7263400a806300ce21cc0b090a690e713c476c8015131a3b3c76b803900ce018c55887d926fa28040b0806f2172427c8438ee1215e3b94031806700ca05848488039017a016403b82d11dd606840919331299242ec439856329993bae168821d05ea3b8c415887310f23dfca644ee180c6019c032909126fa421c10e82f5019602f4770820f07020684137887710523b8c772ced11f5d3b8e168808e9dc3033406580bd2766114a76cc98d002a3b3c76c816100ce018caf890b89db313c45584ed7819a47b2768c0cb017a4bca767c0151d9e047c83d898c9d9f00540b5898c954b1a9c5524ac9954a26924c4c0cb017a008400b81bd13120282500ca0100ce44e414791469587005c011837704ad2a9635595fa944706a45114aa380f608844054a2381ba02424c6c067002a018c77f8f6302be3c9c3ec85c5819602f42e24601aa36209a2e2cf4f041d092e00b802306ee521a112c7a70be5081632186410093172c2f94015819e012405e84f10b72092c1128067002a3d8c7b084f31ecd0056112824b0092005403387d90b8a263c1028f7b0d563ba2102c225049618043ec84f1002a199c03380630092190432185ed0c4a1f343e48a230b8a263c2fa847900ca15b44f5820509e61aac7a18f770df62ada102c06500b23d1c7c286fb156e2b244c682052c45288e06780cd0f0d263e03387e59e4a3cac2798f268b8b005433380630496089430080cb009202f410884f100ce1f648fb86410bda04d431287d107f1165e2798f4688ef3b3c2798eca84db3d542798f588093092c112801500ce09b42cb87e500923c9c4c78ee280930124770898f1e49012651186b700920dbe1c88f1e8093018c51186b71dde17f476a856d0cce0bd423b85c506de532c0244a2389e618044c78f2a941701dc17a80df10791f962cb824b044a019c7b18f611e4213cc35b8f668b2f09b4353824b044a0054278806703a2165c76e8f631ec215b4279846f1ece1f9450585c51d91282e41880cf017a0164010807701ba010c41e830105f616d47af8f4d0a7a02440d081a5298a3c3a3f2c0671ec6018c77c85fd0ada033c06688eb125e137433e86f10df61f6c3c38f6a8b8b17143f24597844a165a4f5c0631dfa27862798f028c0357ac77345978b2e0ddc3ec83fc8b2f13c43ec96148093032c02c802108de165c2148421084a18040cb8ed71d723b4c10e804900ee578ca58459793ca3db431386ef13c2125c4f5436f89fa107c21186011dae0b4475c426d84960054033806500c6008400b8f451e823bcc76c85fd06f257242e284770272189c3f284730846279427e8f3e849713c4033806500c6092c13684f906de42448bb92290d6e0594887436f84da00f4125806700c6165c50586b714460dbc0b290a686df019c031836f02ca402a511c0cd00ce01640108017004640a488f87d908ee442c1bc85c5051e04e43f284730342108cae28fd322320afc1c0887d2225282e0678ac30b2f09b427c824b00ce46ec82f806300ce42e40b2898f225d11de3ec961286f71f34312433b85a2024a136c24b044a019c8d790571416263c894424b844a019c03184f509ee11dc125960d06f64292125c47700e213dc27a8015044a018c12590b520b617f413689c6849711dc27a822500c61adc125900902ca409a125c4770d6e0cec353806b09ea089400a85970bfa0594ae485c50c4e092c23989e5222e0c9c52645978a7a15b4031907900c6019484780590042005c1bc85c502721f9423981bb1f5a4274836807705ea482a23bc4f709ea089427880630b2e11dcb0e9229131e44aa2cbc4f100ce584223bd22920b50cee278822509ea13dc06780bd00c654dc038833b144600521bdc1650d6e447219dc4f709ea0894278833b019e02f42da905a8677005433384f709ea0894278806700c611dc8d987d904da190c2f686250f9a1f64816426d89ee13d41128063216a01948ba91b30bea008400b8627027604fc1bd915b051e0874832801509ee13d41128063216a076c03291750ada03340d981bf23da)))) (q (q (ReplayFast.packedGroup 6 0x1834a0b49d58fea200c53b42d984860b624e3c2270501270e1a883bc9367090436f49af86120a1a4d5c02d003609724d2c41d0842488a4c8c39f0509263e1138284931b24c400684d4931714d49c7498981ca20224c1c7ab078125ce2bf83130e961e12404d5f5101123be110955e90e71a3ca32414180a20502438c7d10f9e13aa437c499092e2f9a42ac11b2ad91e5e57b8afd09322be23c1c2dd0f031bb4114825a8deb173432f45978da600ca27ec47b2701132e238853f0a3911e6386957888ef08bc90e447386020e0c939441388b24f8c22943918afa1964350433f8226496a175c6d50a561d3a136c26d05d62bcc1208afc85d708f411f8b0e84db2b64574824315b5092e042806307720ec492487ad091600ca124c1ed08b5091e113828882071e0406a878281ff1e843d39249014b0c241414059809e0282024c46f0ac2151402193f324fe20ac0a588e509a9011637d957e802b03fc024887309e2033c05e8015091e13d42dc89ea802b03fcad58063009221cc00a84f1019e033405e806500b2008c1238ef31dde040c77e80451e0616cc4c6853d0a923aec780803f0352159c23a8a23104e215446b851d0a3e191439d95f71dda04040e5920b03020bec1ff82c71de90116024806300ca3bcc43980150ac22a94075898b1de2011410e82491dee0bd41258ebb13120294776842903462692125caa5002a06a4168902b1591092603182eb08e63aec21481a91349091ead58063023e13dcb0f824a81ff012419f8873002a03fc12484f500721ac435b824702d602ac03180cb00ca008483c907120fe26343ec8a331316075c0ee8fa520e641bc8339077052610440cb81a11dd5091e27a80390d621adc031806500b205ac83c907120fe2634519856d1f4a41cc03b80db05260bd441a882910e2262c837821d05a23b8c0918246849303fc35886b700c6012443980151dde3c1423c826d1d9e092475d426d8ada018c05e8017131a537c4c48efd0a7a152c776846f1e0204040d186490a3a49940c1424980c6012407f8873067e1adc3588f0508f215b47778015007e03740d4806300ca3bcc02c8a331dee0bd441a88291dc6023c77882c91585029608180bd00c6016400b8989014a0284776854d038604047808eef08ea072c9334103819a018c011807b00ee01e477a8ebb1dda0b9c20982be81ff0124124806310e603fc081898b1de1040e031804904923c0c19f88730fb200541c88ef701da15840328ef300b2011410e828b13aa260408189c70c4e270c09481251366109c4c8410385ea134426487b52b1209c43ea887712da25d44058915102e040c0bb81d10c0509262788873009203fc031833f002a047c01c84f70492092ead9907c84931f64031937d21123b5c85080e500c60194849828f019602f41078ed103423bac7d940ff80c627ac27a84f72169012600a81610492005407f833f10e6047c278815f0fb2012427e826d0d6e1ac45198f6d1e3e11dc39c824b0ddd11de35b84ca84db21cc1248015067e057c024898f0d6609b47ba84f31f0509b600a8873067e09240af8049131e047c07f84fd0bea1f642b681db0b2e032c05e8f4f04da083c76882f5084e11dc1fb807701be4d8a27ec7d909e218fc2f985cd09fa263c359879709e63dd42fe86f5153a13cc06780bd004a005c54785351ee2150432484771e2206d405147978d66033c065802500423e0c7b985fd153a1bd454785351f0219242a18f1708ee06d40cc46f59da2156a27ec0cf004a1adc3588f2d146617f478f8a9d2bee3c243248f290a6a152c265cebf2996132a024c7d909e2190408f84f10fb2012432142498492057c00a4249849221cc00a84fd002a0584278833f26fa2ac43ec8249091e033403284ff1e8e3cec477897323da2a647ac828b13a917162e085e089fb13c407f811f019e02f40b08f2b131a28cc75f8f1f299616e4265c0651e3a0bd403b80590d4e1ac4add81db0ada17f45059277125e0e041c6867d1e461f6cae74249802a057c124436f843a1bd2124c24910e613dc278833f002a0dbc9be87d90ac2032c05e80651e9e083c7688429084e108c0db8ec31d823b1c1fb84fd1d7a011410e80ed05ea0e044c194b086df13dc05e80171d7e0dbca6e80a486df13dc1b7804513163c6a1b7c4f71d7e1534794847500fa019478e84f10fb20bac78f82f501da158407f80590e721bb478d821d0516202caf1836b90ee09ba124c87309ee161c278801501fe0cfc01f80e106d6132c12486350b8a3ca42a0836f0b761ce21b7c0651e3a13c402c8025002e13043768f1b0f2e0dba2e2c6350b8909262788025002e1f644378249098121be2c385bb1e25132e00a8873067e0dac26584b51ef1132e27889ab004a0054439833f06d600fc07f801709822a4431582498db601dc27b80652b563c743768f4f1e363c7c10e82f505160b44124886f24da535c265827093570054439833f06d618d42f580e1007e13dc27880ff00ca01644d5937d0d6626bc29e8f191e9e17f47ad8f490f2e3cf24d7c025019e032c05e90450a6926ae00a8873067e0dac31a8025019e3d4429a887309ee00540438587023e1ae432c86832b4e071c4d587f3135d3d4627b80651e3a0dac31a80e1007e016429e84b51e9e3c7caca87971e353d3e06680bd066a3c9e21283fc8f2f) (q (ReplayFast.packedGroup 6 0x43442f355b3ab66229a934c24324d158a624c84971c21589e1a183cd2405206e40d8932ac4b20044028dc4922f0d8c48b8602ac4701c41515513aa26179ab10c0b9125619e2371c1290dc54b7e04292dea4d349a461f555f87be557ab0fc6bf0e855876121952eac330c4c919484d91522132b0bc26b0e01584e91985851eb5149e34985270cc1584600e802d027d58362be869cac0f15fc8e3853a8b57168c2d55603a8461ece3d98740abfb00c42ee50678bce419caa255fb8486488aafbd0670dc939766de88031cb953f61a185c129f957d6025813eabe3200c74754fb806253eaa95c5bf2a5557b63ac866723ed57ae2ea91e0abc7045c0ac55cf8f8e1faaae5c327064a2f4aae3c32918a957162ea910eab7f005454255bb8baa1eb2ad9d2310c9d383e72185931c1d4d2e1a1823d269556ae2c8858d1c31569e333842d1eb5480e09492029703569462d832917015696193832517b1568e2be853691b31d643f44807900e236424f55998b82193aacac01d006212faa3fc6c728fd529e34794a6ab0b0f6c5c783eb191555fe00f809d097242ea610c32505a90f861f083dd184153ee01685dd29f53e061f383df1f0155ce0ab83baaadb16442c98cb0aad314e4ab1c57d0afe47daab0c6c10eb61d0a1acc0c30d390d5e1ab83590065557e1e683e317553e067c08d10aaaf10b43f650bba1761562a9bc55901e616e2a8dc48d006554562c287eaaa1f12d4a80c47d0a6d53ee1ab86cd0f59539e11e8360a9bf08ec1b454dd8b06139aa6cc22d04ad535e04382d6922f22a448b54d380960282a66c1ff03552dc61218b70a9971e6c1b354c9805e007c09c46d38f9e1b4c3d654c380e205e2a4dc7a70f46526aa5cc2931ecd52c61a8954aa93709f4392548f900a2d9aa43c7cd0f5951eea878368a8b71734a03c05527ff01442f953fd86a21f143d653ed86a210729e7c7ff198d4e1e24b954726f3545449d53778b8239e62df8e78a6d7090c1208b78a6c71ff43ff8de8a6b304a42f1534b87960d829a4c4970bc14bee02a84c2a5e71264a2d52d98932475e8eb890f0bc14a060aa8624a2b7456c49d526984822e32932c4990db9064e0c9844d24ae197a920c3430f76203a911c34306c148763e783c0a41703d49d58334a40753ecac551f78f7e1fa28eec34307920d828ebc9392a89474e02680a8a3930d0c1e78360a38f1224ab04f7d87963df25b8c24117012d065b887ff168146661208be4a2b724442f44f8187962f8a751cea30ffa3e025b8cb710ff22cfa8a3c759085a1fba89cc5730a6d44c622487cb0fd944b624c921aa257120c2bd8536a25320143fb8a76a2332b1c88bd42d151d444e23187df14ed443e3e487aca2171f0439251018f9a1c9281ac329206942ee29d85730ab542be0ff8b36a13f034c22d509d896e50e27bdc10d02713a6e74d87f90fe6379274dcde70ffe3a6a462c8c50815397e7bd88010ff6397a7bdce5d0ffa39c273ace750ff23dea73acdc90ffe39d2848d09110061ffc849c8051d49424684887fd0ff637ba848ce09100237c2751ce05100a3a8a847d08f0ffa1ffc651508f99b620146565089805e007c09f5087803e097283ec7ff1c0516ae2d580d6a0f7122c29d506d88921f2c3f85067922224ea830c57f06264182832c7c70e49418616380310a75417e0f38113033141764b790579152242c1b1879d0bc5415607b85b8a08f16a435c5045aac614ea735c7d91e4139967328e6aa07b111c1df503ba0aa1e348284e658ec2399281bd03707ba0f245da503797c20f2c6875035a32e445435591989ccf1d743b38e6699c71d743b38ce2a05b00cc1ac902b8bae1eb25a0c7f31681402e07692e0a013034410b5001a85248ec94f4fe99fd237247ffc7f51b893fa63fc88031ce539a63ad8e689fcb200c6624ea79fca200c4028ea69fcb3f943fb87f51bdd3f9670588011be53f5e24b921a9fa73f4c401880519b13f4e651880119553ece392872b09cd3a867d9880510063a827d9cded1002380a3cfc3450f721af43cf4faf895a1bba7d6c3c92a153e9612986ee9f072db40958e709eeb077c06b4ce98fe61fec6744ceb9eea1fd43fd8cea9f031ffc6f64ea79d4e1fe46f74f7f917e474a7becaaf0bd13dee3f98dc69ef308bc18782c69eef20044028caa9eeb33a43f98ce69edb030405f82c7005a065a7adc7bf0fd908560ef82149ea3039c9ac4f4f8c26526a7a4c05527f93cf60ea926891170754445487d80be21f279dcfe51fad3cae076947a9e53076c901444385fa110a4bfc56512fd25f6073897c934b1ea44d24f1981ea4fb219dc04106753c5e14a95a49547017c5514f1383ae55a2788c3ed2aad3bae2b794d29dc703849c34ee181f252e276cc30b29853b5e2df95009da30794a6c42b185fa0ac24bcc0eb12f125c6074897092d7159c4b5496983ba25a24b2c2ff12c9257e030895e932308c44c8478380aa1e0a265c55f09950e460f583909d9f07ac7704a23807e288a761c30d23d93afe0f081569d7b044cac24ebb862e523a5f3c1f126952c3e07994de95ef044c9ff495781b6255a564c6fb14c521560f5885481ff1c2407f4ac386223b62558c1eb23ad2a963a49222953b0c3c8ee4a998df62022548c18f0cc12a3e03c807b285128ce06080c3058200c429b4a0b8b0a0c4c06b49eb8b02) (ReplayFast.packedGroup 6 0x262617a8988ab5f077c0cb558d836a077c0cb802128354c460769310a85706e40cc483780b620da9b7d2490509400e38a93c49dd3020c18780d69d9f159c23a84d4956f0b0c15f82370e9d2a9e0898ece9493076c9b74a1b82d6059480149f38d921d42476c90b11d9264eace83eb132627cc3fe8aa693e7264c00a8a7b157a1f6454f499394922adc774899328560faa4c9c14d1436261433387ed085a0fac3de801506860e5c45a88a92b1a0e0431b950b1436261433387ed132656bc21189f2ab5f0334065935eab3f56bca8554f7885a53daa77c0e500e529261f58ab7285653bc5218a130716289c77486372b622922a77c80507d550ae40289f4957f1b3ca154abd8042005c31b813e9573497413b4ab787d657a43fb83ea956b48940d54a1b87d6286c40283eb14de26143df87c314ea19b45264a7fa35a1bec8d44a578ade087494a4a398e9614da50dc7fd07d5279e3d487a10781203e1a2880e93973d0437d8f6287d70fac4e546fd868e10bc1ca43eb9572279c1f5801514fe1cac37e4a058f9e567a4f3c7fb15791bf637e83eb87d6295a37ec6fd157a005453f89e70e5a2ad24f3cab70dfa2af455f80cf019a1e1c50295db14361eecae987590d7a1c044a0893529de10944f34a05802a29fc502872d156a1af412089b3127a22c494f8a390716286c8ee8a56957f2ae437e8abd130a199c8fb87f5157d56e611286ee87d70fac1ee83d1157a2814aed8a1a8e431c84b504f2b85f23caa221c1d508853ba6adc8ee8a0c31d2c830433b81be0cea770c5091dc15c760858ebea95f00c4a57404980ba012228ac07d0a294f760ea93dc887b073c21e52838df653549418274a52b1bec94a8044ae3727ec950571980a6486409d571783fa5c12b8ac7bf0fd20c647ad571382464a82b88c7c70efe1faab87c12b25415c3602984beae171a2c35c570981ee4a72b83d245244a4a82b82c5c1024a178c91a9244ae070c34a5f57018d061ae2b7fc751153a1c92b7ec07f010a1562b7dc94b27aa1542b7cc151078140aeb52902aadef1e8c3d2811c941b29cc1ef8a0cadeb05ac0af8ef6ade71ea43d083beade31c7c3d654058cba198ca0281eb01ad40260609008addf014c09f56ed86aa115a6c8cd911c195bae0f181c6ad7345941478f5eab771f44add5635ac6a3c4678896b8add30d24a4056e787561eb2b72c2ab05a95b8e3409464adc3014412b55cdab863c84ae68edcadbf0ff48a056dd896a156a8bec4a9227f173c2f9513d8fbe453a7eccfd922920b3489f4fdfa2f644ec1688fdc9e773cec8be8fdf05a244f2b65c0852d95310621a843318815b6eb529548adb302ec0638334acff0634b3f55498ba65522995d32b0cc15b5e183830d0ea15b5618382beada70aac20356d183ce055a7f6d18f1fda0b448a74ee380863b8ab67c22905895b360f48456a83300b4a0c56cb88fa00cab64c34529fd5b1e18882c6ad8b1cf415956c3891214d2b60c3c1077a5afe0f68156a30f46147a684f5230d57aeaf596a2ad7b0c8c60d55eba05657aab25c0bf2c955aee18a8282ad730f9c1f78b90ad6f0c643c44d919b2210bc6a256a386925522972d2e50775467e7ac919f09ea4682b49c5db031a5a4cad18662ad27197432f8537031a47f273cce551cf2396a67ec1890cbd33b63e796a50f59336e67e8cda975710cc6764ba9ad462ea45d54f17ad263cd478b9136ad6b08f414f56b3847a4a7ab58c3c12d5f045c3d656ad818202fc22c460f8c0e183c116502b8fa240aa1a6c34d069e00cab52c3532d494d1e0279346ad570e843d656a98c2e5a9e30587acad3f03040618788ad275a7cb4956a586aa00cab51c43508762eea4e0c01513815a8618b8282ab7b3da4ade90aa99b7356c21d8d1087c30f8466d569f85320a2c7a0569d8fa2175c1aa87acad37524c0e356998f560ef2679c433086a33cab4bc3df174d5a567af904902d6446ab49d15f1e2e3d4ab1ad6351e220f8c5f15691ad220f4c1f48bb6ad2334441eb8be2ad1f352c21d8d0299fb10d42198cfcad1b557c5c783d317215a2e3e29686ad13043c08887acad0f0d541de568583c61162b41c217038d0f861f08df107ca2f6266dccdb173a0fac65156818fb246ca445c221111559fe2ed865eacfb30b41ee8e089f0356147c04cbd997a163465b567b8fa64242ac2c3e72b0959e62ec8536acef155ca09852523f142d685a87f90fea318a85acc891006319a50bca1706c142c685a8efd09ee42c2b3ac7930fa93436686814d1ba5350e3d887b71a8559ce31996718fa61ce283ec7fb20f959be33186a4acdb030405f845aacd7090c1208b8aacd311ec27556678d7e1d02b32c6330e71598e2e085bf1ced59862df8c08acbf25bc3ea565d8ffe1fec631565b8b8216fc6e556598ff6595e3ff8dc4acab38fc3fc8da2a88b1a0ca225653990e090c6734e419c821fe46d2565194de200c567564f8b5218fab26c8f311fd592e06186a4ac931fe44018e98ac8f32b44018ce6ac8b371c4018e70a93f527c6f24e558b82170c72a4a43802a290ab21c5ad0b4a035ab20c7cd0f5a165e3688596ac7f12942f9563d80aa1304b1dc03104b558e63ce864e91b3199c46c5637829a41d27c0cf812c6b3c4465656338baa5202b18d2af0b3558be46b8826946b0bcc51a562d81da1e3417c928eac57))) (q (ReplayFast.packedGroup 6 0x22747cc52e183920be43c680ed0ac21db43b8873b0fb64b8426b88e512024c442d0853d0d4e568c1c8802f1f1207540e98f971f0e0ecc0aa52e1839211b48fc86591f1207540e98f971f0e0c541d9845a913b0be43c685612ea2568c32c873b1f123d240ea81d31f1a3e5c7c3889d1f1e1bec145876d272e09c244ec78d01da0ecc8418f951d720a7444e973d1f211aa62378f99001a11b417c878d01da1584030883d10764b8448388d1112214f42d086a90eda1bc437d8f8f1e923e34a3e94eb1f211aa629e84751f3a11b439d95a30d523e8299bc1ed26cd4cd63f3845aa10707248418f8b266e044c0ad8f8903ae07547d08f9725d20304b3684530d0e108c109508383962bdc7c44fbb8df611bc2b784dc9b23513490448a1a66a118c0e788a09b13103c214921e9a7f1c2ca7a4d3d8a0a11e267ccfbb2a2133debb18d89085e34fa629cd3d1bf610bc6c34c4b9896342421d8d52989710d42198cf698935d8c21a843319f1310e30986090f5931066208c43189610ec6334c41988231242178c5299b7336c6c84fab9a0e10ec6a84fa79f4e0b3c1658faa9f4f3e9c1669082a0f3371c59f812b195930de31187ac95f35a94a294af3986e2be40948af2986f048c0928c36a0c7583c0b8816920f1416ea51905aa06340c483185431f3d40c62a2853f1f392d4e2a5912a96232d4c0948b1095e31fe45784b178252049458b4fb98b8251043264cf5886610d467a4edb9db6081c0ff8ade9db72f640fe8ae69aef1a8481880d69ae704640cb4bab886a2eaa693cd271ae610bc6e44d2d9aee34b42178dd89dab2e449b58bda951b570cae68edb1daa058c7774a65803a00c42614a558b96521a523ca8d086628b24ccc99913b928ae2e081250bc526664cc8a6514aa291c5158a3b8556021403f8083010202347f08fb90a3205f451d533b93a25e9c4e6532b896a5bf24fcc3e707da27e285fc01900520972535c7ff0ff629aa3d9c5190f661932818c0c9018a0214040932aa03b0b3c1669030a023446c0b290a29f7b10d47de45178a2e40427e3cfc7217e069c80e50cb81920314a7c86350c561a7280bd6b326765b92809d017095a5bf27e4c1a71f913b1eb028ff09d8b432c8094ec19d8a5ebc76082cb1d8d5ebe16682cf1e655eb606380c508a54c1e041808108924fb27a5c5f1098529ce539880315a53cc645e920892bf257c9838f129d8b3b1479882d11e955eae018802f06b5089625a8225289d5ea63ec9074af4f020c042938e9f4b12ec7d257a58d9a0934a2753518d1e4d429c1c8031959335e3fd8caa98f70684bcc4c398cb22492139c21d051e09ca60ecb9d19ae08fc61c481980aa4e0c261439390320e4a5b8cb7118f608f460e57a38ffe373a4a2c79b06c1206640c8944ae8f152c0799746a4bf497c36e57a19b8e1fec6e2579f85ea09c2bcec01304e1386e70c87fb1c355e6e2a79414af33038476785412bc15e5e11495e8af2b2d5c0948b1496c703b45b157938556102abc8d10109c21ce2bc7c6cf0ea10af615d82bd04b5585e3dd9616ad6b4a8cb5a578d8d9e5e2e3ba8750af1309041e583432a5d5e163929785075a1eb2bc3c60d23f55e1618a956aaf0711440ab57818912195429d577f877a0f040f696b12a96055abbed4e505815dee9248315075a0a02815d02b00655c0e2c29702aef31dd48fb57778b0a15f4a0757758ba65b0abb9c26b068e0e52bb8c05b00ba018477f576f83a6072c777576d8d560822bb5c05b01ca0bcc05c527d88c60bdc93e57678f9a55f6305956aaa0b47dc9ce9232a62f11c428f957d093d206e2e086bf09321b7428c881aa457486c2df922aa18b170ca824fbbaece3eec0d390c4913f0b4406f8879113e4c5abb4c10d0222197abb3c1a91f755d960d481a31f6d5a663d19698aec738046aa843b1a155d8618a8280953315bc54c522d81b601ca864c1cf01d620f280fc1030f0a16143f6501b86260b1a37ec7bb04d61bf27e8c57509d93efe7df81a703463f427dfcfbf03524322809d0131f353f367e68f8ea02740a40d2901a9f9b404c0d2901e9f773f340d18fba99bf30945d282431715323e35e922c988b08f411f8cde986730cc647823d188930ce120823f18652286104886d11415d7ea0c8138aebb0a1c14183a924915d6e01584c0aeb35a2409c5757820a060abaad4e5057d5d4e0f4841927e1490e3da83e50faa490ca7357518afa55c2ba7c22f261d5d363228198ae970b34179832cae93539490f57478ae616d2ba2c7090f595d0e05f80d30b695d062b99500963f006c58f573f868e1022b7ac1eb032d57460f7815a9db705b4ae84a1b94365bd476d55d183e6570cae895cca4a701ec03c8fb896c70be49298f2a91133e4c7c688891f212c7e01784c0963b2c743fd8b1e968b01ec17982cb24a90cce179833291bf237c4184b3996c6081c59c466b969a2d1c3358b44ae7b08bc1878280a6df4dbc143811701a20552b68c1132da15cee2bd848309dd5ce6006801324e95cde10381ff16615cd62b88772ae6714b433157318d06197ab97c10b02b15cb618b8286ae5707b40ad55b7825256da967c0e5259e01cab94c343079e480ab93c05504bd5c963d3865f0cc6122cad157238f921fa434797218afa14d233bc67701715c7e299865cabd30154b6545b78a9616daae9c68f2805) (q (ReplayFast.packedGroup 6 0xc04abe5813a78a3e629bec95325a3142c7cd495384123e7c38f8f8f00be072406980d10ac260547c381ed03ce07bc0f08f971f123e847c5830100f21aac0759289017224c447288cd11fa3ae427b859b26fa4b447d189530de21e1c3ed850f1f3200f4818883712e609acc09537d8e3e3e3cc0a8f8703da3e5c18081c903ce3e2403c82091f3e07847c580eb00be3ae427b8561251223949be86fb30463e8a9bec80909ae0a3c14a846f1f1a3e549be8f98b04760547c381ed03de034c06886f10f0e3d6c39b5821807a3e62c0ec4f327356056c0a97cfaf9e3e2ac0ac2091f3e158438f8f8f03be07940f18eb91f123e847cb80e70bfa259a104ceb9041255f6abe8f96841360747c381e11f16038c0f38f8900f207bc7d0871f1f1e0c0402f81c901a602fc0b885111f2a16e43ec86a7302a3e6c2b680b9126221b4466892b1136607c7c9829312e2118c10487f5087e05f433d581f81a24f22c0ec0d3017e05942889819a5b63e2ac00c2dd27d155f60f181ed259a3e2a9d3d4e5058d1c86163853b07fe4e9a072c0e51d711c7e75c872103c23e2c068913f02e23e8c7ca83a7050e600438f957caf3b1c5414147218e423e8c968d13f1d711c86968872129133ae4966c1651f0d1c86113822f1f2208c43908f8b03be078c7c4841d1f2e100c9638b779f223e347c982ef05962dda390ceb90e423e1c0f08f8b01a205c47ca92cd074e271a390c0d12f3a0e0475c913f02ca01c47d18f8b259a077c0f2822729c252247d087210de23e6c52485fd0ada212c47584daaf3b03441408227259a3ae2bb3c1eb0fd94b46068930ea59b3e3414c92c71f2544fe89f92cd1f1544fe068816502e23e1c7ca913f1f1e0e9c1439767300144fe069981b02ca3e1c0b88f950fb260547cd80e30392016c0f68f97060a079c7c48079017224ac41d892d251221e447281ef1f421f7c96897350e765e742fa913f09e2254e287895309ad5e7677584dd00e25e7289fcfa11f12072406986410c7e1a9c37a867b0c923e7429d847d227d60562858615282e139c31f9811890a17ca968c6f10df64b447cd52cdb036016c06881e103be07940f18f871f123e847cb98151f1e6044c0c83050fbe01e40e480d3107a259c46885f50bfa1dc47cd86f12599606e2b785710aca15ac7cd8fa11f3e3e742839786b02b05947c5805d01a26054c0cc0e501ce3e4c9e48f9eb02f17f426d581583c63e5c18281e51f421f7c2b881df1f1201e40e480d1017220f446688d130221dc4378828729d60e04c09c4431f21604606980bf01a247b47c9878d1f3e603e28892dab01b00347c884dd0de253aac05d73d00f63e42c04c2dd0671601e1c08280b00b039c41b580387363ff2bc0c7512f01579e2c184eeab2707b40ae465781fe158418480e709ee195cc018035007600f47c68f99044e1bb4ac9465780c2207441088e109ae1bc4a758283050e3e44016823107660ee43d68f972f8607240ee81d51f423e2432b95e71561600e27b80e70ac2018418488f12da23e2403c97bb0de21c3c26b8fa311ca60041d98f97060a07549445801850200b40ac57bb861253a414397bb1f195ffe07a9320affb157c238851eaff71bc4bfb8f9f061e3e441848f93062e3e8c02e82f101aa0304a7197c3125a2394bfc87730e7a3e7438a8f9b09b61374278846f29ea16d2bfcc0d501a21f6c3ef8fa10d621a8abfbc30f1f2201ec1848f93062e3e8c02e82f101aa034407685650f1a20f441a88d110ae1db43b8873d0fb61f7c7ce8fa10d4a191432c8f8929121386201818687873e8c3c6856501da1bc417880d50bea13841e18f8700ba0764bf98f8f061e3e44a71892d0ee21f7cbfac60d1f415fce0ec805d071a5704944927710f2003c13b55c18012002cae057f1862a58147c743c389ca0f0abf7c07b04425fb6b079588afd70bc4184830b1f1e3e5c110838d2acf09dc4239566a0171e348054b7b85de0b2c14c8b7aafd33e1cbf3c3b31f2d5abe08a96aeafcb087c17d828f04e15f8e9b68fa2afc33ae4befc0f51ff95f760b297db82aa3e1abecc5f50bfa5ebaa04c1db03ae07447c38f8928123e2abebcf8702d23e52beac61f1f4147a62b191e8afa714247cf57d183e21f9c3a5966eaf9f059475c57cd8e760b1abe5c6f10f0d5f2627b97c78d623e7abe2c1cf05ee24c2be1c07b05fa4a2297ec2f505f63e4c97e8f90af830e6cbdfc5610abe15947cd8f9d1f465ef6386973aaf770a6c1478f95074e3e3abdcc29d01fe3e4aa41d31329055ede22f81d91f2a0e9c7c357b583de055aba7c2f105e60bd417c8f911f1e5d3c7d157b39f260a6407682f90f1a53ac19782cb1f211aa635485a0af630e6c75c88a5053200ec47857af82ba3e1abb1c3ff08b9254e2378f9891e3039c03948a589ee3ae2199d6051f1e089c07688f111fa2344452895311ca24b42b7806109ee168435486f129d653847c8831529c63e5c0ec8f8706660a141d38f9486670a7422f83328d5313dc2b7895925c6136c3548f9d0cde22747d04a1980f62862ba0d4711f11583e1498eb8ac0b3ae4ad1c0ed06060a4c27b8a98aa231524ba054f58a923e62a20c65924210dbe17a927506de08847c6939795863e42970c1dd03aa3e8432c8f88a4c300040059260913b1584970895311e2239447e84d7262211b4009846f0a7a) (ReplayFast.packedGroup 6 0x15b42b48f9b1f3a1c6eaf39815186d11de2398f9b08ee159c7ce44738c3e579a1dcc0ad057a044c7c481d505ba3e3c02f8079022e0454057802f017211cc7d083b90ac2157c7cd8f9d0c3e4f9cb9d43b9805e045408b80ad02263e240ea8079015e0b747c7805f057a02e40138021041215742398fa110f600b47cf931b1f263ae414983b91f36159c7ce84770de2283c7c8874b2b0d11de3c287870e8e1f843d644738ac615b47cd83b9a7ce5f4cabc42bd8042009c10480d926fa035c2bc8f9e815b044c7c481d505ba3e3c05780fd0042009c01682091f460af406c937d01ae3e7c2ba85770ae63e6c7d08f9d0df61f7c32480ad12aa23dcb9a896b04031cecac38f90815b4df47cf85771f4215cc7ce8649015a216c49581830cf606843538201240e3e2a15ecfa302263e240ea82dd1f1e017c03c80af0772118494488e5057a17d430a8f9b0df63bac26e801324ea0eae0388eb8857b044c7c48079015e075416e8f8f00be118441e88f9107624b492e802f057a3e841d586fb1f365cec27595671f3a14147cf864909963e621d5c7df05ba3e3c057802d04125cd439d95871f2223bc1c0815a857b0b747c781131f1201e40ea8461005e4f1c7cd86fb057a3e5423982951d710af6ae882dd1f1e1bec02f81131f1201e405781d51076497408b8115003600b41c083ab11de09dc93987ad1f220874b0795871f1a3e4c36482bd296d118608a81130ae215bc2b58fa11f363e7490a973a877308241dc87cd0f9e056a1dcc6f11f46044c7c481d5085a0b747c7805f00f2045c08a80af01fa00bc00d802d0f5a1b3c36395871f221074110840307720ac415a82c90e7a3e7423080b91432216c0c3825b0c8a3e348fc823f1f421fc43ef8d8688c30454089802f0042009c104855d0ae215942b785371f423e7c7cd85ab242a4e021dcc079015e03f4447928b10b620d40c3856f0ad619147cd92111f390b760898f8900f2045c08a80af05ba0e041dc83b3074e1eb47cb8f9503aa1c6c7cd8061294602dc3678fa308ee3de42b78f9108065ee441d88cf2682117c230957d1f255ee67bc8f910042009c10480d926fa035c7cf85731d723e74bdc873d17911c6e16e8115022e0ee43d6802d0e360a0a391c71b0e461eb2c13c5232f9b0ffcbe657d18412056cb78c7cd2e89528e016828285bb00b414040af815e0bc401682dd05014bf67898f9c85bb02bc16e8fa3060a3e5c1d983a31f0e3e5438cc1691d7111de1aa8113076602c216ec0af05e200b498740b78e325bc2058c42108ee1072057c2f1005e006c01080271f1e0c0c18082f51f463e5c7c980af1db23e2c75c82dd06ae02dc3c280b11a7d02de7c782fb1f220c047cb82dd083200bc013802100360d5c05783031f4600b41048749016e3e8497e85d7205a188408e52fd8fce5f442ed86a4816f3e3c17d8f9106063e8c3a58f9d0e760c047cb82dd08323e241ff82f51f26009c05780211db23e2c97e8f9f016e02cc07e86ab0c923c4c42f88f9125e148c290867908ea528c2fa94171f350b767c782f51f26082401382f1015e3ae41808f9700423b647c582fb1f220c0c7d1802d058e114ca1e8355304a02c608b92cc815f3e3c1808f9705e20824057845905f63e44180840f1f2d02be1818fa30afe3e742c18f9b08ea16147d082fb1f220bd47c983011f2e02c405782f101fa00b43bc82c1058e0b741ff84191f1a3e2410e8f1310b2203401d8eb8a5fb0c0c7d182090af24bf2c12c7e30e921eb2473c7e90f421d3a124c2f10ac6199c104833f074a496c7c4815b01fa04542eb85f50c2a185c7cd87ad09ee09247ce86491d9e238c473885712563c4c33f83ff0fb61172124d25b005e08241d2815b067e0bc41249815304747dc1fd58158afe1d1ca68580183ba420c1d28f96af7708240ab56e782ae3e1a118d6e7046208cc62156e780625b1628584eaa3d307448f455678a124e02a4dc35329361b4aa77c3030bfa1becab354e98aca0c1494450c99f2e07647c381d51f12073c7c581b727992a8e2b786fb09ad195e183980084970a4ca7740ff810a15f45518fa32d8a3e2c7cd8f9909e2082475c86570de21bec7c794e906124bc407f805729d626bc141802d2fc25e041258f868caf11bc2b0806109ae05c40b288eb1f2a3e1c30886572ba25b447c783a51f120c0c7cb807921915b1610480f5130d2a8e7cd8f9909e20c34551957da3da3e2a551ceb9154605947c380630c224b04ae8801b005e045c3828cec954700f4237856100c24df44b9936d1f223e5c03d81cf05fa20dc41a81651f0e5eec9608f8f01fa2a8a9bdc355022e5b9a94ed37d0b0e3e74818855f0b354a1e186929ca27f13cc9434ec385fe5b124a9d2a71f1d1c7e92e88ee84133ae438f82091f3e254c7cd80d309f23e649e2870d227e3e8a38fc2091f3e1c7c2b18fa103de0794be78f868e3f3ae47618f8b0e3e01e47c481e725991c7e38f8f8f2afa254c7cd913f1f461c341048f9f26fa4dec38f8f8f039220cc14a8f950a164b2a761c2091f3e4df49bd871f1f1e07240ef81e31d723e247cb8079060220cc149913f1f263b0c7d1537d81ce3ae29bdceb90de2254c7cd82091f3e1c7c7c7805f0392034cc0a937d09d2252c236847b1f3a3e6403e94a3007a4a2441b88dd052a127c7ca86db26f5605638f8f8f2afb))))) (q (q (q (ReplayFast.packedGroup 6 0xe3c06c80ad1f2e0b747c781131f1201e43c4836e89c319d47cd84771f4600bc27085710aca3e847cf86238c3e559a270c1131f12072c3c484e11f3a11dc7d1838f004e0084104838701ae036416e8f8f00be01e405780fd005e00b405c883b10b624b43118a190ee63e4439d87208f1319d47cd84e11f3a1bc430a973a8c47044c7c481cb00f202bc013802104120e1c06b80d905ba3e3c02f883d120e19d47cd84e11f3a11dc7d18115005e1f6c31186f10ec25cec274921509e214247d089791f3d188e16e8f8f00be044c7c48079015e009c0108209070e035c06c80b910b619d47cd84e11f3a0e3c0568f97022e045407e802f24e628641c08f9108ba0ffc0c386450a761d343d686230e2213ba33ac4e11f3a11dc7d1838f004e0084104838701ae03640568f9705ba3e3c02f81131f1201e408b80af01fa00bc37d856f111e3e2c0e580b91076222c939941f24ea216c4968fa111ee0e04009873b09ba1dcc33a87db2ec6061a270c4771f460e3c013802104120e1c06b80d9015a3e5c16e8f8f00be044c7c48079015e03f4016856b09c21f6c3c48f9b0df6223c7c581cb017220ec4458a1910b624b47d08f911e265f343b9488f81b20e6c4528a991d711e262708387022e0454017878909de1f1c906478989c21f6c23b8fa30ad6009c0108209070e035c06c82dd1f1e017c0898f8900f2045405785f5242a3e840eb8649017224ac33f44e188ee3e8c2b58027004208241c380d701b202b47cb82dd1f1e017c0898f8900f2045405780fd09c23e6c3c48151242a11747d083ff03ae49ac789478989c23e6c23b8fa30ad6144c1c78027004208241c380d701b202b47cb82dd1f1e044c7c48117015e03f401784ef0de21e24b378fa089c311dc7d182dd1f1e1bec447447788ee0e1c3c38209022a045c0568f97119a13847ce84770de24f9c4478f9a89c31d1c27087ac919b11dc1c380ad1f2e045c08a8d3f2d6d223e1c78027004208241c380d701b202b47cb82dd1f1e044c7c480af01fa159c3c48fa11116072c7c5839b114a202475c488b80f249cc1c093368f13017c03c81d724e602e41c0885b08ba0ffc7894477871e009c0108209070e035c06c80ad1f2e0b747c7805f02263e2403c8117022a02bc07e802f005a1f6c3f187e70f5a3e840eb864b1f3a15a432480b9107a216c49588f91e2619fc1ff85f508ee0b1c7c88a190de21e1223bc73b0d9e148caf384751f350e3e1c38117022a00bc1c78f9b0a1648021c7c027004208241c380d701b202b47cb82dd1f1e017c0898f8900f202bc07e802f071e3e8c37d960f0ade3e4c76c80f91d723e2c7cf829503963e5405c883b12fa0e949d7885b125a3e741ff966d030e1f6c32287730e7614ea1c7c02f0226045408b8387004e008410480d705ba3e3c69f847701b202b47cb805f1f1201e405784e10f5a1e1c3f38fa103ae20f447c838f1f3a192e3a388f689c31f8c1db845a871f11d432485230e761e121c3c0ad1f2e0b747c780c3071e0e1a1dcc7f50cf50e3eb078f931d720a547ca93af08420cd21c3c2dd1f1e13841c78f9102263e2408b83b91f3616042bd85831f4219947ce8fa303ae192439e8387182d0ee63258f9f05ba3e3c270838f1f2215740568f9700be044c7c48079015e03f410483b91f4616142bf8fa11f3a075c32480b91076216c495925d1e264bfc1ff838108ba1f6c97a43b9844215740898f89015e011437d887f143223ac0eb83b91f4211d42be8f9c8c9713841c78f910aba030c0568f9705ba3e3c0898f89015e009c2ba933f0aee3e6c7d18fa10df6075c50c44e184124df47cf8eb901c610fe9488f8a871f15740568f9705ba3e3c0898f89015e0e3c0eb8fa10b0a16042bb8fa31f363e7c75c86fb114a202414a8f95074a420a1c7c55d01860b747c7805f02263e2403c80af017220ec944883d10b6497447288f904023e8c1c7857b0ae63e6c7cf86fb0772004c022960f067a3e4a1dcc9591d710e3e0898f8900f202bc2ae82dd1f1e017c05c885b107a23e41008fa32512239407e802d1f3a0e1c16383ff1e263e842c085771f363e7c37d92e31d710e1e7ce8fa30aba01e4057805f107a23e494488e5107624b439d9449070e19247d085810aee3e6c7cf86fb08ea1db426b858f0a3d0e1e2ae802f0036148c290847508e214f47cd8f990a0a1302100c55d01fa00b42c185850afe3e6c7d08f9d0c923c4c23a9826815b0b747c7805f02263e2403c80af01fa00b40ea80ad057a0ee442d83870aba160c2c2857f107a3e6c7d08f9d11f219247898475080608042914387815a045c08a8d3f0772216c05682bd02263e240ea82dd1f1e045c08a80fd005e00b423b8955070e3e74447958723f23e4432284e0870f00bc056895508e63e6c15e81131f1201e405781d505ba3e3c02f8115022e11dc41e88f90772233442d80fd005a11d444595870f123e443ed87e108063cf422187ad030e10fc1c783870d76192c4a8886508ce06c2445c05f04121cec2918645186e1eb43a4888a986f1f8431086a492ab02b415e81131f1201e405781d505ba3e3c02f802f022a045c23b883d11f20ee442d80fd005a3e844aa8f9d0c923c4c2018f912b0e1d2439d87ad0a4611d47cd86232bcd25567c4888f11ef197c29d488f80be1cec3a5888b91163e4223bc4771f42) (q (ReplayFast.packedGroup 6 0x9cc7cd805f1f0e03f40108027041203649be80d71f3e15dc2b98fa11e523e72052c02d01fe02b407280a51f2502b607f8331005a137c187831506123e447cb8f93015a1c8226fc0ff294510f62bb86b10d390cc61398f9b00be3e1c0108027041215bc2b08fa31f3e0c5cb8497ce81ff00b407f831505020e8c7ca805f0e323e1a07fc0ff26fa03947cf8f9306124f2207fc6f11f2e1c2438784df04e63e6c7d1856f00be05ecb7b8f8703a601e402e80af01fa00bc00d8021004e00b4104883b107a49dc46788eb0bea17f47d0871d06623e4c98d92a51f3e0d5467683bf1d7247543ec92e30c7e3e7428780fe8663017c7c386f11f2e1c3c7d1870909be01741398f9b0ade074c05780791076233c07e92770bea1c742fe8fa1125a00b43908f9103020ffc15f8f7905921cecbbb877304e63e6c2b7805f1f0e074c03c805d015e08243ed843306621e34be386a2830309cc7cd805f1f0e01e40e980fd015e49dc2fe8fa100ba20d442b843d03023e2c0d0932c8e4309cc7cd805f1f0e01e40e980fd015e49dc2fe8fa100ba20d442b93a30806068421e932d1f151c760e9830f2fee3e447cf97f90885137e1398f9b1f4615bc02f8f8703a601e402e80af01fa00bc0168209070211847c980e505025cf441a883b107a03547c88857125a23ac20181870c8a1d4429d8f9d08ea1cf478984dd0ee63e842fa93e484e709cc02f8f870292017c7c382730e423e3c1c68f971d721c7426f86f1070202bc10487230f063e4c2298421066d1e0e05780e50e3a137c3788eb9052628647c8805f1f0e09cc1c68f9707020dbc03c97408e470c2c1888f931f2203941498a188e431c5426f471d9d72157426f82730702017c7c3802f00360084013802d04120594c0d8f8b1f463aec38e87171f1e0e347cb831901ae114c81697c08e3715943868fa28ceb3e5ca468f908c47017c7c38021004e08249ce80f91f2e4bc41c68f8e89bf00bc26f850b09d1137e139838100be3e1c017802d01aa030c1448f8f071a0e147cb8f950a1613ac97497ce84e7017c7c380af01fa00bc311855d0b0215ec2ba8fa11f3a3e7c0ed807d26fa49dc2fa96c50c4616047d0805f1f0e15740ed85751f3e4df407e80af0af63e7403e92770bea017441d925d0de2137c75c81691f2a1c543ec8f8f0c7e23bc13a82730ba23e441498f8d0be61e0c7c946239d72188c7cf850b00be3e1c0b28f8b07364b6a311c02f0a16139cbfa937d005e142c27486f109ce175c2fa805f1f0e02bc07e81db0ac649dc03c95c11f123e3c08c872289c3138403946218526092c270c00304dd11de42388ee88e75f8406b4461861200b4c0343878b0215ec7d086491f390b7693b80ad87020a12036c85d119e224442c887904420e34158826f06464d0202fc0af01fa00bc0898115022e3e2403c80ad05ba01b47d1830d06320c4c18b8f931f2e3e447c780e50806017c1c384611f3611cc7d0871b1f3a3c4c2b4926a88c302b40368fa3062e3e3c23083131f220c347c9960f25fe0e04104815b015a01b47d183171f1e0c4c7c88221015e006c1868f932c1e017c0898f8906323e5c20180e5022a107416e8079022e03f40168b7708ee061c42e885b112202e4158856d05923e8412d8621271511de056806d1f460c5c7c7830d1f26583c1898f9108c2088405782711d72017c07282dd02263e2403c864508ee207c41a85670ac2133c7ce8f9f04961a7cc1044778c8a02b40368fa3061a0c6408a8113062610747c48f971f22100c00d8f93062e3e3cb078b77044202bc75c80d5005e00b494588db05620ad4164873b04b614ec36d86ed1f3a3e6423a851909ea00f424f4461815a01b47d183171f1e017c0898f8906323e5c1898f91080608841868f9301ca0b7406a8079015e03f4017887710f24a2c42b9289056a061c2b3873b08ed0e1e0368fa3022e045469f406d85ba02b40898f8900f2045c08a80af070e3e4c18484e100da3ae423091ff1f3511867c7805f041215bc41a937d01c610fc7cf406d89c221dc05683871f260c247c7805f02263e241838f9104420b7403c80af08c220d43118f9b008a01b475c4623815a0e1c7c983091f1e017c16e81131f1201e405784e108c220d49be8f9f01aa00bca8144e182263e2405683871f260c2c7cb83071f22100c1848f8f04420b7406a80af01fa00bc9458857056a061c39d873d08ef191429d8f9c870f044c7c480ad070e3e3c18a8f97061e3e442018eb9005a045408b8477083a13847ca845f1775138608a8117005a0e9cbe8828488ef0a747ca83a7050a0e3e3899744870f583c07283871f4215c475c82dd00be044c7c48079015e4a24472883b24ba08241c78f9b0df601149398013070213742fa815a871f0b740898f8900f202bc05680d5022e0454017838f09e248021c7c833106e1bc401e9812870f00bc1c385650ade3e7c3118f9a870f039475c82dd02263e2403c80af015a03540178209070e3e6c37d927307024d9a1c3c61f09de139c37884f110650b7605680d50182044c7c48117022a00bc01080270412075c0e581d51f423e2c7cb91f51db20c547d18eb91f263e3c16e8f9b2b464a447cf40ad82263e2408b8115005e0e1c33a8f9b015a075c7d082dd8c3e47fc27740ad804e0084104838701ae13847c5839b08ee3e8cbff8f930aca) (ReplayFast.packedGroup 6 0xe147c5846305ba07642fa86a50fb6053422043b5808a3e241398f9b0c8a19644b58f9c870b0dec1878f9100f602bc1848f9301ca017c7c3805d062a3e5c0ec883d11f20c5c7d180d5015a3e840228f8904e63e6c1c285f50d660af44928f9d0c8a25aa1c2c37b06123e4c072805f1f0e0c547cb81d9061e3e4403d80af01fa00b416e437b808a3e2408d802f00360084013802d05020a0c3848cec866316143f38ed0857b15f461c418b8042009c10480d926fa035c2bb8f9e815b00b40c58f8f057a0c54c03818b1f1e0af418a805f1f0e076c1398f9b0bfa01147c4811b023202bc07e802d1492212c47580ad24ee01ec03e800d1f223e7426e84190de23de4144874d076a1eb2056c02d01590af60c58f8f005a3e5c15e833101ca3e4c18480ad815a1bc414143319f2e0cc41398f9b01fa017c7c382bd1492212c475884503163e3c0ed85fd008a3e2408c805d015e00b493b97c3001a3e4426e830f0de206541448fa3077e514c3e587df15550cc61398f9b01fa017c7c382bd1492212c475884503163e3c0ed85fd00ba02bc19892772f866032198c0451f12046c0728f9306125d7437880ac857b062c7c784611f2603941c0805f1f0e076c1398f9b0bfa199c0228f89023600b4142828106f65fea0c5c05f1f0e062c1c683851f2d062e1988f9304e63e6c0c58fa30df60af402f8f8703b617f405780fd015a570493b438586623e4c1398f9b03163e8c37d82bd0cce017c7c3820907020e147ca982308b50af61398f9b00be3e1c07e830706163e447cb838d08ee29220c5c3311f26017c7c381db04e63e6c2fe80451f1202bc07e8209061a0af40ca927709be0e041c68f8b1f2e03d4229818b041d06560228f89005e00b403d807d1f2206547ce44df80be5222198c3311d7111ce3a5901a87571becb07806c8663039402f8f8703b609cc7cd85fd008a3e24057802f005a0a4c03686fb1f460cc403d807d1f223e7418981958afe1d2c16381950a750cc602f8f87015e076c0b48f9504e63e6c2fe80fd24ee02961c0938480db507cb9c84dc808b09cc7cd805f1f0e0174057807903a602947c784731f260cc407286f1008a3e842fe856d107a23ac26e80132c1e49d2022c02708e63e4c0368021041203941d580d700be09cc7cd8f87008a06062b080fe808b01147d181811f2e1f9c01384731f2601b4010820901ca0eac06b805f1f0e074c03c817b00ba02bc07e802f003620d442b84df070211741ff8357030e047432285d72c95137e03c80a51f1e017c7c381d308e63e4c07283310de202bcb079272830311cc7c980a51f1e017c7c3838d030111ce0228fa300be3e1c010802704120c3415e8473075701147d1805f1f0e074c03c82731f360174057855d0afe16142bc883d1f3a3e847cf88eb09bd0cc60228fa300be3e1c0e9807904e63e6c02e80af1f2603941d5883d11d60cc42bf85850af23e747d08f9f09bf11d42fe88a509a90cc67c980e500be3e1c0e980af00f201741d5883d125e20d494580a51f1e0cc41c68f97070201b40228fa304122f9c7d084df1f22116c0528f8f044209cc7cd805f1f0e17f40e980af005e08243ed867f0c8a19247ce853b0e764d7c15a44df84e63e6c02f8f87041201147d18f9300da0cc41c080a51f1e0e347cb8be71f4217f4013802101ae03940e980af00f201741d5883d125e20d442b80fd005e137c3ed867f0c8a19247ce874b0a75137e104969f08ba1d2c1ff92fc8757017c7c380a51f1e0cc41c68f9707023e4c03680451f4609cc7cd82090ada4cd47d043319f2601b41398f9b00be3e1c010802704120cc47c981811f2e03940228fa300be3e1c0e9807904e63e6c05780fd24ee17f4100d36d1f41060603680e5008a3e8c0528f8f00be3e1c0e9807904e63e6c02e80af0042009c0168209075620d441d89670e42060442b88f3119e17d42fe8f9107fe3e8410082c701ae1cec3a58f9d08ea148c322964b0d3a1f6c359844108c63e2a1d5c2731f36017c7c38021004e0824198c55d0ac2035c07fc39b2f9d01b607280451f4602947c7805f1f0e074c1398f9b015e03f4017820901aa0c641898f971f220e34201806d0e42061c2b685670ac219147d08f9d1f3e14ec3bd86b1253501160528f8f00be3e1c0e982731f3602bc37d856f008a03fc7c980e506623ae41c687231f2d03fe02280d504e63e6c0528f8f0df6017c7c381d301fa0824183830b1f223e5c11097eb08060e34a7785f512ca0cc47d0887726fa215c7cf8f15030d01161398f9b014a3e3c37d805f1f0e03f40108027041203fc02280d926fa02b406b8f9f071a15dc2b98f971f423e749af895e808b09cc7cd856f014a3e3c37d805f1f0e074c03c805d015e20ec41e925d11d60cc41d58f932c1e0114009814d09b90eae02f8f87014a3e3c198838d1f2e09cc7cd856f03a602bc03c805d107a23ac41d892d106a215c07f86fb01fa00bc104845b08a61f6c1ff8773030e1cec3228eb9067a4f240618f9f0a764b8c7ce433184e63e6c2b7805f1f0e074c057807900ba20f4475883b24ba02947c786fb021349cc13b80130756135a07fc2731f3615bc0528f8f0df6017c0bd96f71f0e074c03c805d015e03f41c08355078204741e385bd015a20ec41e927724e6497447585ff2c1e09dc009821d0212135c4409622815b))) (q (ReplayFast.packedGroup 6 0x3e4441d873d04424d1233fc71f0cfe3e42390d0831f291c7e38f8f9d1f363e7c4a985ff1d724b8c471928b04420bec4be93151f464324761830b25891c7e7cd8f9f0ac23ae427b937d0bf617fc02d8021041202149788f8f0cfe3e4419e931506163e8c7cb90c92f86239443c84db12ca17d438ec381071a5eba38dc30730111c6627b88f08d47560c7c345ffa54e3e3c37893151f461bec7cd850b129617fc7cf8ee10a0215622ffc5ff0cff0c1c19e4623afba3e2a2ffd3151f464a9c7c786fb1f361bc4285894b1f3a3ae47c8856b1f324f142fdc0d5067915ae39e85870ad600f427c9031262e1b6c39945f7a4920a0a270c2cb065d137e3088fa089a70084bdd447780420824ac14461a5823e821c2c56109e64d4a056cf9b1f1e0bd4030937d0aba008410496051f4615fc2c28f9d1f4201f423a88a5015a20ec498928924ba207447284d52fb20e041c240ad804208240ed8f87015a3ae476788e911d64974412827309c110060e88f8a876b3e8c2bf8f9d0b0a3e84452847500fa086c030937d0aba00841048263044e08bc7c68f9105e60b2c1da883b251228d444888e528fa135426b873f2fb217ec2fb85fd26023e1c20097e6876b50241d0c1db03ba5fa2118c2312f390dee9be8315061e0c5c7cb8f911f46076403d94e885bb008410480f504ef3e2cbee827582e23e541d392cc84e70e040aa426785260bd4072805b0de2498438d8930842b1b24377419580760be40728a9900e63e3c40e8065252e082417c947d15323e447748f8e831b01f47ce414f82ae055430586172d55042675c8109029e3e2c0108209031a1c1438581652fba3e1c1d096a702ad06369f58108829f03dc2bc980e821314442c3814f073604247ca414f829e3e520c5c47b1a79053e2bc85b90d6e04267c581711d7102be18693c8815b008410493988157115c7c4405f83a2533a022c0f9250d0086017805f1f0e09cc7cd80451f12046408d80210aba15bc2b685670ac23e8c7d08f9d1f3e196429d87470f5a1f848f297ce8043017c7c38021004e08240568fa10156053c7d1858501ae03fc05784df1f1502be1398f9b05ba3e3c45280270042053c7d180ad1f425c0c7c9818d1d722624378805f1f0e02bc02e81090156062c0ca937303b24db47cb418d829e3e8c16e8f8f015a3e84010802709be3e2cb818eb905263e4a0a7c05f1f0e5f3c055814f23da3e4a0a7c2731f360b747c786fb015a3e84055818b0212017c7c380af0042009cb07806d039a3e2c98c8eb92b463e7a055c10905ba3e3c1398f9b00be3e1c057818d015608547d186fb2fe63e5c18583111f263e44b0797f1141e3e7c43f88eb29aa3eec7ce869f1f3102ae06a810905ba3e3c0568fa104e63e6c02f8f8701fa02ac9be80e51f3e3e4c311830d060e053c7d18f9110921bec38f421582120b747c7805f1f0e02bc07e831906263e5c7c881d9071a4c320c6c10905ba3e3c0568fa1008a3e2402f8f87015e03f432c8f9d00fa063410a8fa306323e5c0ec92ea842b06340228f89015a3e8432c8f9d0c8a042416e8f8f04e63e6c02f8f87015e1becbf994db1f2e1cf41888f90831b035408480ad1f42017c7c380fd01564df40728f9f1f26188c1868307029e3e8c7c8884311e60ed2084c2dd1f1e02b47d082731f3608242fa810926fa03940c58f9f1f2603543588623061a0c1c34e8fa31f221bec4779609076904261398f9b00be3e1c2fa82dd1f1e02b47d080451f1200840138109039a07647c58f970d660cc475c8fa3031a4c647cf95a31f2655d4a5f418d8d66030406a8925031a0852084c2dd1f1e09cc7cd82671f2e0424185831106323e4c7c88fa300f6088437d97ec821317d4084819506f63e8a084c05f1f0e0b747c781090702099c7cb82731f3602b47d080451f1201740578209106a4a2c13a827704ca583c7c9947108a63e441ff92b105920cda13bc2dd1f1e01147c480af143251c47c842758de21becbf1410984ce3e5c2fa80ad1f4209d413b8fa3032a16143f397cb0211099e1398f9b00be3e1c2fa82dd1f1e0174057838d04ea09dc7d18195251220d44108879021213442698267070b138475c426785ba3e3c02f8f8700ba03f4133880b00d23ae2084c05f1f0e02bc02e928910f2239416e8f8f04e604247cd427784ea0b747c780ad1f4201147c482731f36017c7c3805d015e008437d837b251249cc47288792c1e09dc7c98013264e135c4528f9e86f709cc7cd82dd1f1e1bec3ac80ad1f4201147c4802f0042009c104807b00fa298c7c88f9d0afa196429d80d72c961d34832427585ba3e3c0568fa1008a3e241398f9b005e082406a827500f601f47c88f9d0626196429d8fa30d4a1d3437d906514c509d61bd8f9305ba3e3c02f8f8700ba02bc944887904ea3e8c1898f912c1e4bfa13ac2731f3602bc37d960f04e90dee16e8f8f04e63e6c02f8f8700ba02bc18683071f463e4437d807b24b223ba16ec0ad1f42017c7c3805d015e08241bd80d5061e0c5418483171f223e5c7c98fa300f60764072883d11f20ed426f8f8b05ba17d4359869c85bb0b7402f8f8706f60c247c980e5062a3e5c0ec80451f12046c08c96f12ff50b760568fa106f60c3c7c883171f4601ec05783091f26039402f8f8700ba0c547cb81d9107a23e41da883b119e035407e802d0412) (q (ReplayFast.packedGroup 6 0x534b734231832a3e3c110807b0ac23ae427b85fb05ea0a4c072805b00420824118928926e621e42fa871d04dd08c62b08eb909ee17ec0ca8f8f05ea0a4c010820903b23e1c118826f10fe49b440e824b000a055c2fa93da846307647c381951f1e0e041c18720832b17ec0728eb900b600840328231018e0bc418b830f062a3e8c7c88f9700f606547cf85650f1a13847cd84f704f63e34113833306f61bc4389832f0ee21db414e87df0e7a3e547d08f9d04ee227489f8f9886f73ae42fd80e504620bc418b8fa3061e3e4418a8f97032a3e7c2708f9b09ee09ec7c6837b00f6031c010867f131e3e6401e856b053a4b2c7ca456b9d7213dc2b280e50bfd13861bd81951f3e08c41878f91062e3e8c06a8eb920061c547cc894b0ad63e721bdc231062e3e8c2fd81951f3e0c3c7c8807b062a3e5c17880c701ca3ae4278827b1f1a0dec96884f10aca039475c832f0de2263c27085ff8e3220dc41197b711463caa270c22700ca3ae40108035007a00cc7cc84a3076b4c7c212825c865f1e342ff832e86f73ae42fd80e504620bc418b8fa3061e3e4418a8f9709e209ec7c68227018e0194010829d1f2a142c7cd837b076a1c4c13b437b9f323ae42fd829d1f2a039411882f1062e3e8c1878f91062a3e5c278827b1f1a06547cf856501aa016c23784e1131e09d41d383a91f163e1c1bd88e509aa17d42fe8fa10fd63b42270ceb900b6008410486f10e1225640a788e506f63e1a0cac51103290db62848f9a84f701ec02d803b05320b2c10f8073103a208c94b88a328fa4ac4270832d08621d7c498419584620c3c7c883171f4617ec75c81951f361c5496e93d51296121c7ce87570e7a09ec4c795bb13220ec4beb427b9f220c6c75c8f8d05de0a6432b419584620c3c7c8807b062a3e5c18b8fa305e217ec0728eb900b615bc1b681951f3a544423e85490d3e1cec4f984c125c2015441d8f8d112251f20cac231061e3e4418b8fa30e7a0db413d83151f2e035406385fb01ca0c6c75c8021076a19fc7c68889032a118c9998f8a8cff019411380550dda263c019873504ba120423f87c506921eb21dac0651d72008414c829d1f1a3e54113898f075209da1b6ceb91f3213d413d8231061e3e442fd831b06da263c5bd8f8c86db3ae47cc84f5007a08c418b8fa30ade0c3c7c8807b062a3e5c17885fb04ea3e2c1b6829d1f2a1f6435b820486db039475c88372f6e2f3a13dc231062e3e8c2b7830f1f2201ec18a8f9705e2035406380650bf6039475c86f10e261c2413f827b076a3e742868f99007a11bc27a836d26150ed67d1856f1f2201ec18d8eb90a261cf423a875706da2ecc5f884f51f320ed47c682ef0caf0b2c5c343b581ca3ae402d802100aa1bb4a41827704ba096c1a58f9505922f2422f843924a90db6378856f01ca3ae402d802104120a6414e8f8d1f2a09dc7cc84f509ae23940a7928903b23e1a13bc0550dda0db4a41423184623e7c75c802104124a4413b42318bf63ae410482311f3615841da86f10e1e1c4c3848fa305f21e342ff832f05320a747c68f95066649c44e383a70ee21db47cb839f1f0e1cec3ef87ad03b23e844be8f9d0afa195496f432f81ca3ae438c8035000a00f401d89591f323e3447486ed044e228c12d82c9065d17fe3c685611d7213dc072881d104a238448386a8876b08c47cd85fb06363ae410494e11f1a00ec14c87191046228cbd98283076a5542270c2f309c117ee7c985fb0bfe3e3c18482318e2a08c22ffc6571f3e3e4c2fd8067041219fc2ff85650abe3e8c7ce830d010a035a2ffcf930bfe4c547d145ff9f2617fc3518f9105f6195c7cf937d1d72016c38f807b251221e447783810cfe17ec033802104121c6c7ce808501ae0c2c39fcf970e470e34bed471b9f2617fc3518f9105f6195c7cf937d1d72016c38f807b251221e4477883b112220f446882210e361cf41858773056a10ec7cb471f9f264e7c864467f8d463e4411082fb1d7219fc14a8f950cae3e7c9be8f930bf6016c06a855d0b0215ec2c18fa11f3a3e8c38d980103b63e1a38dc07b107622449628ec28d473ae433f828f0d463e3233fc6571f3e4df47c985fb00ce17fc104867f1f2a1c6c97b86a30aba16042bd85831f1a3e847ce8fa3043a01f4ac0830324ba1c8c93a471b8cfe3e5432b8f9f26fa3e4c2fd80670bfe3ae402d82091f2201ec17d8a0f10f2497438f871b01ae15742c0883b1f421c8ec0095651f0d1c6e7c88085139e1c6c7ce471f9f2201ec9be8eb900b60c341858fa31f2e4324a74471b8e0e1c343ab8fa30e7a2742351c71b1f2519fe7c985fb1d72008410481690d45195e7c982090bf615d432b8f8f00ce4bdc7c882210a1204247d185ff067a0cdc18582c91f2e19fc43b887b251624ac76182b11f3a3e248fd85f512963e8c383978f2916510432289691f4119fe19b8eb92fca1c8a32bc3090e2a55422fdc9530cfe17ec7cd8eb90e3e3e742868f9909ea3e6c2fd867f0e3e3e742868f9908de04247d1873f0cad143628687838a9216d239fceb9051e0cdc391c2e91f191c7e7cd867f02123e8c2b785fb0bfe3ae423a871f01c63e2c99984d711c64a2c19e8337060e0b247c882211d85195e2b7929514ae08847c686571f211c7e03e867f02123e8c1818f9b0ade3ae402d93d7067a0cdc18382c92192) (ReplayFast.packedGroup 6 0x2ec75c80210412185430586170c221f640a78f9b045a3e8437484f70ac209dc355859b1f3214f494e873109161b3c29b406d8156004c07a8f8b01f23e7c26985f51d7218543088f9b1f4215840e8806d02e20c047ca82491f2d004e26980b51f26061c7c782f51d720a4c26985f5032a2074470926d015a0804197827100261362100c4d30bea065440e88e1015a3e4c0c38f8f05ea3ae4149926d004208247cf856109aa004c139826e815b065440e8f93030e3e3c17a84d30bea3ae427b8f9f065e18440568fa0832b008410481551f26061c7c784d30bea0e0426f82f51d720a4c055856d00da07447c5839b114a1c64310800527b621fa036c0ab01b23ae402d806d065e3e7c27b8194830f3e4c26985f50156036475c805b004208240aa83b3074e3e5c7ca82f7053a11dc7cd8187103a4b0413a8fa11f1615b41d0839b114a06569b980010e31061e23b8f9b1f260824010815507663e5c17b83b109a61f442fa81870de21c2405687ad0c363e820c3c8c91d7208240108155074e3e5414e83b31f2e117c17b838101560364060805b29c23e349608fa10ada0e845a294cf08823e447ce87df12e63e8a056c56d11c202ac06c8eb900b6136c26e84f7001a0e6c2008930815702ac10480ad1f0e076c0e68fa1130e3e2a056c0ad09a5039623d84e6815b02ac0568f9b01ca3e1c0ed97f481cb02b405ac6151f3502ae0558f9f016a02b47cd80670bf606547c782f51d720a4c07280210412099c7c881871f3200f427c8109106e207403e800b24da3e74137857b0702523439f418784ce3e4404180ab1f3e02d40568f9b00ce17ec0ca8f8f05ea3ae414980e500b6082423d8187251201f47ce857b291a035c7cb831304021bc41e1926109e247ea100c0ad1f3601f47ce857b2789061e1338f91010602ac7cf80ad1f36019c2fd82090402061c274948d01ae139c7cb83130785061e1008879016a02b47cd8eb90bf606547c7829301ca15ec7ce807d030e13ac378836d06de3e5a0c3ceb900b617ec07280b5032a3e3c17a80ad1f3615ec7ce807d106a215c14980d504ce3e4410485f5056a3e5c18787db08b650f41c083ff083209bc7c4800f070e061a187c5fb032a3e3c17a80e51d72016c05a80ad1f3615ec7ce807d107a234414980ab1f3e160c7d1878d251e0b2406a82671f221dbc39d86090c265df215ac5fb032a3e3c17a80e51d72016c05a80ad1f3615ec7ce807d107a24bc14985811f42533c44d80ab1f3e160c7d1878d0fbe25c433e8f8b0d4e55d2133c0ab1f3e02d40568f9b0bf606547c782f51d720a4c072805b041201ec1108a1929c64a243788891125a20840848f9908f608044a5957909d23e747d180d50e7a1e345b182b50ede10cc9b08f9684033ae42fd81951f1e0a4c0558f9f104204247cc80ad0a063e6a084c03d09f223c2055c109015a3e6c2ba80671d7217ec0ca8f8f05260824133837b061e52347c880ab11ea21e41c192fe8157099c0568f9b0aea02ac37884e908da08047ce8fa30412019c1bd830f291a3e4439e80b5260a147a055c2011f3a3e8c0568f9b0aea0824033826706f60c3ca468f910e7a06547c78221016a17ec17a8eb9052600845078877251623cc15a83ff0b6a14f4290864502fe02aa1bdc2011f3a01f40568f9b0aea02d403385fb032a3e3c17a8eb905260394104837b14320db433a437b9d7202b47cd826704121bc47e886151f0e059421f436d816a17ec0ca8f8f05ea3ae414980e50042082493983810e450c3e7cb81dd039e3e8435a8f8a84cf02b41b64201815a3e6c10080ad1f361bc428482671f2e02b47cd91fb016a17ec07281951f1e0bd42fa97f30c2a3e1a133c0ad1f36120c2ba80b500ce17ec0ca8f8f01ca0824a468f910a12559c4a586f12fde1854bc38f8703b63e82100c509129502d61008f870aba02b47cd8eb9016a3e842b18f9f0a0e0594c0c40b5b0363e8c0568f9b13d618347cc80b51f3e141c118c70d297502d675c803d016a02b47cd85fb032a3e3c149855f09f223c47ce881d04ce5cea100c0ad1f36008410481570c3e3e842b1857104623e7a056c021041202b405a8200815b0084104837b07025f6c1878eb90bf606547c7829305ea02b47cf832f01ca202410481db039a3e847c597c9042d0e0e1c0802104120524bed437b861e02b47cf8eb90bf603940ca8f8f05ea0a4c19781091f46202427a8f9906664a0c7ce85730a190cce01082090bea052cb73430f80420824100c20127320c3a197c6fb04610c3e19785670ada3e741878fa0865f02b47cf85fb032a3e3c17a80e5075608c2187c0ad1f3e15dc75c830f09e213d4be494f50b650c3e0568f9f0bf606547c782f51d720a4c0728a99046108060568f9f040208c60848fa284033ae42fd81951f1e3e1c0568f9f05ea0a4c0728a990ade0eac27885fd1f421ac48f740ad898e17ec0ca8f8f05ea3ae414980e50412568c05684f70ac23e8c40486f104623e44041831301ae018c7c38201130209ee02d9289106e4dcc43c8003029a09ba100c1d904023e5a118c1951f1e3ae42fd829305ea158407284f710121bc4ad18fa3098e02b401082311f2e0c6413d82011f0e4efc0408f8903ae1182100c1db040109ee0ca8f8f044201ec2b08eb909ee17ec17a829301ca016c010820925124dcc43c85f504de)))) (q (q (ReplayFast.packedGroup 6 0x1c8eb148e19092a390a390c3e32a7d1c7e28885b08e3b04cc2f8951a8e371844ae84713824604a459746e1868a285a35ac70f2e591aa63e386890d471df43f443338afa0cca33fc197033a07ac32e467d9ee615047b84583aa3a42ca2b5c56b0b062fea33ac0532112130a32bc0871f4e420416890968c47021c1668fde8c430fa41eb8cfe8c3f4f8427345ff803a00b409d45fb862a4e922d9c0c12755160e5fb856b09262fba2bdc053272515ae4378bf68abb2c4409281231985029e07780a68a431f1c3f6450da6aa1fb2284c42f0876369a270c5730a69137e2b4949489bb0aacab044d98e86230c2034199821a0662269c10d03be0662263c0ef08ef012c051446182460f340b9884d2a15117e9f084ea88830904a3d443f8bb617648f04401869a1eb21e1ccf31a090eae3428cfc875300c415f82c506260baa1c3c241070e0da21d3c41910a90e8e016801b04b50e861a8903c873f12dc2f9439b854a101a1c3d50d0dc10dee3c9837a87070904a97437b8f624c721b7c2ef084241842ab436d8ab6155c199c47d0a750cbe197812502522c4a197cb5502463312187c12502522c2a16ec0850afa52f215ecb6d0246339a15ac5a90ab509ee13d900d215205bc781427b84f63b9c0b4905084f7058c0b08f6684ef07acb06427583d6115a139c3512dd909c6ade827120fe05a4796427182e2059c782426f8f461eac1df426789a21c0a125c0d10505092603b82f3059a4a3a05ac0650169086e17d8a18841356b42f4420185761d520cac52d0ea9063601991d52c7d061e07980a083071ea43d083bc8303158c0ee893081ff0c64a6040ab827a5732052c10d285500162b180e10a8219240c1885f10b623e4416851d000a0242036c1e92dd500862a5945f003e44e2009c0eb2785002e02796ca8013040c3c3857f0ea9000e294940e8003004c7c38eb91ffa000405580f52e9e3e4a000c00101fe158c7d080031f361834bdf400380263e1c0c080aa8003000c7c7800100263e1c05580c11d7208240b48f9507464ec4229400380063e3410e800900422074936826f000202ac06c8eb900b60e0c00589308043000c7c6821d1d7200ec004800100263e1c05580d9018601cc0b4816509e23e547c5839b01ea042438c8f931f323e6c036941708f64f142fa86090de24804ac494992b81000e00480131f0e02ac05e8eb9004205947c5839b030e20740848f99000621fc43c925d11d6029403d807d1f225e5c7ce40a59d7202ac0098f8702ca3e2c1cd81091f32036402d92892aca0ccc7d089eb1f3613dc9b887188007002405580131f0e3ae40b28f8b0736061c40e81091f32015400181691f2a029413740039d7204247cc80ab017a02ec010821b000600cc38c847b1f35061e0008eb9001202ac06c805b24da002c498838325fe4e5a005c07b00f2002c7c88f89140209ba036c0ab00263e1c0e68f8b0736076c7d08eb909f227ac7cc400980263e1c0558eb905260652000c0131f0e02ac75c819500023ae40048299052606347c682271f1d002605580d91d72016c0098f871f2e0764004928910f22114498881d0002030c0368f99030e3e3c1c692730c42080407f86f100d6003c38c955b1f3617d49b241878002004c7c38f9703b23ae402d80ab01b20024498881d00da3e64060802104125f747c589c7030e3e32004c0011f2e004c7c380ab018202f4010807b00fa002c7c88f9d00123e3411495e91f320634036881d24da08044e38f8e84030e34137418d8156030475c829305023e3a036c0ab1d72008410481090736188a004c00100263e1c7cb8eb9053200247c7838d13710026c05800180263e1c7cb80ab1d7200047c7806d031a3e64c01802100f63e44117807d1f3a02ac05e95e91f1a01e47c480090702004c7c380c30b0e08047c980fb030e2074420955b0bea505c7cd8a491f421acc15e41878156030c0c3420180263e1cbf080aa831b004c7c380ab1d7206340cad7df1f25063603680791f1201f47ce807b1f22004c7c380ab1d72600c0c688e1045e02ac06094eb2f3a06520c6ceb909f202ac061881d11fa042414e94eb1f2a1c3c38487cf073e3e8c3d693110cb614f4b61406d80263e1c0ec80ab01b2030475c805b12624a2440e88e501fe01b40c68f931f32042414c8f8d2aee53840cacf9b0de20e1207fc0131f0e03fc055418d80263e1c0ec8eb900b602ac06c8931103a030c05e80bb0042161c0368f9301f605a47ca839f075202d47c68187af62400c7cd40b5844e520a036c0ab05ba3ae2000c38100263e1c7cb81d9015603640618eb902ca3e2c1cd80f51f260a4c03680b51f32505c7cd84f704f6000400593cb049502d601e810909f220dc40e800b24da09ba036ceb90156004c7c381651f16098c1dd8f9703b2036401082090bea1f444b397f3078a3e2437887ab06a20d2422b806d0c1a550c31883fc80db3ae405580f51f260a4c1cd80131f0e03647cd945509ee09ec32c818c802702ac06c8eb900b6008410484d30bea004c07c80f51f3e3e2c03688e1016a5f740b882751f2a3e3c1d286151f2e3e6c0e7830109ee263205ac0ab002603e47cf84d30ac2158cbea8f9a815b1aac33e406d81563ae4009806d05ba3e3a036c8fd103a3ae4036828f052a3e347ca80ab002603d47c580f91f3e134c06c80c3017a) (q (ReplayFast.packedGroup 6 0x1ab4acc4eeba1a248e264ac3e9192938866508b0702fa32426bfceeb218e1bf2573cae702f242425adcfad24763baa573cd7f19a22b9c5ad8179084a38840918f2b068a1c9c5ec8de907c654fc3158dbc9e573ab495088af10ce07fc9224ead90023ac2710cb5b15ce35fc6688e211d5a0f7c9504ead915e219c0fe92449d1b200c69a4e2195ce048c6684d7f82f210846bf88051af135fe6a888011ab135e64018d7e99a310940bc8fd296b72b9c0bc8ee9084a10845ad8d4f1942376c5eb83e30e5636640ff884d82464a8442694c296b71cac57381791dd210942108b4716b6048c4028d791c42304c9508071115a1c9c4428e8d04820a8c1948e8e96b720146684b4790063ab2573cee908522b9c5998179100a2d6a573cf1502f210a421284211e563cc45938b0d16ce1cac5a38ae707be01c47b6872716c13db6120929f115a2214151832916c93d2e4018b649e63108421284291e2a20147954f2d854a5e32795cb21160e2cfc1a28b0715be0f8ca7f862b165d3ca63e4847b182e13a278ac1792cf53c4e35e88471e1709045ec4d679756359a781c0192eb50e6e3ba956f07365e3a58ac0e116293ad636096169d372cf40918caa9bcf15fc29a4cc983c614325acc07f05dd2c5e58b8b59024633226bec027027133ae3d487a702a20472468c17d2e1e489446846e184821b8266ac26f062a260a57cc0c72d4a2be264bc0550dda4d3a57cc7d124de2be258ac5411629324e091812519252d7eb248de6962b157c93f48658356219443088ab246258e41b1437b8e0e4f120bcc37b0c4e18b43178ee9084a108458a8b5f192e04ac3ff8ee908420f7c0fe8cd51c4e35f495088af102e05e40388c1a99ab0f7c09587ff08421f74656c8031b19325e1ef81fd02461ffc6b897071cb52d7e9e78b5f0ffe325a5afc7ff2e2e335258ac37b0c5e10a42128b5f0ffe2c525afc4250c5e10a475a837b0c4e3ba42108b5f0ffe2d5a5afccad0ffe2d7a656ccad0ffe2caa656c7dd0ffe331a3eed5ad24710dee313862f1dd210a4212842105921f741bd8b331d6a2cbc59096c9160d0dee317837b1683335c656437b8c4e18bc5a0837b1b7639d46a587c90d0e1fb41f3812302fa10b46c8437b825633ac6a7837b07ce5c6a675c12b247224444ba83e70f2a1f525a0c6270c5e37946e38cc71c1a47c491c87c90d0e1fb40be8909085a3cc23eec429084a0b243ed8b411cea33ac74d87f3025617048f8923902fa242491888bd0c9e1f749044b418fb62d02774c42908423ba477394aa956b4a840fe8ab4998f5e540928123198d3bae217973e9dcf1a3c43987c91dcd3ba621484210f8618bc753868f10e63b9e3f687171b0d36be6d784931b353b863d488429d8746ac8c7878d23590e0e1a283829d7709044234eb9a18641a40b28f0a9d6b3ad458a83ed160d3ad61f383df167d2e7e5cf8ca507c62f6a758cead17c20f8c6554ead87d20f7c5d14ca98f521c9238bc7d10ba61a3c9a888730fda32a4227865d0afe50043a394550e2e1e1264ac7d920452ca66b78b290256325274cc5050ddd390e3f68d8783d2143269ec30105fa4572672cf6d05dd33765968207168d33164a7865c998743441b34ca98ba61a3c43987c90fda443c0f48d7298a75b8c34095af0d712e7e1f483df173d312e308940128c930e66258c52986f1e943d593a6982f1a5ca4e4bfb822a564a4afc0f712bd2fde2b6981697e3037cba546fd87a21bf25e4c07b2ed52ece2b29310941b00b45064b7b8ace57e25bbc53f2ff9230e07c88c296c71584c0e4b5581f24eb25a2c03724592c4e18596848b6f15cc2db44c7837e131a269c1b309a52c4603b9252833f079c0cf4b0b81e65e6a52bc02b295d01262798048949301849ee4a358ba6501250cc3552d61285e2b2962c941f1f047d94a0d80365a4a4fcc35d24d11a564fc8a0c83271a540c946d386a61b4a500c47b302113f68fd84fd0aad2746304920084ef196413b49cf80a248fa2b4c5690a7e1aac265964d12f5271e21184292da91e0e2b9878292c7037c4b149b986261d2ca1349838f46260a4c8c1dd0fbe450a4c6d5b5237526263d087a908bd261e2d484ad0aa1260618a828692a71af44a9496787a610bc4b34807885a48da362c6bd0d8a201a4b8c7bb2ee511e6285847892a7254c90d496b8f1a449a4b4c7d9224508e613e823892cf0d1c91b49658d8e513a4aac95519c9257e2bc80fe92ab200c6544953a9e2243a492c5cd28b64dd247cc68323ed236e09585e891a304ac0d548478dbe543442348cf9d3205f45b74767919e3abc3b38eb2919f1d743b08eac919b3ac475b875b1d6923268088f5e918715e42dc489f8516227a452d2e502a922763488cfc911f08f411f8cdc91171dd4a0748898f960ef4bc183c091030bbc210901a90ff1d543a783130f0d19d62f8867490f701ec94c487980a63d2a32bc6571f4e3ea243bd419028121be363948690bf03d410b485daf564f82425c14d08c1212602985f1243204fa423c34506cd21169608f5a90870efc1e083150bed2106886908d02ca3d02419c3150511208e62a880318d120260be81fd085e4914a16973e8f63084c5464789869257aa3b9c29d1e8d0e6e216839a8ee3174ca23476f8086127446f80908ebf532c36f4757848624d445489450dbd1cfe0ca87a72e65) (ReplayFast.packedGroup 6 0x1dd455f49c18d061fa24ddc44b0ef61faa4dbc6b323ed264e31f87c928ca2bdcaa147438f8e14843f4842d0eb2101c3cd8742930b1dd4aa649538832066a020c041059e087c04792ab056125162fe8f2a922f042c0ab467dad5e055a24ec67d1d9510de14a907087d713d48ba438b88de1272195c34704d210dc1ca432189ea44ba067c08d05b5018e0a68343122d008e1918a1a802b008c40180150fb2018a066c56109a9032e3228534817b1a04aa14067961e071a032c935115225144d9406380461ffc567401580461ffc00a9650804b418c7b0401792a6454a00ac023002e576c00a8025002e576c55e8639153d00964018a84802b567400a401780461fe400b802310062b5200bc0650046033c06680cb017a0cf400b863507d6261410b85b90716199c19589c0802f033405e8321067a1c9c0328023019e032c01280170986018c3178985042e16e41c5866700ce2702031c0cd017a0cf4032802300c60e2c00a89c12b7e285453d83938652053484d438b87a64492190c0650e66033405e833d0046032c190862f07d648a44c282170cce566caee83e90655019e1f5802300ce0cac1e88a152b1e575c8cf432ba06a56fa190c7bf019602f403183210c6a5724546820f0d66108c28643218f7e032c190898480cb032c03287bf0c620e4c31c83218cce264c20f850c80cb033405e833d0e56008c065806500c6116c1c5832b00461cac06680cb08b60e2c0678787017a0cf40328321143e26dc3b095d722c63d7414a919a8643008c39580cd0196116c1c580cf0f0e02f419e84f1086a0f4c190438b80ca288456a8ac513a610d4a37432b944a275c1e883292a590c860338065231e46b48d48f5f22ca0ca4190832b1531008e1c580232b3a290a1c5c02314860e2c4dd8a0507ae284a502d5db140a1cda526c2911e65289e8318efd13eb059c79240238046289c5374023817a26ec01189f514c20e2c065806500c6576c509826b0c72085c1eb88408047289c537838b019a02f40328017004626ec19e872d04ba567478b4a278ff6299a4facfc314cd254e37d9158927f12644a9438b94ce0e2c3fd8a6e87170e2c1e38a43072718e44c2438b878e290c3fd8a6f13760e2c3968a5c87173f1c53086bd0db6199c1e38a430ff629bc3188a4d1f6a29d48fb87591eb610b41c989f522c226cc499893d127e22c4b0b929f14260e2c5134393878e0fc4509814d2c2e09ac1c94fc7878e290c7e1c7fb0e5629ba7ddc6cf0d8b1dd483246c38d861b127dac7f514cd3ece3d6841b2ea93eb62bf87e89f4f1d3c3aa83132ea93e8e1888c369f431f648a04f9f8e365cac7ad4c1d8a82255a5b8cb711839145e7cf85169eeb02047ba4f9f9f8e06a40d18fb491332264b7242cb85963f5222ec7e908b938f671e8da30ff6369271ec7ff100638f2139c65904e53e7603b807d1f853cc632a857d2d8509ce1398f3108ad017e355805e94e729ac5394f9b9bf2200c7544e0b818a107c22c4c8999120c8c705456f8ade136a7ccc73d16ed3e5e1918329190d3e562af85410b364abc0494e039b8a380c6f18db3167a049428c8fb89f2747542f948cb88de232a7c8d5bb20553e3e3fd8be0919701842b7928490af5aecb50956e8887075422184031196215c0c24f8d8fea37527c5c5c31b753e262ed85d9006525ae4b591149f0f3504704842f1b19122624496e89ee71ffc3fd8db28b0754742c18fb10a8a42f2352c7eb0d493dc6b3e8ce6876b089c1da4f6d985a2e2c1938be29ddb11f425689f30a6d23362b2878d0b4105069e480d51199044608881408f671b043ad87b28567088417d82b2839b5dbc78481cd1dd93d2e35885b082c73d2c7af81631dbd3d2e0b0816920913ce680390a302de3bea798cf39083928e62bf8a389e572d8ca0893f29417020c5054f1580f24c2202fc55f01d6017c9a64f138a161cca20bc1e9082e35ca774c0bf01a616e275dd2bd0fa930febda83c4974f20045c449f993f22e9c11f8241187d3a46341954c9b5f15948054d81a03a00026b6c337232d353e03d82f32511233607c85b88ecf1d9c4664b7b96f64be47674cd1a5460a8a64ac49922b649925e2c55700b2154259ac12b0b7e1264a8944fba43623b427d484d8852213459f4b338d722c9e06180d3041d2b9e3e586830fd921364018b6c8d5b113cb8843e18c3e1c920bcc42902f23c54356884d07c2523a55ac4ad0e6d0f860bc8f151dd221343568cd1084a108455a8d8107c2048c748846782fa4a8445388af117a219c904846724892ad640286ac909b1ab44028ee902f210a421084250d5a3344af8862b109a2c9c6b6812b042604f40fe8c95178921367a5817d02460f7c55a46ad99a22b9c78a81791dd210a421086ad1aa2376c59a8df11bd605f43158dbd02563c4c6f4872d109a5c3c1f18bd8909b04ac2e088a7115e48c4433891128462b1c2f38513010e123c2ac8dae8d5b3ba42148cd115ce3c5421086ad1bca2ccc6ef8d4f0c5636ec095884d1bba2f5c35e8eba909b1ab4774842108523c546f28d4f166633443968d99109a2f5a356cf150d5a200470446ad90021ab43158dc4909b07fc1f1884c8d5b334478a842908420b243568b212d920f8c56f46ad825648e44848913246221a435691f1025648e448988530c62351c0ff8bbb07c6530a356c17d248a))) (q (ReplayFast.packedGroup 6 0x151476650039fea47042a191b29ffb1df43994fc39f861fb27eac68b0a413f4eb6684571f8f1a2c3f646a38f921a5c3514fc3a86a5b327dac33d05dd07d63a18e3d0c6a07d23a1c74310353e4e8ef82610fe13e46286806d0fd93e260f686249eeb5eac30f43e18f4e1eac1f0484b83fa212a00ac0151f25282e00a8a0a9ebb00547ba4f25802a3e2276cc0151f21273e00a89ce95f3005457c495f802a257a38ec0150e3910fe00a843e85bb005416e48c7802a231a2cbc0150b2d38c600a9640880300542004e2f802a49ea005c0150015386e00a94829c230054af44045802a011207fc01501fd063600a818c99db00546764d9f802a50da6bbc0151aed366600a95049b270054b814a35802a28d2661c0152d95323e00a96da8f1300543c4434d802a0d3262ac0152c852cb600a96a48b5700542d54357802a0d5a587c0152a752b5600a954094af005452b4acf802a52fa55fc01529192af600a8ed8953f0054a0d4a85802a50c253dc01523c1035e00a80d68b4f00542d34033802a00ca537c01523a9091622493b883eb2afc5378da30e8629bc71e81f5084629ec64c8b2d025636740fa862f0842365c62a958b0486091253dc41f03e929be3cf8a6f1c7a07d44018e2f1692107c65b812b084218bc6348e1f048629d6ac583df155d1e7e401879e94df108c0fa4a67ada20efa520c683288d236634197312cf2198244cd1fb0e491c8ea1989c083f7174c9dc83ab25dd07d655f81f510361d0c0fac7231c7a07d434188f90eb218bc55b81fb1b46387c44c8b4903fa0494a35890f1226253443481ab02f61984289852d2cce38da44cce3d03ea1efc3918da30d061fb42168a850852109c6348cb7068a0f7c121961d252638dc0bd84d98a5a19820fdce3d03ea2a143918ab70c5e290446c84d9084a200c64c81fb04822f3a26cc0150f7e1a0c3f6842d11f21d64b8a950710062cb462a812528d6243c489894d10d2136422896432e0207cc0d5817b0cc2144c29696671b41136644c8cff1b420d1c26c4a4183ea2a1471e8ab70f7e1a0c3f6842d11f21d642148427100631545208c990d7a2c3a520cc551932367c1a297791b42136635f82ab09b125461d2972a91b3200c6cb48d1a7e21982391ce3d03ea2adc4688e190e46368c3cf8e110d0618bc70f85bf225a243c49c92d92be62362468c1f511a21a0c3a148d1956e38f43a1862f157a200c6c98d97093216fc896890f127257cc6cf977925b2368244cc6830a5a2854a238661032a1e8ca3887ec908f4bccb2f475f8692187a339c5c10252146e661935886cf0b1c80d83110fd50bf636796fe848b243c489893911621d7a0facabf0e72146c542889903ea09147178da318d232dc4028e2d04860d1409483df108e587490186bd1c6e387c71986872ef1091654f88030e86315464c824303f70d140948367108e22bc35f86bd122236846cf958b2ef21a1c6cb41f5959e10a444c81f51b4632dc4688b4883eb226455b85c1059214f44a8817d1006290464c8345025605e46cb958b2e0a242448981f503f648c445e88691162193ca149209158e0d9c33982fd048a49fa4a8c42910062cb2468c3df03fa234244cc42511322b3a2a3c5471f9d226655b88991b46109cb8b8b4891b338dcbbc8e329133170444c88030e8631542138b2d02fa23646d08409085a48cc7ad93b90eea199c6cb8d9f0f7a323a204c17d068e1024460890d145523661a386bf055653cc205875911824bb44a887bd1b2d226600a85c110061d0c5228cff084e2cb40be9705145607cc48492310c9e199cb8a8f5b0d721144b21481b9b461e7e4028e2c8e8720045334547913224f228dc54715a9126e2e0812520ce126c0be86bf24725c144878909122607ec0fa8939129a48c445e88690dbe194c32781af047e146c333927f055a1d0a2a3cacf156e151c3cf881b157d1e7e3cf8e371006368240dc4990a32206caf684c48a8f29ec70d879f0e5e1f1c53785471c4a38dc28c849911b1151e53a879f14de12646cc85192a8a13143c585469b331fec71c48d9903623642624d89885a10223cfc79f1b321ccc3df97790d9e21540f58d889b331e7c39787750d9e1f1c3f487eb03e221546c4d4850f59299e4018d9a8f3f1e7c533888b0e652cd601695fc94cf1e8cb618f3127691e7e3cf91e30e72558c29a848b0e661efc3d6877522165dec919479f8f3e299a587c2430252211a533d5170e6529863bc91f68f3f0a945338a99161e1efc91994e50ef61d2415f87ad084a05e416f842906822b5425e8acf156e29843cf8abf0b82126459a8d631b4605f423290ee966b2cd44018d9e966b1af492f88030f72365a587ca670e5e2a663e3810694cf0a942168a6715321efcba48425111605e43cf8ad59c22200c6c9479f8f3e2b3e7128ac5900636623cfcab70f3e2afe70c8abd900636523cfc5c10f3e200c6b18e33196e387c3dc86bd068a2cd23cfcd471932367c3cf8d96956f38bc54fc8031b392a66445872e950b358c4018d4694f7384c3fd8e1094eb1fec7134a6f9c621fec7174a678622299c15f8ab7046a6092533c2b91b12298659688031691297625d95550be5290eb6b92b6944b1f343204a218a5a0654ba98660943f00547c4971f0065285634187a70f4219743a389c094271eb4502c0152679275e09281aa93a7) (q (ReplayFast.packedGroup 6 0x470a996c27d2efd3f5e24b95f71fad37d6b5d83c09b43163c24984fa89ff163c03884fe9a1b1c24b5d41759c0a3a8431c8174992b0494476c6bd192913fe249812509fe23b42f441759d4218d459d8ea11bea18bc59d8dc3024a36845ef80711ba651ac489885302ea051468683f106921f141df83c10e4e5aec2ff8edc9beb36846fa86351b86125c09285e9121e24e45ef9523084a3182993cd9f165a552a099c4bb026651626dbd32b096a36da112c225263b4cac25a917d2176013400a97a50142030c079853b0b754c6e7e387cb262e1a0c4e088d10afe14dc46c9319805e065a98bc44915cd4c563e589c0a62352042cb8cec997707d465d530d862e1faa985c6c1101d4b4e96995b8a60b1e642f352fd844a12d4bd292d384a600526d6cdc51b4636cc9698de29b5336a42e28daca5d351c43f752e1a44e1eb27c5d65b1f154a6e25a9458a447368c3fa8da694571f4c3fd92a71ba905de0bb907c92eb09049114177a5d61fec0bb481783fe316a0bbc7ff02ed0e5e3638a5482ef4bf498287b707b61f544ba881712da22cc4b7890b117e22a43e98b3d25c2318c3fe8def02ee3714a559525024a28ac2f18dd51bc616f43ce87c925d24bb43439227072e4f9c312417797c20f6c3198da300e2189c6ea814d02ea05dc0d1841f25363562982d2fd07b61edc3ea896f11521ffc982530983fa2d92982c42525c14c061918c74a5ff0c9462c52fd8ffe1fec21387b707b61f544b788a917c232ac9a5842918c5211e6e288471b654be6099812f1b3d0e5e0a2871b2aae0e5a97bc225289e04cc097932b1b3d4bd61358ca6a5e70a4c8c752f1a6d63b5411f8c34a5d71ffc3fd8d0ea5d31f4c3fd94ab21222cf4b2b92ed218228ac2bc8b272e02378a970ccab1d36542a26ecc571b8a370426e8d4aa5bf189c9b152dd824a04a458452db8b662a7a968c1f51c3948eeac3841ca28f199c8a34b0d83fa2c32857d44f265648ec1124b65967a081c5b24b6196c207f48578de89e9f305c7a75299aa0e4a628b1c7a522c5233607688cc9e533ca4b3440ad8ac602b2962c57d2f01122e3d3848aa50b03ac96252278f4a4a127d1c3cd244d254e0f48952982f1f2460b4a0d805e28327cec0791f39105620a8fa297f70ebc5fd52cd8b9e58fa38ec5ed0e39227e17a889e8493037c12452cb87ca11026d7c2f91b5d012607080488c470c6c31148a181d25f12009c1d1002502b60e880ac86030c04bf9464b81d22282002c1d70009122e245864aa58b0744bb64b61966e081c5b04b0d840e2c32897c7fb225d0f863d183e0a57b47ec2a852a38f9a1ea4951834ca56f4bb484852858f564a14b9843d58ff60f52958c7ad262617bcb86496380ee258a957cc550d714aae36895c4a54f189c8484e0b818e382a951c4e50e49390e2e686831c865cc27c5cf8b1b714a763419701199333243f6529b868e5e4a94cc6830d5255343bf88c6a52b00bc29b529396fa0c9c5e943d587aa2f841ec8d0ea51f200c5e952298aee15e422e50c1a77250bc9764cfb868633ea67bc7a70f521e8408e81ef83de07b43f64c49989233da7e6c6c129e53f267e697651f9243026dbc7a72452367a6b5cdb7085e35aa943c667118d4a0644e85d32cfe4a024c8c57113213b5e3338ed6a5071ffc3f98d12811b02349414cc58f423312942c6832509233e4678d8ea50b105c3f65283824a000293dc7ff17c149d67e981890d061432939c5d714f549c609e8000a4df0234095800083f7529c0fd526d8ff237da935c10b2f691bae3759206998b1e9c3418cc5138149a6af393c70fd149963ff8d58a4c31fec892525f93e64e3c3bc8534a4b35a2409d4e038ff61ffc7015255822e0efa929cadf177605f45eb52458f96251c3f58317078945d62549174a47f1a1c35c523b8d961b3487752118f421ea43d388430216055c06881ed242148e630a9452a2eb1b1c25d9174a45b1f4cb1a46858d0a1ae2914c12f0be54896364969ca42b53acb508750a4231b341418182a41b07f459c52078bd61eb2900c157077d3f1e3e584511f8d47d628c817d2c0547c61f783ed17b547be018801f04b5479613785f6913b174c44e51e18a6a00c415f51d58b9a1eb28baca6f19d9111e22780d6888b111422380d6a2c71eac1d88624a2c317642ed85372b5e198252bc01f14ad02c61a880b0a1df04dc8775143896e330a89fd0a902ca3d9a533c351138602c653380b0934b5b444d2512f8ffe32aa1f3c3ed07ce32aa892c7ff1679419e83392a0a1df04c401950d18ff61ffc6fb4eab8ff63aaa864c68b0b4d431e3bf877d01ad42f617b8180a167042c1e0509794325b0228dc5bf0256146a841cb2d0f5942062e0962b2541359e299874e89231244af24d1b83ea39045d5c1f5295914265d58cff175614246a34bab9ace10bc5d58d1a91332264a0748c5868e0aac462507fa7c24802838c2ab21c9231628c85c302fa231432950698f6a048cb8d491b9236194a833c17d2b65251e80f87ea926724cc4a3961ea0c3172c718503d82fa476281ac1fd2c6d40b608e839f006540aeba186b8a03b1ae480dd7430a1940463d696070bd61542806c70f0e0a5dfa805c7ef03c6104a803c1e102b5400e59387849d9b19245bd40638f7a0f34031449da00612742a0853f1fdd12768d885451fe5088e24e82230a7e) (ReplayFast.packedGroup 6 0x474cb98817b10c606ac046486387aa07cc3ea896f24c2218c4eb9658a0c31bb4a2c5021a04227ca814c0bb018a4f041078cef87f62a32295d09107f60dfc67791ef22fa37fc67783fb06fe47bc8be852b23a640a4815c08d10062272814c3d52cea25bc48596590ff6598c2f18125224933be67790291bff05dcb22889d26ee200c91a8d111bfe356c7028be30f5e0d1c1359534a05333bc1fd837f0e62093c12a8a7b263a18cc537902b20520472677c73107f60dfc53d946107f61cdc67790610f46496c546506199de144408e819b03be5c2a09bc13720c149969dc96e303d24bba8cfc7c7233e48d699e907b204a227499b8cad10062cfc6888dd71bca38140be9528a13f1dd4bc789852b9e0adc84f4d878d521f1c6c3519fac9e4a726c3c68311b2361c290510fa0620c84234898ca17320046ea5031a33e40c485c4e958ba6443a0d5c80316da3a2c7388125035648d4a9249e593ca1bba656ccad1ab522767048b6d03fa2272736c93b1222200c9a792649b1714ec8fc8b3296d738145b58d8b1d2a5c5c736536d964e16cc3c2900aa6d74f443f7534f967e04946e35337988e31445808c7318ca31e42178408a03b5c543c246ff89a21bfa67ac68319ea197c3d1901ca61b4c3440188051d394c366f488011bed4ba63aa874f0ef652d280ec68320394a563e583bf2f6a1fb2462c8c510064712939d25f08fa4e3a80ed25b203949b638d850ca4cb375ca358dc690670a24419930ca2c31a0c593916111b2197494a95ae918b319459f8d111b6a375c6ad8de5118a381292dc6b3199102366328b3f1b6a02346e3522f900637fa8e2ceb31c9e35047458c8716da3a5c4628d8ca13f1a2c2294f7f9efe22d283dd1df04c21faa839c453128d411e0f187eca05f144435c502baba2056c0f0902aa053066c0ef81eb2055325615f921f01a203543bd86a50fe120265b68d8d1c1235044048e968ea7200c59f8dff1b6a32546e346d58ea21d4c36a85348c37175c30d925b0fd940960cd81e92ecd4086974865e9e3f200c6324a1b9436408478f816120e53eae3fd8fab289636b63ff8dac814342ec025818701421544061907a8e3300ec38c4fab8ff61ffc9758edf1bc62cf41a3922e9f13360481749e5a62627926b3c7ab0f4a3e9c23e92270a6a5d44069850c969f1f84b90874e940b124c24b8b4e875328141d48032970f2e1c0418a051ace00ca57dc20715f51c0635e870089bb13746e148478ff61ffc3c9884721a13c8e5738fc70d064c54227942511a13b7e3fd92649a5b1dd43e389850bf61faa39fc2a50e7d33d60a193f92e865c02520c683130928863418a151482288492b41ab83fa06aa57dc1fd15f52d9e6968cf51f551f9693987e5040e2d9a3f2d273167d0c863f291c509f20c822c1ce391c2614647134223a052088c0b085829d2717c479c4d8581aa0a2232bc65702c23b025b4cd8d16da350473884091d2d05be7318e931b0a2da4b8b8df882db05b476f8171204905b60b7816d1e453ce69a68a8099df2bdc0ac871b02b600bc08b865f01a6078482385349987330c2ab443b99de10ec21a8d4899df33bc2198d009cdf547c792865e9cd33c847c4911c82c7058c79c4e67831e176429986629ccb035484f46ff8d7a1bfc6f9d4690dbd360e73693371ae134de7348e671cc914ae36a83a9875214aa696cd831be610bc69b4cf38182030c3c343c39a5a0f0c21d8cf31a9939a67398e691cdd349e3fa926c99e3349cb478433086a33c2939c1ff03fa37c271fc8030ff238fa83bcd130fea343a7c4c4f5223d28963e08a24919323247c4817102ce3bea7c4d07702d23c8a51ac70f0ea122767388b6d1d2e5c146c6452f8f4a1eac0f88f888a5714ac3aa4525913a14bc51a448d8a4a12328cec62f0e6d430624b8f608aa701fc04280bb0192154a858c0f30ab127864c690b113c10fae1f5898ca0b717c4b8c4fc99f9256a25ffcbff185541663838c42a04f01549a75019a21e57149394fbfa5da15e48604ec59d8a56a427a8fbf0002409c0d29018a06313e427b919ca05340c482d9058a04f409c27a9028a6cf00bc2614bfda6ce16342c98bfca6cf307c2c78bf8a4231b1c9085363849e1bb412a8014a6834d045db4fc98a2e0a3c7e45361a3f652eca245173ae7a1ad44f9452f8a5e035a7abd3611e8127d6376963c93c31f944f089f49eab195c0b48ec093c3059c4f08efe87d70fac14891731eae467c2798f5481b7601441b80db1fe94d868b484f722d94d7e0048750a6b347ec3869448a2b70c4c15f4b878ea21d4c0428a0496fb014c92c4a8180a6130a53ecb83170e2b648ad8b7c9477454c27b915493372a0453c8a2d13be266c51d8a7ca6ab1bb49a75353a26e3f6c167915c928b0b344a24f43a326464427a8f5287d70fac7a1534fac76130a9a6c02f003e04ea63ad21b18e94b56388861ea26b03543524211a5aa08427a3c29d05360a5489a4f439e863d1a8bbc37515192fee5fd8a8c9e8b54f47e74f439e8613cc7a25173852a0fae1f584f909ee45ca1f5c3eb22ed42e67aa84f31ead42c60b490b9216127d64fa90b0a17313e427a90b8a66b1604072498d931a4cd4b058f66a68b51cca5d91f6a6830534608533dae5657443f64bff97fe146460d515b824a125c8ad9546a66f0aac6395335abde13cc7b05333abbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22740548323179a178c57740a998a202a4639489dad7a31e224dc90b129217847228e5b1b06476a21fd6a30dde16f4247890b123a17846d48dbb1a962cbc81e8dc28587029c24d909083371f2c6758151033611441e240a9ae2e2c02053d091058610fc0c880a70e1e4c52053c0a703220d243e580a9087e0b0c9a68856908f0cdc4238d871bfd215e8f997448f2f2df4377443f8322029c05485ff10ae0b0e0c880a7015218f43e583491f8e245c1bc83c084c332541624175810601fc05d80c71f6905be8ef82c304c23e4c0689134816f5e9c53d8214815342440c88349014e17b4319852b28fe1ce2053c41f212210940b781911f8e02dc11d80a70f4e10fc05491ef07461e5cb3285dd032a4c5434188d10a261d640c887cb06921c3cb6083c7108e3e6c7a28eb3100605d2423c7ff2cea25bc49a965d0ff641f4868950917c11e5e05b80a9074647bc0b780a703221e5c2ee8a4126351e5eb3280a982de10fc24487970e5202a23cbc191087e05bc244931b066e1aa47e380b70f960d2437687290c7e187c9b180bb133626641bb820f0b6a443a244c77513e505be8488731014e02dc0c887cb0f4e3f1c33e824f06ee05ba111c7fb0ffe088c6d94311af4e2ffa0b7c7a70692425c66a8282816f424405b86a903221ab47e3843f014e1e9cbc58f97084a51441e3889d0c7e143c288816f0f2e12242a8416fa6360c44423816f0d7e2daa44ec5eb0c66585244cc451088d1d4e3588c550963113c3f640b7814e3e5c39840a783220d243e587ad014e1d4c92480b71a1a1faa053c899032212c431e8fc70c7e029c1a487cb0f5a1cc436786ad29021aa43cbc5a90aa20ad46c58a9f2e011d4e258863d014e06441a487cb0f5a1aec21f8cc50f2e1d4c36784250f960e8cb6083c706211d4e258863d03220d243e587ad198a029c3cb842503221f2c1a483a32d820f1c3a94797896218f40c883490f961eb466280a70d7610fca2883c7084a254436783118f964094423889d02de39e45b58dff1cda1b74a848797062231ca4a8c19128a20f1c258863d06921f2c3d68cc5014e1d4e423889d0ea605ba44cc4b11e3d0d6605f8358896312c484842b3a51a0aca258c633096102de05b96a089631ce4053c19106921f2c3d686cd28fe215c0c883490f961eb4053863d0c8212c437495b8814f06441a487cb0f5a1b24a3f8f23014d02a6112863e814f06447e3819b06921f2c3d686cb0d921094a3f843f0dce1ba4adc94510c7e14446c589870152029c06380c90f0902a619b87eb0fd2254433386b31c0622746ff8d231435029e4c386e90dce3f1c3e580a90036015c0ab80a7078a1f9c81740a98d923f1c0cd87cb1b3e02a408e83a50fda199c701902a887f109420f843f03221f2c83d443f83223aa421f87a7153a06443e587310eea0bf42858898887f020c0c887cb1f2e08a421f8c949f2f1e9c37785eb1e3f143c31f4ea98f965d24baa877b2add064620f81909c871b3c44c4d679f2e3824691cf97205133d6367877523fe4192615c6c90f8e1dd467a493392663f3a60dc4a72c292ffe3bd877901ad287e3e38775143e222a5b4c8011a4529563e387751a5a222c8f187248323109c0c845e397fe306c6158b8b02fa41c21b3d4e506cd06460c885e31ace295483081771c122014752862716d129567218d670bc6064452a8ea91c12424c5b4cf8724ca2da2754c1910bc640840bb4e439ace178c0c88e431c1205dc78f90609c87359c2f181911c8641840bb8eb31b1a2db47278ea90d7e201475292ed0c4e49943ac8e7123ea3a5a721cd670bc6064478f81772126359c0c885e31e3e05dc61687c925da49942129025066e477c7214f1f8d8e1f243ba8d2d28923c7c39250618d9e1dd469697909acf359c8485029864a31926b3c7fb10062f8c81481910f924994212902520f60cdc63283251acd2956363944f2c020dd452a50298bc60644810c775256d3c7e27287752e453abe4028c1e93df1fec93d45e38bc64242404c40b28460a94289938e8bc7064424dc62d0e6d0646212819086234b6409285e3121e24e47e7823f13de31e424d8c508323424440483110321361e7218d871e3d390e6438d8d16da3acc7048e97055605f419190dc9b0f0c944018d67967e356c7028d671bc90c4618881770f8e467c6c3923499eb1c9455ac72926b12026848966519ea2ad40c887c720f6390c8128dff066e0fecb488809195a200c6328e05064a0aac8bd4809a38a202408f82249bff0cdc5c58c2b179a2bbc7b68c1b1acf0aac0be90dc99eb05dc55ac1910eea1f1c3678d2d0e4a2ad428587388623261434587752b9e114c188978e956b512450fc2fd0e5247ea4ebc5c12cc123169178eae90c70dc46a04191884a06421b8c8031a210646398819110c60dc44624225a5360892462c7a9156a1bba431d09110c60dc40c848638322218c913852b1bfd218e3d48d67042914ae319873683570854258873683234244398819103560df4857852b1bfe1a0cbb4863f027616a4256804b0ab514ae55a82148357064429581ab0d0645848178cf48a5706441be82150a1e1cda0d5c17711890646398909107f60dfc814852b087e1a0cb98947703224db4546419187f60dfc814852b087e5cc43418255049e1b24a238a1f0f5a06443d790210ef6418431f85a72e02) (q (ReplayFast.packedGroup 6 0x1f363e685d32f092cee2858724966f0b747d64b21964241ac0ed90fc9643074c0eb90aa94eb26944e741898a5a06243304a2b8b521ce24d2c031210d064651587f3134a1f4c0c883da945756144d2c7d3134a0644a5549a5a5d644bc1a194a902ee1cec4d287fb0ffe1084b2e824328ba37f45a8978d081e573a4d2d12f24c23b7c5159069134928ae3ff87fb1332371250dc34519f52836488912c87db088c1f690d087cb1ffc1f2822307da4b7a1f2c22307da1f4c1f280231d550f9611183ed166e329450683e517b528364cc8dbe8f6f05e421547939f8e1f2c5ff87e92ade1a2422343ed8fe61e4c3e983ed2c69179e24c85e68f273dcc3e9843f0f6e52a43fd87ff084259743c98caa8f6f1ffc506912f0f6e1ff450d8a2b1aa20d14785952e9457286c1118a2b068a54bc1208adf14ea551449e88b12e2529d624a8633175528ae35f8b2102464b2c5dd4a1b8fa63a8c59d8d570c4e41a46e94a0d8ffe283489787b707b21f4c50d8345145654bc1208adf14ea551449e88b12e1e2f4a53ac49917a528ae7518dc316764c6c24c812b2102378250dcd571642352c35f849902560e1c5dd4a0d8ffe1edc89787f31aba381c1a291992a5d1ede3ff87b693f7173466292e08f6f0f647c787fb19560904a548edf068a4a7ca2e88a7117a0e6c6fe43d98fa627bc3db958507b2064494149f18c8a478a3dbc7ff0f6d25d64e9909e8f6f4bac3db89ef13e227ec4ba49f18fa652a40118cd693bb1dd497649d9825229d2292c02b0a4926963ff8a2a92eb0f2c4ba499b8f4e4b12245c57f091526468ea901092db4b3481649498f9e403238ec12f0e3921fe1828990908f03ac8f44843a63244e23c9c7570c8725bcb3a45e9848230ea26ecf3509ea454a254d7ab238d0ae63fd832e8447186c91682230d8e02c437782b902ea13747d284a90c362cb43e987cf0d8e0ff499691748163088c32182b90f9e1b1c30d87d3295217a41fe80b10ff61ffcb2e8a2b1dbe2f844cd8caa81630d44a58844901625dfa2f4c7292f4e08542f4877522ea4d64a4d468193e2276421989dc8c87186c3e9963509bb088c39482230d8e1bbc2478223295259d44b7890b0fa6190c36382b909ba59d44b7890b2cf61fec3408dac8c87085443f86428d0355249fd8681225611f429b87930afe44023c9c71522c513763fd884684472e1c111967a87df0544421422387de18cca548a6b07de18b415c8fc70c3659d44b689a50f26286ca548429057229ac7e383ef0c5a2694b3a896f1292242c5069507262a2b9c3418bcd02ae257c10680ff0ffe15fc26e865d0cc216f40da81b328c6088a3c9c7fb20fa1ffc3c98edf1f1632ac9858dfc98571fa4a0586b8979b4c545739701089e502a5e2c0e11f29286e50d8b878c3648b250dc7d321222e1c50d94a90572186c7e389a50ff61ffc3c98edf19563a6cb8d49a58f960d44224956f248a269433e4b87857252a43e58b012f4e08543648b6b897612a4596920694372c043e992a68bd35e9c10a9225143502f63e88c4b01790c3e2f485c5061d2c0630d922d0ff649843ff8dc5133232aa3a7cf310e9d29ee3a78f310fe129ae10a850f07dd22ee06a88ba94ab1e9c97c85f294831e9c7704a1b897612a4993499b868a490a4a8cce91cea04a44a84797ad0e5ed41dd427984f24d7a362d743032d0ae630d9585057116ae36487970d890ae63fd927b02ee186c3e982b9085245cc19b85aa933304ac4a8c79520ba1f5243fc6a90eea1f1c44589c12ae116ae1fc8f16857316ac0bc87d302ee085415c94ab22e612b46158736840314b4aff820110fe161406988d0923b0f0c28484d118911a1e8d491ab09ee3d7a15cc7d3295605dc2d5842105720aee287821485730aec15c8177042a1b2430d959524320d6c74a83ef26b234b436242bb8b5605dc10a9273057605dc10a850f02ee085493982b9054a3eaa15cc5ab02ee108448e86870b9a1b247d284890eea34b467a8c2b05722e1c08c8872923b16ac0bb84210d0e1b2452a48db8b8a236c5cd45ab8c361f4c7c081770c361f4c1fa91730b5627ba44ec52d2bfe21fc67985791789211e3ff8dd524363712343c68702ed1e5e38691e328910fbe3e9873687db1f4c01183ed07de2f92343c7d30355186e3e9843e8b570cdc78b449bad72453a1edc3ef07b62ee221fd4ab0047109c01142c380fe02ecb4142399ace3db20cec6c913c9066e2d5855a81535a84053cb35249102365e7880317e5008e0c88023014e09148484023a122008c16180a70e1e4bb2011d091014e008c0c882c325da1c141a483772d524872011c4252122029c0c882c30692008c3d38d3f25d9008e05382c303220d24b518023078e182c90e4023804642441618191014e1f2c773902525da1dd48ef884680471094053819106920b0c1cb86c70f961e5c1618191014e1ca41a483970c8606441a480a7058651fc2f18451085a1b1c37785d30bae067495592ed0eea477c11c80230972066c03f80bb041e29ac6ff8fc91359008e053819106920b0ca3f85d325da1dd43e594510c360e5c34392ab0d46175c0ce94d123be1d6436386ef091e0f1c19b85bd2a7210fc6ff808d0152008c24d443facea25bc3ff843e815302a4632419b8066066c76c45e38f965a6430d83c4815302a463c449b811a2dac24d88d308d6) (ReplayFast.packedGroup 6 0x53e431580290692032406380c5004e1f1462896c10d3a4c3c8fb42c3852e006401586db05fa0b0c31c8635098626d41af8497217e02ec0638175067a30d45038d8a85870bf436d8297217e02ec00c80c500fe009c040840b027e085c1618e5b0a2e0a6cad449b587c627fa205c62b052e53e45cd82fd0db60324062869d217e031c05d808500fe020c0ba8eb1067a30d450390cf064a3f64324914a85fb0a5c4da83df137d0a5e3e286db078e0a5c31786390c6a0bf42058adf06920c3c46d931515fe10941f48bd11b123b9a5e8d0b51b1208fc7eb8dd495ff0a5c17e83c70c5e1f1436d863515be0c3c1a488db262a3fa256fc40b052e18e41af8adf08522bfa5c4c7f51d612bfe14b83c705fa18e436d87331d6218bc3fa8d59262a489c46d4adf8db63ac412c8c35066e08fc19280711e6524ee5b983df16f1102e17e83c7052e18e431786db0e66102c1a488db262a1b7246dc7c50e0a1c3c84b46dd91b630bc262c7f917c1102e14b83c70c721b6c39982fd0c6a18bc7588ee11726125c3fa8d59262a1a0c3ac87750e1e343432e88030a2613145ef435f87d2381a187c42512750bf614b835f05fa109475882970c5e0d7c17e8adf0c721b6c399842915fe1b6c3fa8d5903ea108424b9387061e243c4848803127222f436e86e50f360904710895519223cb42054aff8b8216fc1f18cca95bf0a5c31a86ba85fb1f1431c86db0e6618d43178adf084e107c5c482fd1dce598c24b85e1121e24e4a918aff189e31dcb8b8c6285fb1b6c20f8d8903ea1aa43af82fd10063e2c9c38c6117a2374a17ec77505f9362636d87f5100642d46ec8f1b17a308fc7eb4b89884e107c19b8f0b1e122e247f4902510062cbc6a58c5700e205f41928f0c97130fa46dd4adf8c6a18e431786db186a3ac45cd823f0d7617043fa8d5903ea3f5c24b8dbd26f2568235dc3e31d590d7e14b83c706be18e436d87330c6a109c20f86bb180a30645768be113af5c5c5e546bb8f8a18d41a486db0c5e109c31c928f13ae236c0fa84970bc2243c49c86e50dba08ec35d94510f5a5a2452b85dc91b71fd44018be486bf0a5c5c48429052e2e2431c86db0e6618d47588adf17363b845c985c1092e4e1c46d890f121224e445e88030dca2e445ef835f0fea35642108a991776494c6c44b898c6a18e431786db1d623b843fa88031e3631e45c44b9b97360f8c1f48ca0972b2f441ef8b9497372f5c1ef8b9a95bf396c56d83df15bd3b867708b969e3707d46d34297852e10946514f0b87d23712784c3e91b293b9e1f48da297432e845ee4ee187be2f4a756c3e9193936b64008b9c994f0fa46534b999b5a2e626f6c09b01f536f61f48c9e9b5b0f7c5ea4d599ab20f8c1f48cae9ab35a5c5f24b93979e0f7c5c94ba187be2e82653c3e3194d2e267eb8bd4967b0ca41918c3a927b2f4c24b8bce8bd324f42f48b88927b08fc1218ba2852f0a5c31b872b078e1f1465186db0c6224ee1a484271cda0dfc443c3a30a8f5b044ae94e1077e03440ab42a1883e312a14bcca3052e0f1c2a38eab167a0fa436d83490f8a316c6f78d9b1b7a569403884970dca24ec49e8911110e17141508ddb04c60f04753863b2d521ccc3829350967b20141a486db1d4e07d431d87331002371424b86e5127624449a485c50b7a378c69f93508a8f328c1a482970f8a1b6c1e384271d563a9c20f8733167a0fa462d8def1aa256942a38ded2f1a1b3c54e977e967b201420f86db03ea084c19b807110022cf40ff8d59124a36b26accd59167a084c8128de302fa3c22755cea3183f307c754c80317b13a8e402880117c130d61f483e31869328e7568b9d973a0fa41f18ca2973b2e741ef8bd89cb70fa41f18b069c0f0f8c64c471786921f1431d824b849604c42f692492d810a5e14b84271cb50a5e11d87c5078e0a5c31886370e561c5c1a48b479cda514238bcb4718f10a5e1e38ea7066e08ec3e286db03ea1ccc72d8349083e51447498a571c0e18ec2ff8e450e2e41643518451089e487cbc69045052e035c85885b09cb71b6c72d4e6d8bfe092e12596bb21665b02125c3bf077a092c48b4e5b98f220145b84297842640c419082971db539163e283bf077a1c24b544e07a1de17b4369416782ce3c6c0b4906e93cf1c244f34e038f8a00b41418a189bff1f148f283ba9b0300046c082d1207d3786400832e9b5b3c6c14e91069b17451414e8f36949b362c5264a27878e289a6d4d105052a3c6a0b3c16702e23bc2526cf47149a3cba6c5c297051a0a6c79f4d87ad520f026c1c60b27212806a648a009acf00b41a992949abb0d54b7c4d578cfa1b640ab4d2da9924b32294c5290aa1348eb4595728dff090c37f4d0d8f8a33ee3d387ab212d33d64018ca299d724d4a364187809a061a27ed1fb09fa15624e1c7cb1385338e9ec945099af014412f4a678f9611245334c95a43a042cb604c798db64bc2639cce312a91d4e7e387cb0ea531461a48027018a382c90044af813e12bc15a41839c161c240c14bffad8e3de41de4bcd803200ac26196fc8e4b139c392426f88b209ba5d5ca9f0aad270e22489c296b3020c5ac4a2bacf61b6cb39967b0fa6064436d8a2b17561ce428781c3056928ae3e9967b0db628aa5d5c7d32cf62eac31f923f29552eae3e9967b03221ae438d83fb0a1e0ad45a8c1c51519))) (q (ReplayFast.packedGroup 6 0x7d471f81f52445295e06380bb067929068e39138939b217c06891ec92ab006c9b3493da38e14d246dc93d17b5230eaba9054910f0c2c91946958f7e1a5483947cd86524c023c4c9812e5a48ca3b3ccdd0dd707fc0fe8d9a8d2b034c3458afe8b2f3fc476484f51fdd13ee78790fb09ee43da26ecff11d9213dc7fa44cf80b601847b14413a09a3b7427a904a87df40ec82143c7918636621dad4c902722cb48594397a8e652ec3f4435fa6663da2190d06302ca13d485342c589ba4542150c57923ed0a6e1799342852f15e43c342679fda3f7c201951884c71e8c67d424ba2d215b48b74151aa663d048b28d3d106d04de1978b170ec21572098c5ed151902a605480c5026204dc0a8824b00460d241e387cf18a21b1ca3f841f2d5209ba125c1510e4e04c20a8c349015204c4bd380c9018e031405d8027078e55449728e0b00461f2c44483c10c222bfa09bc0a902621a5439380a90d2a04c4bd380c9018e031405d807f00ea00ac0138019010600a404082970f0a55445d0833d1d6204dc317872d173a085c2dc835f2af6164c0a8875b12aa0f8c99d4151a39645e48c68f85220646947fd913300c2133c17d829503960b3493c413781521a5475880bb0032032406280c72aa204c4bd38785004e0f1caa98d231a1a05bc9fe845923ee432c09f8dad0d662a32098c0a9052e297c1f489cc815304dc13187d101520d241e381310d8e0e5c3c494510e521c9c27d9614826304c40548137052e092c1e382630c5e0d24b198427084a2d8410983a30e5618ac44392fb20b2391419085b102a2487415096a90d9e099c2cb4151883e0ed4384870f137e01343e690ba826302a409b829704960f1c131862f0fa20d2420f9451084e04c45b082130e56221c2bd90591c8a0a6c19083150e121c3c77496a30c0e104a09bc3c70152236c13181370dd601445204137878e02a413188db084a0cdc375841f084e186c52b8023026e08e439b86290bfe054410a86ef058a1d9c08183ef229a460402582cf1fd5295e05483c7084e107c13188db084a0cdc37587d1069218bc396862b04264d3452b878f0782293409d96a90c2a312c76d80530d92028438f8321179e2fa45708bbd2e2e2fb252bc0a9078e098c46d86eb084e18ac2ff862f15f23a9a520c24f07de1e22375c34906fe093c12a83ef1db10a6e1e382630fa202a41a483c1052e1bac125862f083e109c5b0821305420a6c5ed8ae9178e5c5c60a48db84c60a5ca90824a910f36741f48bee89f7109c5be426389f6098c05487270046098c27d872729551c5e38b832324791c5e5c18327184513ee0548427052e02a412582630f9e0d241e384fb11b61cac443840b0e2e295c384863b0f5a4c548f9488789f60a5c054824b078e098c1a488db2466113c39581f52a9a107c3e7837f084a0e8c90b91ef2d8202d41da87090e2a01343d6899b0ab23d2c4438635262a1772443cb6104260c8227dc29709f51c5e13183c701520d24161c40b04fa0b0a375cc0307d236fa27dcd27184e0fa46fd42638152109c0548263087d12ce73687c506920dfc12786e915f234343d6426384c602a425983c70f8a128c1a48e6c89671f1413180a906920f1c1bf86e90a8e425c4ae8194894718d439687170f8a0d241bf824f04aa1bac00a4267809a42ea131c0a9052e0f1c0ce824ba3e230941f48df8833b0d243e2830f04960d241bf8425110d05be3d08a40815302a414b8b9f0e5a58d2054c0a92c6a1c9c5c540a99946467439b83c719461ccc31a80a917322e84758835f033a13445c48fc704c61b3457c8d23089e05bc7e387530ab6154404d956301ad098e5d08b9909a21ee41e38ca30c6a067475887c5091e1b9c90d922b09f6243c333858f128647dcb8a8b950eb2380c28b826704c65b020a8c4b309460544587487b84420bec43d4affa03a47da1f3c3e71ee12be6b5d96a124650fbe3d386cb0fa22cb41f7803282a305443c78af9050524ee12984bb2c291236271848c8d9b1b3412686ee84df3354137478f8fa23572293c7cb0dce2daa0cad2550f5902a66518b8b2c6a18bc31a8b990c721c9c0ce8eb106be2e8426880a902df36845ca40a99712328cb1a81950ea602a434197012e2a06dc2938a8481530f1c5c487cb194658d45c587530c720d7c3178b990e4e2e8426887b912763ac49a283370c6a06740ca842310062bfc3c9816f0f1e4684818878b0a2e1b9c8d180a9212d1e3e192878f17be2eec155918a972b2e541f48c3497332e641f18dbc832b328c0ca862f2c6906566518b8917160f1c0ca9634986b2e541f18c9a832b1c9c31c863508560d440ca8a6697a34af48184b89971235625d0cca717412e4e33e8a8c97170a5c5cf4aff8182030c2d688c7248e199c247922a890b51ccb9d84eb090a197256fccbf1ad2392c6368e4d068a3f32503c27d1e491aee2e6945b29b1067635d8ee0832b1b2450387c52d82151ca759215033a08540ca9594946b1b9c52a4227844e4852503c7c5005a485450c49ff9b0e425a1afc35f172524ee61a893a937f1b3c54e8a3484bf097cb9393fe853736a4146829b1e3926d61418b350bed145e25384b916590b0e52b90ee852f0a5c21f82c2826f2e2c1f48c64826304c409b440b8f9e3252161d635052f0a5c013801900521b6c1e382c305fa564467142fd8c6a) (q (ReplayFast.packedGroup 6 0x45c40c59166882b3d0401b805b22be01dc039916d0ac6092406c80c10a822f142cd8f5105920b3447e8a4d22ba3c540c094b521b210648b2437b80ee01cc8b6916f0ac60dec2fa845d082a004a22ec24900e645b406c80c311fa166c2a2941722cd0dee8b781d100ee01cc8b685630492036420a89312c4223f4322859b0a7a15041bd441580b63d021bdd1e322d50926544807301860924386894284932a240618b091666459c9e2847b282e0dec37890590e221854304908d0492457c07a8840849301748b7917100e645b406c80bf018202ec3c682491fb6013c0778357165a443422e91652842444c43f424980e645b48b8878d05f20c6c8b781db00ba159406c80c300ee559443f892d22ca1db439d841522ba54c412494d1176e2932599c07315c645b2584c07322da2a244f5916715c713e47a04a8980e63d5a543c47d147214dc260915d0e761bb4a3e91369507062c8b440df93724572039cf4100b603cc7ed803700ee03dc88680f922be02fc05d884102d6235481c8917021617d430a86110c16185c8b4824b22de07445418073103a208447088a101be4e6c26a916522ba459c2368d83046e014c0194a839e8203dc8868841017e05ac81c89170c2a042ca998053216d01ce02d80f901b202ec0398a4d0a22273c195846d063e53b2505c84102d61844935903888d73d04886884102d640e448b85f50c2a11ac8b449718126024416681a1298a457244dc917207103a603b8f4100b624c444d88351052457c52680e9226d250e7a0916d1eae13e49e2916691ab44347a0884102d6498c81c48d38f7e47dc9d287ea8e7f1f2c61f8f5a85b323ec04381bd0e7e0b6210bcbbb042d0c3e3e283f12a420c3a45bcae302462e5a40dd67716660db2409c8031d151a9655f8a0b0d491eee59692c886231e1c18887848f3f244498247698a9216c431a84bc8e071f4c01194ac8dfb1bf4584812519651bf696e81231685137e238854309be58bc048411d8f4e1ea408e469b8be25bba34cc5eb0985195e32b8d811f11188600e93ba8acf1da428f44b38c8a1a6a235d39b09b646dc37d91668873337c21c8c452cd630f221ccc25188a3202216c7d31836088a1e8c3d110060caa1e8c0a90c422f3a195c32b1c790f3625c82152afd0caeb2a832b1ac60f3420f8cb6879b368c5f983d118d20f341ae846a87a30cac2108d62879b0cac6b18bf31b461e7c1228beb1512276411e842118d10cae195881b1a2d0cae0fa87271c662fcc1e88cb70f7e1eec13583cb068a07d45438a83079a22b44538943246222cc4b88399065610b421c814d0fd61fb45f587590cce1a3c34c87032c2e3ad471287991c6e19341888ecf0ace036440943cd879a300a235cd17196e07d49a5823d064622b43938885239a38ca1e8cbf31b4612cc5a4881b1a2e0f442178c091c5a07f42128c69064611ac46988d5117e22dc7b786fd12ce38dc71989dd17d512ce6d184b30c5e1e7a259cda317e61efc5f58c091c5a12cc2148d17270a4cf43108c69066e0534191909a903712cc40d4c09900a368a601d6b3254231a40918429169112ce2598a898c6a3862259d655151207d46018cb707e21c9c31784b2980702a41a2862f24062faa600c3f127092fbe21283368967109c01184a306921efc2594beb97d6365a5f6c32504d65ad49a54bc786462f1a5f5c8031c3d2fa61928bc6926f09046108893115624dca7389b38f3626ca5efd78f2e7a390a5e3c23d202d1c5e38b8bc697b710a49fb4bc79bee2f6c1928c5c97831aa47e386ad01ad094e1fe898c849b094c1268032977f055c6478154977b578c32f4bb78f5a08b408c8e109707109c212920a865b0bd4145900e81d303a4168932903fa0cb21eac0a907aa5a425b2cce32ddd227e10e889f05165e7a59ccb71040e2bc663c8ed5194a08f462e4aeb967248340ff8dea95cb2d940ff93091bdd2b8630a81588d6b1ad45c14a4d949a3c5a56ec9bf1f7524663df871b177a3d6a47cc3f128a122e60f68916913b3d947b486491e1d181630c861e899b108cb67420184022272204c23f176d101e7ba84e687a71adc54643478abe5934265421b8a8a47ac1c24203818202fc22941f787021f5c3ec862f0c7218d40fb86b724b6401c593845516d60f4c0b18f5f2356428c9a6814d09ce2fac27b91a883ef18d4317838103ee10b42178b6b1eb62b745e08ed7177d07de1e9862f07021f640fb8add178207f40a6911b2e5641d20fbc3d30c6a18e431783810fb22bc47cf81f7180240d457141f795e20f4c0fb8ae508123024341970111f25c549e441f7868e0f4c0a687bd246e16fc83a88b51172080c0fb81fd117e246457084070c0a180c26684d10cce2bac10d91f70e1e4232578c3d30702115488d81fd15e123e6353838103fa2a34790911520ea02342ff805b00de05340a48bc113923004b82842f1812232422a976111f21a0c420823104e20bd488f856d2c412ef60f6926c81bf037c6a74279a9d609e490a455f8abe14fc4bd4b35966a08b25ddc1e303ca3d6a5d4cba906520c9462b4ba998e20c8c6e24ba1a7c249a25cfc80318092e66a0e830b25592e5635995af0cbd275e60c8be113ae30125c5c7cd16fe2f541938c0e8f9b1f3497f8dd497131dd47214b83a46617ec8fb4b6b97522c3e5f28803185d2ba606a92e694bf) (ReplayFast.packedGroup 6 0x45c44a780ad1a7e1eb43f0800887c307cc10d43b9801a03bc10d437b8c220594846431f8a1e0caa10dd10d14163d02084c00d0186183428592d528e50036061800d019a45a428580df046213b41f091fe81bf142c309860920fd033605f80c1018601cc8b6916f0d56443454f8fdb1e8200dc07a915f049203348b580df0a7a16442a2810922ce45c423e82f904364b3c7a48a4c843745b42a2916722be0b2416882cd226e457402a878081bf03348b580bf0182030c039916d0d56443454f8fdb00ee3d0402d80f522be158c12480df05920b44166913722ba26e4a1391710e760be43c68daf12fe19c49b4890481bf02fc06080c300e645b4355910d153e3f6c7a0803700b603d48af8563049203644ab882b106223944108907168a10642ce831f24fe19bc5b184db22ce1bc4376850f0e650336039916d0d56443407a915f017e03040618a9f1fb63d042b1824908ea15040668c1d1056209c47288d71d9e19a428e40cd80e645b42a0824901b2030416482d1059a44dc8ae94270e76147c47a88d7104223f45a283250b390036039916d22de158c124837b22d200347ed80cd221a03d47a0915f006e004c8b58541082a2f1418e8f5080273d0401b80f522be004c039916d0ac6092406c81090b363d4447f8a4d1052255c16482cd01bd042607a915f00ee0184039916d0ac6036406180bf017614f42a280ad129e459c8ae847d2ae20bcc29b873b021222349458891104220d4ab2841903ae423402a90d902262efa084c47d28fa3d2489b40cd80be3d02056c53d0a8a28e423e916680bf0744039916d0ac6092406c80c3009e2404494859b0b4214f42a0854522d6459cab886450771013e0f9824900e645b405f80bb11ca21040b588d52072042c48b85f50fa2182c5b180cd22ce11b402985f1139e2d92009c06100e645b42b1824901b245c4027915f01ea44347a0801322d611d42a0859b00be240447f810911e6159a009d171009e457c7a080f5221a0184124807322da02fc009821b12f2240447e810904321dac056884102d617d444d421b809e457c07a910d03a23d04039916d0ac6092406c80c30ec61d9410d916702122404494859b0cf614f422ec6452ae1042612480bf11ca15bc5fb85f5211a05ac44d40139e8244340e8807700e645b42b1824901b202fc009928911fa23942cd816b0a7a40e423580530be211f495f404f80ee0184039916d0ac6092406c80c3017e0c6c17c88cd120223fc47e8821105224c40c08f150832076c8b290d91e821054846803722d6044c4b8853d0a8a0554b689167076e5dd41168e10801b0dec8b4806122de0924039916d01e203bc8af910d001a45ac03e804f22e20be43c68846809f45ac23a80ef221a03c48af8f4100c201cc8b6916f04921d64084804f22cd04262b1803d0abe14fc7a8890111fe017c14c88dd11e60bcc24f893316ed013e8b580ef221a0744078915f1e8201cc8b6824901860304027915d05e625f43788cf30f0a4e3c28781f4809f013c8b580ef221a03c48af8f4100e645b4084841905ca1e0220ccf41149a1c6489b410988ea01f4030807322da158c12480c3017e030440e88e111424b8c26a91650de217d42fe8cf30f0a42343f187490cf90036077910d03a203c48af806100e645b42b1824901b2003440e8825104223844838d4f0832166c466915d08da14f451c9170801b03bc88681d101e2457c030807322da158c12480d90212166c466853d22e211748ae82f31a9e0034472841888bb28e44b9870b238d0036078915f00c20364061800d08de20d48b3928b009e143c5434419849201cc8b680f122be23348b8856301b2166c29e894f01de44340e88f41018602fc26a89590bea17f4378908d12e633cc8ae87db179224ac33d86452d8614d43d6802f0f960572084c0ef221a0184039916d0ac6092406c890111fa239408480131e2a003442090d909aa0b9e2fa96d0821303c48af82f905e645c48ae874b02120b9c519410981e2457c179915d05f245c47a08073021245b21bdc07322da45bc2b1841908ba45ac24184711fb603c47a0915f05f20bcc1bd917122ba240451c88210213026c2a689b922ce29340844471a2de106422e916b00e645b42b1876d1062241c1bd915f01ea44342388f408edb45bc20c8f4108ba45ac039916d0ac61db48af80f5221a11c6238816b20711db6241824905f20bcc1bd917122ba240451c88210a7a2d1418e895688e302fc3b6445d80e645b42b180bf08ba240447f882111ba23cc414847122be03c407a8fdb221a150451190390edb210430a891688e30be41798f4122e20924039916d0316459c01e853f021211c45bb849f053224ca22ec24900e645b406c859b0a8214fc7ed916701e2457c17c845c883301cc8b6916f0ac6092402e8fdb01e203bc7a0915f083223341bd917122d6062c2af916688333d0402d807322da158c06c88fd1e2a1db4420437b849201cc8b680d90b3614f48f1824900e645b446691710e1a253cb9d8e9519e50176039916d22de158c12480d9018601dc1bd908d00ba076c498883d11fa24bc2cd853d0a8a15048b3916b23c6191433c85f5282d0dee039916d22de158c06c80c3018202ec1bd910d2ffe3d048af805b08323c543b6cebd21b111760c5917088330924039916d01b223f42cd88cd0a8a)))) (q (q (ReplayFast.packedGroup 6 0x4fc23681a11cde17c4009915d1a7a100c0248d750c9245ac2419169049654cca764049880601e4954840300f20614221885b0ced004e8b282bf05920b84172915f149a118c3258bd70cd22f52006c04b00fe1ea43d2821b1082042c46a867d075e0d441a983490f7617d430a91652aba04e409f846d22d2092c86c85f10e3a01e4a9984d511ca5f0c944915d060a11cc8b84009817602fc00487a5002644340068fdb1e8201240d0816b11aa40e41a4804b07690126004800d1fb63d04078915f00e645b4024916f0ac6004c88681d1009e21b45e4915d046a0c7c08a80bf018205ac46a903906a20d2402582bf012e04e2027c00d1fb60c7c078915f009245bc009910d00e645b400480bf250a118c8b283af11a90036024916f00264434039916d0d56158c12480d900ba166c47f8829001a024401b8f40801b017c81c8013221a013c05f81a1034a003202ec07322da151402e916680bf01cc8b6804922de004c88686ab0ac6092406c803f03520b9c8b3805d2c62024202ec04f00e645b4061853d0a8255c48b54013809245bc00480c3017e030454f80f51fb6457c02e90390026216402f82c9059a06648ae90d903ae08d415f81a702024d6a02fc013105602fc06080c3153e3f6c7a08037009e01cc8b680d927e63074049916722d614f4ab8401380ba40e405f80c101862a7c7ed8f41009245bc004824911ca058484681151d7e0d642fa9169019a3b3c009405d817e03040618a9f1fb63d0401b804f009245bc00487a50f560924039916d0176043c26990d903ae017402f822b06ea273c236825d04ae1b6c37682c922ce15149f988df093d017e05f80c101862a7c7ed80771e8200dc07a915f00e645b4024916f0ac6092406c8a4d226e2d1406d82d1103e0be4179882922e2457460e8093015a45aa02ec0f522be02fc06080c3153e3f6c7a0824900e645b40288053149a44dc8b38b4505a24ad49f9404f809200243d586450cbe017c0d08009017e04640cb8351009e3f6c07788d4809f002402f81a1082e459408c80bf032e106c69e915d009245bc0ee807322da158c06c80b322be03d48868f410d56016c02e97c3009e45a2059c00900be068408c80bf032e106c8ae807b082e459469e804922de077418d82cd1e8201cc8b6804922de158c00487a90f4a1eac12480d900b600dcc028b1524fe29348b58545176e459a02fc07322da01248b785630012092406c82191fb601dc02f910d01ea3d048af805b006e02cc066916906620d6484680b92eae43640cc837b011e459485e8826817300dc02d807710b2216c410882d01722d1418e808e86f73d0400484170366058481c4359822a185475f4331809203348b4916f0012075c0ed81dd21b242348b283af28f102ce02f910d01ea08647ed804922de0cc4059805d082a45a4009c01322d50cc606c807322da0924024916f0ac608647ed805f221a3d0407a915f06b20b9c8b380090cf217d4198908d022a3afa1acc0371252249c49588211052240c5a2808f064a1682198c04922de030c2fa85fd282e45a2173c5452c623b8a02fc04922de01cc8b686ab03e608647ed8009017e3d04420811502ae185402f9168843301cc8b6804922de158c00480d9017e03c40778f4122be443402d86ab03a20c7c198916508c60bdc942886b04323c5433c82e721b10cc608a94c6863f03bc4204109829a2c62024c049021200243d487a5017e19f44204049821200243d487a5017e3d0402491670cfa42340b086b3207217c4287863a80930c7c86c80bf0182030c54f8fdb00e645b42a280771e82016c05d8acf22be042400487a90f4a1eac124867d211a05840e986b3207236bc1ac810f22e20cc48b282f700920b2416882cd226e457411589cf24260afc73384cc809301cc8b68545049201dc02d8daf22e200243d280bf0f5219f4846803700922c548b497bd22d50c7e05f80c101862a7c7ed807322da151405d8acf22be3d04084819912ae209c46b86b306b209dc322831e833300243d487a50f56030416482cd03310c7e265916a821318442fa810922ce01cc8b68f410c1a45a45b188e31052030c05f80c110822a7c7ed854508310426039916d021215942b08a8322e106667d9915c82130424308908d001202fc0608f4102c240e408780530be204fc1a5834908a504268b280bb018603040cc910d159e457c17b81091fb63d0401b805b00ee17d4004824901b218343089169211a076441e883702c223ac52690391d9e08ac0878e1122d506661bd8f40821303bc7a0837b221900360cc90d880130ee47ed807322da04248b4800d0492030c05f80c101763d041f0910d0d662b3c0048391070a459c287831f0dda45ac0fa8ed10d4217d43228b7a870b08ec05d80c301824434567915f00e645b401b824908de1064415883111ca23744838b63070a127c5d987b90e0251a4a3644198d6600dc06c80910342084a1c8d15f226e106495a833a863f11f428786b300aa1bb497d887903ea1a642608ed107221844307896c801302ec061800d018204248b483b907c244345678fdb00e645b429e85410a8a45ac8b3847d001220847a48418801300341dc8fdb00e645b42a291670176030c06083e1221a2b3c8af8249120200242c8831e801314f41dc8fdb00e645b4006854122d63cc412480c1119a) (q (ReplayFast.packedGroup 6 0x3af48464041806e03844788825120e16843538212807b2b8c7ed800d221a00f402080c723d90106006910d001e3d042a2804105924fcc418890712f61a9c4e64041801a44349d49165001e3d0402d80e100ee002402081a11dc6209c46b833925ae0bc4183830d126206048ae917103b207548b78f99211a43648b5811304e62bda020c00d221a4ea48b2800f1e82016c2a280e100ee002402088ff11fa23cc19c82f1060e0c34498818122ba45c40ec81d522de3e6484690d9154e45aa020c97b0d4e084201ecf411fb6457c02e88dd1e82457c7ed805d10422d1414c8a4d11ca016c2a28043091e01dc2c380410032009c0428555007a29e4027850b22d101762a2882b11ea24044ab833b17660b24166913722e2457411489b906260b048b5873b2ff901068af8f4100b615140218077001a44344728821168a293414c803d20720144020804f22d2017430a971c80bb016c846850b00ba36bc8b88479046211b42ea84871886184c24f83750db629d202ec1db029645bc3068bea809f40e4006910d08de158426b838b16c6127c3dc85df0bea1af409d971d28ce06cc846894121b2074c6d78700808340e402d802f01fa042c086908d21b2074c6d7917108f245a4237856109ae2d8c24f87b90d8637cc380403d801a44340b0908d007a45a428583590c2a3afc017811723fe13aa01ec46f16c6127c2fa86db1d7e0e8c21289aa801f15942b191711b2645ba006cf4103e605ac42090390216086c8b7800d001e185457081572da2102c06990d926ca5cec276916722d6141c324856922d9003e00681f3043645bc0e8816b2072210408580e322d2092c02790d9008203440f6800f00ba177c2f886f522ce54cc01e846f00be04e4a64804b1fb6069426f876f0a8a45ac29e84e122d9017e0f6916501a20744071800906fa1094a6983351fb6457c17b80e880bb436403c810b001204ec09e85ff006a0144029841f084a0afc19a8a4d02a1003e21381ed0846068406980d1018a43648b781d10216038c34d91672a6600f4007815907025a641de8cfd0f8a017484495f50c7a18fc7ed82b509be14d48b5405da2d211bc01e81a103da459406980d121b2092c8b781d101c6016c2ef81c51fb6017426f876f085201248b5853d23c1003ea99916722ca436412591690216016c2fa860b0c2e01747ed804b001e284ca7295868083013c0f9821b001a05ac81c8841021623540ab860b2d5201047ed807f009638c46cf805f084e57d4314862b0e69017e0b5903903e6210410d800d009e23540208fdb009601fc08581570c161f4432f83b5027617c43138629012e54cc37540418216055c45290d9049645a48b781d101c60694020842700bd010601b810b02ae17d403c805b00121a6c03991672736137c47188e5008245aa02fc0870c161f448b7810b0012197c02f8093012e04ec02881792e924f449a98a4d15b1025e8b785f10c4e18a43159533004619aa049d16922de042c34d8073027204f48b380510bbe18a4315846f0ede2d2c29e83e480bf270c20f8073027a189c314866a809f07cc10d824b001a45bc0e8816b2072210408580e300b6002404081e715ee5b4445285f500be3f6c03b804f034207fc82f8197298a1914222915d2c4219e417f892b22e2240c99f857f22da3d5c8b585410b35017e040955d03720294222955908ed013eb6885f503ce45a40858037009e45ac02f869b00e6459c76785432bc1013e0f3810b009e017e213841f032d013e03b96d10bea079c085805b00121a6c03991672736238c472804190524a2477182f11c5e45b2006c1f3043645bc0e8816b2072210408580e300b600243d587a50f5200347ed8077006e013c1c083af06a20d4c1a491650d36459c039804122d2092c049805f21b202040cf940103ce5b44a0181a10a4a38bc2fa808f139e45b49a98f2a80bf00dc8b781d101c6069426f805f22d5024e06882f10cfa4a242fa88e52735017e042817b22ca00dc8b7805b00be023c024d15d1a7a0122047c077057e11cc1649171011e0c1443a4041821618540ab96d1018a43640d284df22d6120cb9d91fb139e2cec89b847300824572039c10b0d36459c01b84f12a6613e430a91fb22da4e04b68916b299243640d084de809f00347ed87a503e6086c8b781d102d640e4420810b01c623549268af72e5e2b8406280d122ca43642fa916904960694027928100be01c47ab95330d3e014c2f8916b027e19241a58bad178610bc5eb405fa1b245948b7805d22ce014c2f8813f06ea0d2c1a6913708da11f402084d522d645744718649186e23cc39d852280bb459401b807700b600249cd88e311ca20a4944808f05ee0b2419c915e809f45a490991370026459ca99846f09aa238c41493291dc6457cc0f916c80271ea43d280118be22df2006c7a90f4a07cc10d916f03a205ac81c88410216038c02d8009009600340f681e721b2004cb978ae10022028c9099259289e17c4314862b2a66346a008c24b22d217d403c9165009601fc00481a1001e08d4019846d00221354472928905ee0c148af917105c24eb2008c4f11eae54cc2a79742801f45a403c915d1a7a3cf4be1883b0022003c4728891056213541648f57268e54ca009c1e721b201e40f6916501a2012c03f916f03a2042c1c0835106a60d2459681530272) (ReplayFast.packedGroup 6 0x1e14913873b0d9214cc74a84ef012e0c7c05f80d901ee03bc0ed87bf0c6a18e47ad850d0822107c3ec80c72ee22c841738339065e1bf410c8803048f1c4c58341db8d92489c74a80972ee21a0c06c8a210e76008c1ea83f70662088c123800503b6008c29582b883b7401482981db0673000482890412086414c2b182cd10f50cc601183f707aa1b249138e95012e0cc42958335998e08e482143318d920bbc1138005066214ac6634331a0863b74802829326810c7ea8386831eba03fc92b9730863b030402f87a32e62034480a431b94421e12189d7010d06422431f899313ba44e2183c6930afe50d20ccc199188d0c16319863721210bfe74295d518210be6a27822285ef008c1fe89c285cf0fcc3c4800485cb4ff422483510bc6180408b873e85c3173432f945928b63dea06dc8fb0b9a516406d973283931efc8988449048a0d4498392450d1255bc80f96d101820c4c0e442b1803a2202139c7bf0f9218fa125c84327e104461be811084931e8c3d585d10a8d090e028975e845712745f58e131962357c3da8eba84371b2c377421989ba13ec0d38aa8842344f48ab41e7a336456414c8f6a83bb0a1ca7593ec83b3492c95c898a83af0f54376898d06ee0ff20ead2f31ebd074e25a84ab0e69072622293ec802f0a3c00b41b998662e3c5ba8243176106964fc8c27190608f46704199881234ea0c2d63502ee0fd421c8a4d058a2fd20a8c1af10ce225a01ec03d2c6a008c0a883d7186100f6054803c83035cbcaf185f282a302a401183db1a89052e0548d1307d22ee208cd52b2b15043e663927081d304940918c8c807b1fd401e40e3923e230440440e18b5a491a06dc04b021a06e409c40cd95461bec55c88e8818f557cb4683d707d2322a05cd037174502ce7b58293233502b64e58f6a814b0f5c002409795ee57445de40938a0a59a2047c08f21a2023cb2e808f225e58d404787570c8652aa047c3370472096421c96352dbd01ce02f8a8480c312c4286405f8d06270418c87ec80bb0a1c3e3956a8093421479a816522110106676956a807b35041eb8c2c80271d843ae8c28801f191429d400d8ae6120c8958b5329a216a427e4009883e04f2003c6e72d110016006910d000a45b435b88c3000a14448b640058012003c006910d0026083c0039169001a44340f0908d03ca45bc2fe800f000a161c7a08f5702c240e49288425027a18cc3138bea802700348868213001f001400681c32219001e0028587001a44347a08007001e40e4928850b002605e48fd40138aa2131a007cf41000e459c006910d02c242340f0861506b23afc017850b2da243640ad826309f247ec9ca84eb17d645ac2c0947f22de19940fa86491c5219b41a34007800a00348868009000e40e40b0908d03c218541ac850302b6098c8ff9668800f11ec0df820f01a6140ca0b801313a1001601e9167000a423400380c501a63d040b0903900a617c4007847b0a06505c540920509d2182436384012d121a6a007c03d22ce00147a0908d02c240e42f8800d221a001c0ef90d9020a078c8b281e522de0104062800f0392034c7ed80e100ee161c8b48f570bfa01248b5847d0a1e2a045f586e728ca534439d8a4922ba1d2c8b8942122020c143ef8e3524ee38a470e86f90de60e243238960809315047664007800a4234006910d00123d040b093df20710016020803d22ce3f6c0708587001a443400481e1000e5c740ad81572da240e41c0802d004e03f486c803f001e069c02f916900c23d5c0398beb01261904359916f000a075c8b5805d22e2025c1db87cb22ca01243ef8307169a108c0474097ad0e1fa49d98b12812707840ab802f0036056c3eb8a191e321b9c31a84c280e700f4287916680bf003488680072e3a40e47ed96d121b2069c0f0815701fa00f48b3850327ea47ec8b7800522d5001e30a8fdb001a44340f0800724c640e401f8af721b2069c0208155004e003c2fa80e10b0e45a4030805f22d63d5cbcc405f801a44340f09263207200fc57b90d9034e055407e802d0012017c8b281d51e7a457418393b3011d017e0f08155004e0c2c55e8e650f922cda02ec30d0afe4c82003cfdb007a459c020800700ba068481c803f0bea038403b8587001a44347a0805b0c2a182c30891691eae45bc125979922d6021423e805f275245943dd81dd1a7a015449893532921017e3e894e5138d017600693cd2219001e2fa800d221a0784020803d22ce3f6c004805f00ba0204041808521b245748b580070342083a003cf41006e03842c39497000e20ac8b888e5031645a47ab8ece80bf3d0401b80530bea161c23f848108fa11ecb51916b22d23d5c63d920e80bb014c9d487ba809f42fc53a4041807a459c2c3800d221a013c84681e1008213c47ab847b06b21854275815b04c647fa020c04103423f6c7a0803722be017489b8a4d26524ad4478405d808200f48b386ed17b5013e0208f41001a44340b081c12071010601e91671e82457c7ed80410f1a45c40c591690a1e013c84681612072416c749853d0dda0e42027c00d221a00249db404382161a6a020c03d22ce143c7a0804100e20caa020c00d221a0024998916f0ac600f48b38f4100b6457c7ed80e100ee161c0208f57031645c417c82130d4e010c50b89630b3e0b2489b853d13e9010e0eb81db21b2))) (q (ReplayFast.packedGroup 6 0xeaca88927518aa169ca2c83af225628f431f40db80e6011c3e3950708464a6434180db02221d4c2a58f908223036c02392990d0626143e38a4081b7011c9fd8683286a003494c8e910efe541c290866103d2169c31f40bd9d763b7a039c00d0046011c7488073244e04f4058c5cd1a7d01ce05e8073001a1a0c02389850f8e07ec94c80b10f561734b278a40817b01cc3419769001a008c02387c7286a198409e818f24e902c60068023008e3a443bf8683130a14843e395072e6207a42868c55288a02f204bca07130501ce3418047130a3a443bf8fc72a0e44c40398c550d52330446c4073801a008c34180472e024a649fc86f5027900360238e910d06148435487c72a0e18d43178639012e01cc4af92270c3e02c4054872703ea003479c813d07e22632006c0470f8e3a443548683130a18d431c95070efe003406b805f0a42025c4af8a9f00e6489c058931b0e4e04440fa80a90c5e187c06d83f111f252944c641118ab64e4ca5282b081b702c402395070f8e1aa404b80730d0644c421540b1808e1a0c74889850c6a18e4a8386a90efe003406b805f012e1f1c039852112be2a7c913862f0c3e02c494e8f9f270a1dfc393841f0e1e34fc0fa85d901b61a6497d801d0842293453e82c10cad036e4c683eb2d19025ea8380470d523a443bf800d0c5e18d434189850f8e5c0462a8cc511b219f43ec8097049600245464097808e3a4438787d9001a541c31787c70efe5c0462a8cc50cfa1aa4341898511b218d4b3f818f24ea34341e0865d069244e48448a8c80bf03d407c9700801b011c34185211f8e064c5cc80470c7202fc5dd86850d0614840f486610f061c9c0fa97472e62176c4c2800d1f8e18d4748805f012e109ca4983f30de21c3c526968d000a3d0c2cb889f0589025e02386830a42261474886350c72064c0f497310cc22eec342800d2e8e02fc3c1805f0e4e07d40f6877f027a04442ff842506f21c3c1638a4d14fa3b047aa83211cd1017e0f68bbb0309011e09d8683008e5c0406d8aff012e18e47ad814300be18bc3df867d030b1f64546414383d21364ba1405f808e5c0406d87a1142a017a09dc0472e02144439b40db8d0615cc2bc8722812f011cb8081430af21a0c02397012ed2025c06d8a21030a06249a6813d0276008c02986391eb602dc2da830f0405062631986c50de9061604b81850b9a00220c2c0db142a025c91381850f7e1eb20c2c14301b61a0c32e841f012e011cb808a212a0e064c210877b0b4e4c5c50a9769062604e452e808e82871a0c06d8a15262a27043f787a32e6251c43a840db812e011cb80868301b6169402f87a32e6206143f781e90822050a0c2c0472e02036c34185a500be1e8c32e95112e621e842d48fbf090a2bfc01195070ea6025cbb4940d0636034418b81430842264c09c82e114ba061206dc097008e5c0406d89c10af2017a06dd7010d061e8c3df865d004602f6a64913880bf017c3c289c0812f025c3d180bc812f025c05ec1bb2e61025e0dd87ab0ba62e842e687a7008e5c044e0805f0d061fb40d097690cc230ac4b984230a5a109c21481c516aa025c05f85af04064ac4054873b0cfa524c31f821503ea1f647348f430b2e0b14994882706424a5ca3e8f4c812f109c02f80472e021a0c3308e2f0b9a1e9cbb4869b292610a437789c1008e5c042bc805f0d0630ac0c485b50c72023a023d5070d06011c04b820d03665cc433087a300be2cdc03940978d0602f43d1865d0f925cec3d08047012e02c401197690d6e0f541fb813d0d3618cc170898d0e5e0be45f58d1919722d2c4258da4817b011c04b80b100461a0cbb4805f13822c9c09e869b13f6036c3c240b18d061efc31a8bbb0012143204bd2270d06011cbb48fc70f9644c40a186b718a61bd409e83791cd9011ea838683012e1f2c898831f008e01cc91380b1017a18fc2e689fb23aa2e5451082250db102c6341809722623f1ca8387cb008e01cc9138ae700be2a7c55e831f004606d4a0095af005a02c20dac6830c5a44c47e388d1244e008c57393150f965cc424585db0cfa0ff405896c10a8e08bc19840b187fa37d2023c097063e008c98a87590d6e1a0c89887cb015215fc1838779164e4fec330865d2cfe18fc0bd81b50f56143c2aa83fd0e62151c24e842901622b7a01fc03f008e3b2a19ccaaf0bc90c7e04b87cb00be2b9c98a868322623f1ca83862f063e28543bc8073157a2a7c91388d10f5a25cc2ed87d92d8253841bf833185de10aa18fc0970f96017c98a868322623c8c3c2857f036e19820efc12916e5043e01183f4812f043c3418f5b012e1cc2087c097021e080c0ef831d8c721cca0efc0230842023a087c1e32a0e1a0c08780ff063215fc2298a91041d043e0f18097041e10a434191f701ef008c04740978d06025c07a80f7084252cc3f7830d08522c9c18f40f7a75a4daa04bc683012e198432e81df0f461fb4286805f138251c40c7938f2005025e34180970fde078c4e087a32e62043c18e86b701ed0c760da92da81ef1a0c04b87ef13821e8cb98947113e6043c07b81dbaa1e5162087c0d5164e063c80540f78d06025c8fb802307ee1fbc4e087a32e6251c44f9817725da51dcb9d8993036e0f545938cc7021e3bb4828904120864014829904d128a412a04bd5070d0615fc4b9831d150a) (q (ReplayFast.packedGroup 6 0x7360118f130e6613c4a90875923ee07340b8c1711de5073607581f3052a0a341818efd1dfe3bc423786fb02922a8c5318ef511c6232c47981cd1f3209dc78040e7828e059406f80b700461ccc0b48ea30f7e548499e8f132ee2143c2788789000a42948538ef90ac2039c149828f213642140a4909900f60bec4e697a90d5642ac13290ad0df607e4465426580461efc18687e72146251c0e7c337039e1cec164887a8293107ca5b414782ca037c05b80230e6618dc0b48ea30f7e548499e8f132ee2143c278878904aa001417e838d029a02941348147029209945318e831d1216642c588352512239426d8491235d033618180cc871b20044028d0e85fb008c3c4952116d205340528e5284ab059406f8ea307d20f5c127c8011a1d00269fc81b3001105a601180b70e66144406f878902ca05a4751819d833a0a44a5c419d8ee600120b4c02301be1efc05b9521267a1ccc2888bef1eb242840b49196816f109c06f83b500461e240b28213016e3a8c8bb83da816f008c39680df0f121efc2128337033a18ec1cb80b7083e0dfc85785f10e3e29341c8808c816f008c3df86ed049e095437487ad0b9e174453791fd016e432c57f419d884a0cdc06f80230f1205940ce8a4d1d45067601187bf0dd21eb480c8607083e5eb47ad40df80461efc05483f10692037c21283c50e4e1cb419b842728a2084c1f083bd0782293422889170c2a5aa40468edb0dce39a206fc02307e20d2405487bf02321cac0fa819d071618ec35180df131a230c0a08e691e86109421382c387723b6a0cec02302320d241f8862b084e0bf4161802306920fc43df8119129248cc22882fd084a47dc315872b03ea02a48f783a3124a4e3444480b5087a26320b2c02302ca06741c680a907e237bc5ec81190e5607d40388425066e316cad28f528233548408c438d80460e343c4816507250e3601187d902ca06741f5802317b2341c1eb83b5000a1cac0fa807107ee107c5268ef9139a2e641c688c887ef05940118bd9033a1cac0fa807107d6341c1eb8005076a37a452d87bf1df205341c68dcd1ebe18ac72e84971ec2107c64b8055294a080c951852f218d0fae011841f0d6906760118727033a0594011878907272f646838deb07ae09ac3ec8004833b2fbc0b2802307e20d241e2872706fe109c1f08a4d17b105965f78393033a008c0b283f106921c9c1e2837f084e29341f0c0230f7e2be492485ed0bfd0f1601183f10e4e0d243df824f0dd22be44ff416587ca008c1f08789083e24641c9819d0fb2293412883c507d2025c84d816522290f96213821287c3008c393839380461f641c942c3858651421edcbef14990e4e01183930e5606740fa807107d20f6c5f7809687b710941e243938046107c0ce87bf2a42046499e86b517de0e4c1f483db00090e4e74f8d331cfa0fa41c943dd84d634721edc26b1d190f16194832318f90ee65728325076f2bec40b8af4876b008c20f8918875712f42b58024872326340548919042627821c5c3490af6529447c4025944e00921c4d5b1084601ca1c3c801045d0e1617681c529a50dee014801904ad0de61208369070e1e7c45742e58f8a108c898844913764ff41728ab103b90dde4008e5c861f22dc092812915b507de0f185b308b5067640180b882330fc40ce40b997c23abc5f0830f02322ed40fb8ba301720d0c3178c0f0c6a480c60241f782322ed45f08307083e07da1b2c3cb17d90d661ee8bc6869b11fc34c434b8da212321a3cedf19590c5e0698316867700347e9403f807200fa19ad32b25f90cc68978ce680071ddc00143218f4629ea0cdd6fd03350c7e3d08b4e862f0354914431380aa4d52175c6cd25a504665f083130232301431a82b082330c5c5d184c5185e1f2c1838aed183202a45f0812b06362f2c1a8844922620914ab78667181e07f44328795023205ec0a282ea863704ac2e0817d20ce53dc6c84317898a30bc1838aed0046107c31a89d6860f2f84187862f0c6a30142138c0f17463ac4ad8830686271fe40068c2e861f1ffc616430788462f2a175c3c50e1e53ac20e42b782465332158d27b18590abe19b918e855b1fd4195424b8eea5e344e982b711a508be67a8cd883f728ec79a41af939e5802045c77505d5022628c817d2e0e364495081cf115a229c457894d246222f443391d90ca250a40d787990b8e172415682af011602243a0857124cd06d6364801f09763e9492f8215296a4ba406a853483274d2c616418f991230ba0c4c325064e2f920a1c6b711850446192823d19a2539a06dc2410dca54341b240a584d60292058c1790c75025e3ec8f5280cb090419482a300ca220a039cd791aa1017e4ec8e5c808f0904675400d808e3a4406d92270162011c006802300be5cc4439863f0e52023c006802307fa01ca02fc05f0d06011c4c2817701b63f1c748913111a2489c32d8d3e80bf017c0238e9101b6489c69f405f801a174c0a1805f0c7e01ce08884210bb6174c02387c72a0e16a42579701253a3afc04b405f8286036c039800d0046011c748877f0d52541c0c4819301ae017c1ea83348313036c00680230855050e006813b80460ff2088c0470d521a0c4c288d90a421f1c06d931b03d2104428640db80e600340238e910efe1a0c4c285210f8e541cb3f92990846036c3d5865d2e62) (ReplayFast.packedGroup 6 0x41ea077c0a900f201ec58890df153e0e9475c409d800208a4214807900f606f4588809d023a430c077900905b9047603d807921c201e403d833721ba118c4ed8a69064a26f204ec001085208a40de8b112ac61efc011807503e2027408e868f2ad241148fc8099088e5eaa08ec07900f600042148229037a2c4404e802121ce1f9c87581f12ac61efc01180750d3a0474b92809901ae070c18590c321ba1e343578aba823b266c03c807b0f5a0474054839d21bd047603d807921d65eac2fd90d7141e298cb9d86fb21c502761148429000206f43f3807b00f243ac04e875100f201ec36786d714c65cec87186fb2d76435a04ec1bd1622558c03a868f0ea21b5436b809d07520714308811c837b558c3df807900ee2a7483d874d0e9648cc0f89749157e3cc432a80990d3a3edc7e2861922022b247e0400184521efc214800120f61d2c8fb9233074e5d22000c229037a01dc03d82350cb2067c13a8fa9021a000211ac07700f63d6cb8a81e908a602a47ee833f1f5206ec000c1b70002057c7e54229885208d40de807d00f201ec87284290452487c11b87bf20f608d40e18a43219a43c414584690fb243e2145ca6910022962114c429046a1efc03c807d00f648cc17d90e521fe2a7483d915b154a436c11481c31486435486690f10516118c4de42fb885206f411ac7bf00fa01dc03d8fe11f3a41ec11a8f5b246621545528fa6846b1efc03b807d00f63f8483d8f9d243e5d24a38802d046a0e9c05481f91ff25de47f98ba1067e3fdc19b8fb10bfa3f9c3e689c885d73974094822e858f109ca4942b7900a294a14ec80514510a5652c87f915810a46214829085270034ab44291884e18d42118293052227f2149c29313ee200c504429380d604a4a21828f146e28a400687f9147d0a4603c807b1496278c51883df200208f44e2428fa89a2a3a146c129288509de88b82b684d3008c035426594a629dc0068a5883a310941d141cb8396074487e4255a086426c0b08f52818f00646be406b8152031a034c06b00d20232129ce9f04d634d2115c7511bce1d5210cc22f161a07fc58342178bd231fa103c3f1087d005e00b80ac83f3574cb6641e3ad52514a0edc99d15e608fc18741d7996a385cb138d1483a704f4a4984292831073e06092c2839b2004609418b884201ca074c0e9163604a458141718dd226aa072c6ed2949036e072879d01b505a613583cb0009059627584ed0062361209cc325019d039624c95f70bcd028e50084e6813f1f3c721401588522c9c1098421084a0054359809f0b9a516c5ca86f5286a00b408681db04b9027e21482130c6a005431986b726722c9c0bc881b2826027c2738f270e720f5411d8421084a05e437681d70455027e00a8429084a53248be89a4802b10a42d98b27042610840b280150d661bd200ac42908422c9c2d98165042610940bc809f0146039440d941307da3e74319863507aa21340b4818b002a007c0b8401581ea083c06282130c6a0f543198b2702720054a64817082730f5401680310272139c1fe82188317084c31a83d50c662c9c2d982ef058e00c40b8c4e704a50396214932e814710a410986b70852084c3198429013e108459385b302ca084ca09881b07da05e407280a30c6a3c9a0b4ca8b1c7232e46b28e131c4e048c04440a38852206c210863507aa213405186350be2086442640a38b063594713817d21f1027e21485b3164e084c210842502f201fc0778a9f2642078c0f2816907aa3c9c05186331a5a027c273853b02e212d458585eb03165bcc67681d2831705dc68d868719b6148439a40a381de01fc23b9415014618cc175801f0d6e139c4c68d1a82e3050c2a84169885218d410941659eba563407a8ce482331fec19840b78d16411cb8540238046300405b800d00461efc31a862f02ca0d2408c842711f24d3473688570815046605b80230c7205941a480a90c5e18d43df83c5023207d41c586a90ebe263435891f7264a343469f416582ca0df42128023016e18e43df841f24b605941f5862f267a18d40068337149a05a439983ab02e21ea436786d1084e15ec0504171816e008c31c863501721efc92d81650c5e4cf42138b7d004a200c46d4169804602dc31c816507d60cdc526808d0f7e107c3178635001a05a41b9968913c905a601180b70c5e18e43df8727072e496c99e86e70d92278434a86b12e29059601180b70f7e107c92d862f267a2a320a4c70d271a47da0a3c18b13d647da09ac29922a502de01187d9016d0426186888681d72eec94840df811a0cac19295c6816f03ac12a80df004602dc393872b03ea0ed40b280711df2051c315810907ca3c82084c1f303fe081c546813502125cda0a3c25501be008c05b83b501d61c9c39581f500e23be41f580050de2059431d85f5083e051c7b385930b1216541808f5f0406085c790842715c9051e05b80230d4603ac06f83eb076a1cac3df8ee9118605042dc850d151a2934060860706ea34fc46940eb9d460592073c3d707d2343a05bc02301be05943df8789016e5484399933d0a1e05a4751814701ce05244e680eb086e3bba075c1490d5603aa0a4c14905220a5477b41499de60a7484540eb839a07e40b8830d01d6008c78997710f7e0a541468eff1e0a3bc42b087e702923bec4a381cf1de907e684a82951e0d))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9c25187c506921ba43d68427069202a47368547022e095201fc011004639043818011840e012c1be8011015209dc4c6804b06ba104c20f8427084a061c2cb803f265e39a4050940100fa0edc0e78597131a485c9f480531d8e3d0c27a807a80fb01f44c684cf0d62072c0b58f611ec63da42b680b505e2485c9f48f4d05e63d0a05ac001020203740d489312c3620fc249812c814302a44c68427265e2a3203ed0f721ea13d47874053931a4fa4a5a8f43059a4612025c0530e720d243e28053002202a413b82c5131a109420f9451084e1ccc19b81431e8639a438b82c30c6a18bc2058709137e4964025859705a229f414c90c11751014e00880a904ee2634212841f28a2109c10a86ef0d8e4844365816f18960284b0a862f0b6100460728011016a014c363937b069251fc1f8814f02a601f2029c34928fe045c02986ed06fd014e02985ef0dda338a072c0110f9e02d413b834900460394146945100a6042c2bd85ef0f5a060c98840e5851a01543e78349262603944a481d129360a2c01940118e661cdc37686e70f8a109c00888f8851f59ec3f240b5804602d41f894aa851701540149590816b0d24011828b0f9e48741df827d1c1602d4989837f084e014c877925900661b1c4aa40b584fa1f3c1a480b501ca45d40e8428b86920a2c1df87c50e6d0a2e39b816f06921f141e096bb12ba109c00e837f0be2496213bc28b069209dc9f0428d87e21ce2145c2070692008c14584eb09d20354069841f08b248e2145c871069247fc383871514325a6490e81ed0c3a055a13bc7c50e221cda132d56d197908a6b128e5c83ff1a2435240db8932090407380da81ff03fc46240e787ae039a0a5c41f08a9039e0a580a90fea039a0f5c4250625052e0358023029504e611e813883d31ee437f41cd83d207ac7ad41bd8fb226320c5c803013901960c5806504520272022c0451b31062e39387d9013a08dc2788b5f268a008c5cd81bd031601c47b184d103fd02765af8c190046334c6f1809d18ee08f40e68e7713b2396440286351d1d07363178276813b08dc5af8c1900e2008c0358cd3013a10846bd409d868a10a45ae81fd024621441b14065813a07345af802319a6099411b80651cb21b8c12080b884cb02a41e48d2e839b200c04ecde317ae01945af802319422d7c011809d00d608dc12086e280cb0994032863516be008c1c3406580ca099431a81cc80cb18d411b826516be008c035807100c906b6387879680cb01940d642658c6a099213bc8051d1d08de11b82571d2e0cac31c82659d1e20146f142578ffe378a11bc2370ff6200c6f2423790062b1431c81ac8393072436482e4846b1efc3f68d6715f21e5a114c8031bb907fe4018dca837b200c5eb41ad9002376a0c5c8031bbd057611183cd1b6e0be20a8c12920ad04be30595e280bb3f7c31182cf228100c63e387bf118a1f2c3e487af0f421e8c01180b907c63504745826b06860fd40b489812e7a0174b96828508421d4406880d50fde00b40188f871b1a3accb7a815d09de0e5487991830d82428c8d488b50bf2101208ec0a5029a2e942308aee81ff34ac6668169182103be0119634813b200c6dd407d8bd618fa03dc2cd1e9900862d48635004217b435885ad0b4a0e1425a855900a21cdc03d807d0c42484c17082571a7e42ec171978e80fb01449958429025e06ec95c89cf11ee1c2c4f9407b9a5a10a4925402186fa42ba000c0010ffe008203cc7ab06820d8c08f92cd073e0d5a03bc35108461074558852080eb51fc36387cb01aa1dfc13f90650fe21ca4302402180021fec534400180ea29a403a80010042048c4fb802313a9008603a800100f201dc534815100ea26f401089db00ee01ec19282d680eb01d4010880313d901d6401807500fa282411e80b880fb008c3fc8ad680eb000403c807700f601d4169889710ce06b203ac32301710006000811d132d00860008021013a008403a80ff004205e403c807700fa296452786690b8607fcaa7407d804205e403c807d00ee20140778aa081ff0adc556409d81fe265a010c0210c6a01e403e818b10c248c445e809d2846194c2e181791525027604e802300ea280c5478421146d062e04e802300ea000403c8077037a062c4d18a03158e2a520dec00100f201dc4cb89f7158e292a0c5c09d000201e403b818b035b07f40d6418b80462654146899e823b200c4d4409d813a00044d88a7700ea2acc03c807d00ee05e455580ef8b8607f448d409d8ff22754534407581de027403a8421147d03be04e800d03160274210829c813b01d4000809d01de26c400680ff900a269a077c075013a008407780ff023a18d4560411d80f2008c006822f023a0a3c5ad80a9143904760068023024608ba07fc0ef00f201dc07f8023001a08bc88c8e5c81ff03bc03a802115822a6c3178aab01fe2304486952481ff01d45478425142103be03a8805013b1914000807904ca265c53b802304ee27da03ac7f914d21f6c4ea400180020086538880315a100061488423000244a414a4001885201d403c807b00461efc1149563000202747ad91f72e2a122c08e8b1121d203bc10184a901fe430c0de88f70042534429d90e70b9a1aac72e822f143a589c55041bd962201e403d85b71486439c86e86ab14b227a41938aba81df1144077411d8e96) (q (ReplayFast.packedGroup 6 0x7465d48259066e45020c9c0231fc9040673081831cc6200c08041838ff6596401187d307ce44bcb3a815112dd047662a88c70d7215fc0e1855682332f342d49526817b05a46fe4031806202f43df80232c8d0336011912e817b008c3df8119006300c40ec81d1001a1f2c3df87af004603340c1811d084602f411d8215091e064c4b7890b0b8a07a63fd825683273c443ea40bda5d60f3c05e4183830603343e587c914565e8c06681d90f96060c51587ff2e5234220c1c183019a07643e587c70f9207a421483ed0476064a0f4c183019a07643e587c70f92008c3ff8af103271ffc0c981e91a02341449f8d0a83d31ffc1e78343239251744578db1141a04b20c9cd092e52373a0c1c0cd00461efc3d782230476047421187fb1dbe0f9c75d411d819a07440ec800d00461efc3e592610ff61ffc975812b07ce53f46f140cd8f7e1f1c39b803103260aec0e881e90062064c0ec823b001a008c06689f305c62b0c9258182819b1f2c3e391732f4e1efc46287c900461f843bc877b205e2a140f983fb019a04744ec8d1083d3064c01881d10f42008c13984ad1f5e0ad499c92bb205e1f843a841938f7e1f2c43181d92c4e1efc3e481d1001a39e43e388c50f960bfc69540318f9605dc3df87c7118a07a475986c10f7e074400687c900460cc43e388c51cf21f2c6a09241114e00c40c98c868063008c3df8331085200c20f4c7bf03d2008c9c141e98f7e1f2c1b887bf0f9207a44018dd683d3589c0ecd6590f7e59120e8c7bf2121029e05388328397184433e41a997fa023202ecfdf00ba0b2c7f141a7827a02e4187806b07dd063e0da81d8831354543f64183863e1fba0a9d1730e6e1f1c5c44073845e4a7c03940a181422e420a7c2b311dd04b66e888031d11044651a82f8820f5e84080c1111b821cac7f48dc517a604042108106820304041bb4107af4204b46df8c570222370408380a91b8a2f4cae5823f029e32743ab872b1106588c6ca414f8e560042096d7a102221c9c6e041119fd203fe0888dbf1b8a1fec4008dc71cba1cb40968bd301fe3652096cbd30e5a0402088d7a11ffe37240118c9d020e02a40888759246611246a583452bb22f4a088cfff1b92008c64e8dc50d7a200472e800d0c7236543178db91f1613440f487b92606315c1a284211a95041e7f496591b8e041c6e08d03004632745e987890fb205a2083d7a11b8a0ddc6e287271b7e041c6818fff1b92008c64e834317a6044462b961d126e3cb46e141118e4e3ffc6e48bd3004636fc4ba8dc3193a5e24681410781ce2f4a080c023193a352c1a28d9500e201ac080842918ae04446e24101801a36ec6a587bf1b2a01c40118c9d165e04f4389902502fa3b4a07fc42118ae2ea40118c9d047a039c03882a3110622a41b484230e2503963de814d004601ac4598915246e569c30140638686008c035950b00c6229c33388b3100e1fb2066c3f501fd028697a8c8a80ef397411780730252082203ac02329b1013602687cf019a037416486c706a21eb4a54844900ea01dc05094fb02020b02050c7d3001a4242026c0cd0846013413e807d12de22a405080a90d8e0be411d8369023e039439487cf0fa608945c494aa809b1b1c07280a101ba0be4164835d019a1f3c1a887ad0b9e0dec8ea87d314de45d402690bb295604063e78449020d039606686c705f2037416480b52951037606e965c816b1b1c3e783510f5a02d42248075284e01da06ec421019b1b1c05080a900fa25bc4548edf253e08ec377848f01ba10a4066890b01ca1fec63a8c7081cb1f4c11e87fb0561037606680a106ba01f44b788a901520394111823b01b9039603e896f0142033407288bf02022a5c0a78153068a1fec602823d18e237143fc8e73001a1aa47e386ad025a2f020a9cd6f1006352a0a7c7d30202033472f41018d8e039411d86ef0972123c394842d014201f44b7890b01522664080412d98aa026c1cd836c82031b1c2f0921b0b7a268467640e5819a02841ae80a900fa25bc45480dda53e0da43fd8b28819b01f44b788a901421b1c17c80a904764a7c76f40b58eea1b1c1a88449064251fa050d12f0e520042044ca990d521b3c006848901122b0ca2740898eea51242d583ad127901f63e980a92cea52aa03dc07b06d50006000808880f700044054053800220ea025c001101900fe8d986ed22a900a60c7818918ce0ca45c64011840e00fc2128337083e004406f80a90022012c55b808d00f608fc01180530f8a0d248a08f5300520f0418a931f2d0a0144ae14029809602a40088ab7011a01ec11f914123de0e8c01180532d5a22ec01487c506920ecc0f693bf000a50f418c917b04421ccc03e935d0c3d01f6054919b0702464ca4d80cd1c3611bc8c8407b8022208a029c04b0f8a00441a480a9077e0ef454e8053263e01340288427280201ec03e8c4c80f75004046807b00fb037c876917b0806463a03dcd4716460c8c8768fe3034e410a029c7c506920ef454e83bf015200440258ab7011a109c4119401047e434c8a0913b229e0c8c2018d468053008c04080290106006403f841f1c1628b44ef96d904b6099a025c011004602a419b80df0096107c7058a45148e463a025c0a90022037c19b804b0c5e109c10987672229012e19b801101be1c9c3e283490946012c2138b468097) (ReplayFast.packedGroup 6 0x1d54207842a81f3008c03587d90d621efc3f686b70c5e18d400d96bf0155026e3df8bfb2625015663f8c3b0dc2313a022c09b001a1efc31a802300aa1ac435b87ed23ee5c542bc8429027a011417181ff1f8e1c9c57f8311271e1b242d6893d01ea0e7454640458c6a008c04d80550d6e0bb4214813d001a18e431786b10f7e03e459a808d04121f6408c9743008a072c8988f9f1519072e8128ec50a1a02a45028e69082605ac7b0411980aa18d435b84290232072a104c023097a2554a52842102321d4c1ad41cb8ea607fa07cc23123ed0156317863900aa4d14393809b0c7218bc02a93450d52008c4d284e680ab026c176809b001a18bc3df8635166a18e4046802301f20154084c06b0379015625e805512aa330a07cc023013618e4046806b0dda06f207ac62f0f7e3e7c7e3867c813700343df80230136042405f80c301ea03e40788635041210a416f86b906da5e3418e86c90396081a104c62f0c72026c08480f5018602fc10493950852008c03586350441082631c808d0046026c084806b0c5e18d407c80f5017e06f490c842902ae081e03582208213026c084833c83ff008c31a813d0c5e02de7cf818481371efc04d82ef0c5e081c0ff91f7016e15e410486b8816f2d6404d87bf05de18bc10381ff0fda18e405b8ad52e1610a411185b483ff003434581fe840f026c00682070c720234011806b013618bc177800d00ca1efc11b86b70d6608343f691f712a6083c3ec823106be13ec32491c11eca13dc8dc42378c6a030c05f809b0c5e03ec35884290fb2008c09e91f700d61efc11b8aff0e0a19f40554237a3ee0bbc3df87491725083e3a58292808b18d40228106840f16b46f6836f136d02de06b8abf2c31026e5ac862f0f7e10a4103809b044602dc10786b90d1218d43ec82371782226411a4237804601ac3df933d0155088e011806b0c6a1efc35b8753267a0fcc05542078852008c03586390c6a18bc3df818f016e4dfc35c8689040e48640ab82218fb202aa103c02300d602343df81bd268a081c3568421080d081e046802300d606f49a28207034f1f6438a8a4d034d081e3868733042a1e120c7c6390d6203cc15085b48257071c13a863512a903868fb8689246607c44f98abf081e080a023c2371baa09dc0708dcf0442327c12d8bd50482011c0958b8b04b20cdc7d0412b8482096c2108d4d07060d1494f8dd3114e090c45e839b049503861118c9f04b637540708bd5031e2cc47c68dd9025609f4083412b825609da0c7cdd31baa10a42118c5917d23532070cdd504e603846ea90b91b9a081c12d82671661038621180e1084e327a070cd4d031e10a462c8dd504ae4a7c45787f5100224446ec8dcd001a098412d8727025a10a462c8dd514a21bb45ea80e106ca1e4c68242618d92513c10a81071f16518a12bc23d17a9063e6ea820704ae2cc4214818f04b61efc12b828b1662088c36490b91b9a00342118b3504c2492c115418f84b6095c1458b3104463754214842304ee1b249749563001a063a145cb310446327c12d872d17aa0234038842918b20cdc5c58a2e84af096c396808d17aa36ac6ea880109fe095c6e6427d8c6a09de4008dcc84e7088464f42678256095a12dcdd50ff6375a11bc0e717a9011e6e7824101ce04b411b8dd728ba0d0c682807d008e25ba11bcdcf046e095e31a810684873e346ec4237825a1af40738129088104ae09585df00620034032831b1a9a2f5411b8eeb06d108de11e842118b10896006806484473754110c023040f1fd46ec420599262c940948b0483eb060c3e9895082a3062c5c381f50ff6060c6a187d512de0544b2c41f58316060c30d8ce8835f1f4c06d418bace259ec0bb87d30c4e054ca554181a99245f2001c4b507f21b240468737000624ec19a9759144a1c44010898c8007000c25a83f91a5a0234a0c81af0316263431380210d6e060454641afa6562ad490285cb035d07a655a93608317090c102409d96d62322032c18b1bc602746ed87f500c903fe035808d00e20fcc77c409d8fee027407f418bac9203fc3ed818a80cb03fc3178064821f043c6b641d98b4614a20ebc58f0119072624b808c81ff07a4a4f409d9002027206fc2b9198d036e0c194aa811b03fc06d80110046107c22a8509084a023407380df055d03fe06d8c011c79036e156874301fe072471e80db0c5e075a0e4ce3d0e4e076419540db9c7a1d0c05482210d4e03fc06d82071c6a04a40fa800d0392388c3ee8d6081b71d0c71e862f17d618d404680a90e4e07d455b92d1048204a42df80db1c2a0da419c8441115a123c3cd86bf112a146c3398e3b169a08dc21482d918d5088671e80ff196a0ab43938cba842304a47be40ff811a38f419587f51006369c10883d10de203fc1108cfe81ff38f452f832b10061fd46d38743042232641e886f10c5e2fac0e48d472b6218d407f422184d60b9a108c32b10061fd40118da680a74974029420997762042103ce3d1c5618d470b41d990063c6a0ebc63503ae2faa0e8c21122b1064e132822e828f013439b40dd82f2037439b41018fb208c45544045804601ac31c81f50c5e04045cf87330d52064c12081d1008a076419480711e6a26aca498edd08520cba022c63903ea4b1c52b804505d245540fd8f35028e13e48a841d99f42269427392fb1e85))) (q (ReplayFast.packedGroup 6 0x6f60268a6c836b013474541af809a356a0d3c04d1be1067e0268e08832301346da418f809a393a0c5c04d16d906160268d10830701346924177809a321a0bac04d18c905760268ea482a301347064147809a3ada099c04d1b1904ae0268d70823301346a040ed809a2cfa071c04d165503760268be281b7013460340bd809a2d5a057c04d2942381201ed4d7038d000e026803d0005029e253821a80fb197c03240758b9a0192039c3510f590136a54804d00e61f4c011818300fa029c3e58075011e1b2417c80af24964ae435d822a80eb01f401187d3011e029c03e818300ea013403980af026606d2053c0e3030501f6214804c80eb108c026c07d00ea013416487d3160203740c5407d8fa659ec31980da809b186c897861b13de013412c80bd01da08f430d8b87014e1f4c09e899d06d240cc45883f912ee01f2076c0bd009a2e1c0538afd133231ba05ec0ed009b01343e981110179038e0c586332cf502f6026807314d602f44f7965d047a1fec30d8b87030621dc08c88b1115625dc03e8a1b01c61fcc8e98b6f1ce649bc72840e3830601cc36487fb009a1f4c10080650fe639d46c788cf01c5046694f8b2906d102f605e87d3295601cc364804d14d6089c3e982f6817b27bc03987fb0c3601343e983f522e61ffc05e92ea82230c1439b410d821a32141948c5e821b0c8c1928dfc82130c8c6874101860a1ce2026c07502020134b3d861b170e189c0fa41018e520542039c073295103b6182967080e701cc03ac0a721a101ce0c1807300ea08ec011912f02ee2e1c03e896f11520da401187ff0ff63a6a03ac7d301da0fb2039c7fd02ee060c211807302ba53e408840738476060c03e896f11521f2c0118b870fa601cc313804d08520ff4124940700e902be0c180230fa60c1499580ed015e28d439b924b0b96297467640f18ee20192076c305096a5852057c3050fa6051a053c0a7015e02a407640af814e1f4c05781af01e20f6403e896f126a22a408083ed04761b9436f84950f36023421283610c66423a080c429014d03c63fd80f081f3501c12e40f5a8b20192078c7ff015e36ca076c429032102be0538421015e28ac03e896f11523b7c94f824113dd038685f8174819b197403240b78dea0192053c0a7015f0334a5440a78db61f4c1ae808e80e30e0421d8d6a80db124c046405986ba58d2029ce71030639d2022c00d1fd100d6038808c803b46d48d8864921e900360118639011a007400681090c6a008c01a86390c5e4e34844868b0d124e54022400d8c5e003431c8635006a4864bda8023109201163598184801b00740228053018201b405380590aae029c0368053006a011400687bf00460ccc4dd842a80db01b4053c01d0c72023431780230aa247ec084406d80da071402980c1003a549c01a86890d6618bc05b889917821f6411a406d806a1acc011842300a6030431a801d0c72549c00687bf0aae59dc23e877b0f2601b4070812a80a718d400e86392a4e00d435986890d1600343df802301ae014c04c92470846155cb3b847d00da071c095948510aa1b243d6406d95021a6c364968880a70074a9380350d161a2406b80530fb200d4344801d0c7202343178635008a008c12c806d28ea505cbc382310aaa03c40d3406d84b201ac09e81fb03b62aa2029c053006a18d401186b30dce03d41034053806a007431c808d00461c9ca3a8108806b18bc02991f70f7e007431c808d0c6a0114011806b00da00d481386750d720fcc6648231020207ec04dc42303b500d600686350f7e014c3178727014e01b431c9669004601ac7cf91f7003a023402283f3066e1bb43738a4d006a2aa4546830f08463322036c02300d647dc00e8639011a18bc03640538fb2014cb8a91f70c5e18d400687bf015e03b4373809a81db014c3d4862f0c6a18e444489550135014e31c862f0f7e47dc11891311f8e02a4b8a801d0c6a0114006802301ea00d404d87d901520e040468313066e5dc41af81fb015e0f040029485164209ec12a856301da0bd4029832c815f1c3c4da409b8c7202a400e808d0c5e47dc036c231037900d604690892d125374b7781bc803b18e4046862f0c6a011400687bf00461ac43f691f716aa01b409e908903424e048f9809b2e9200741c080a9015e5a243d696ef292657d409f839d075a00d42cb8f43230e0014526887c815f1ac48fb87050c7201b431a802321121ac48fb8579001a18bc8f9809b003a02bc54080a90f7e1fb40229749270204f40d08b55011a2bfc39d86d70e8e335c0e285590b6a03643ec8597058a3d0c14d9186815f1ea4a3f86c915fd026e03686350046108c09e401d801a01b43178635004642248f986390d6247dc2bc87bf0fda0114ba4801d0f52026c2bd869f0e4e4e3c57f409b804604f42bc86b10fda026c086848b038a080c2ac85b48137008c19d95f50916156480d401dad121eb409f801d06b501b604d86b123ee5c543df87ed0d6e02bc2d6806d00fe4cfc0c240af8d62026c35b800d015e063c89881c7033e0612057c7bf0d62026c0c780ae80db071c036808118a902be2118f9081371ac48fb862f0c6a18e402280230fb208c404d808d00d602bc7a18413065e0c3c1928af281371efc35886b70fb247dc2bc87ed0c5e18d431c8045001a008c34f809b01f2130c39386e715fe) (q (ReplayFast.packedGroup 6 0x22d445495fb23ba013411d821513e64e3c3bc845c819f023c00080db02ee0aa4153819f02ba08942e1818f00460cc40e581f50f26030406180d9041a048c4539231117a033c904817b02fe071c28a80f3250e1932067c4310806033a01ec001033e036c0bb815d00460cc404781f501ee04643c9820d024622b44538895117a50a49c4817b08ca00f2091c0010046036c0bb833104ee023a07bcf7f12cd03be0cf8359017103b600081b501b605dc0ae8225011e008c1988345031e0f9c95088ad114e253491888bd01da02bc28c82ab218a5b4c8a3874481db03b400081b501b6023c1ff86c9143e03bcb9d936125d23a62077c02300020cc404783e72542229c0ae82250b86088c3dc880f01b622b44428177060e08f4077406d80da4202077c22300460f9c1838337041e0a3437b83fd232503b607b80db8852032e000802307ce067c0ae8225011e0cc40c5820708cd000606d80cb212208dc21482250046023c05796350586200c0de80ed0246000206dc0cb05b202bc04780db052205f206dc02304c1032e0779091044a032c3e3877515321b3caa6888b04ae27c4bc240cb80460b0c09c8209011e0d141118429044a036c3e5831b02fa09cc02697a70f26030c11c8225011e0ffc01181810356032ca3040db811e0824111852b01b505f640180dc81b708940be80310636041c0c18d7f01b504e601182612122023c1a28023044a03dc364823710060b840ba8337041e037413e823d115a225440a82db05aa1e4415285450ea24e3c3bc83fd08ba4642087c6a72121033e28a8652816b1f1c35490c701ae112c3f5408f83120d1c11b820f04d2008c0478177066202e411e84230316033c44988ab040e0da2047c02310062d0440181751006083c047823d01b9023e40180dd212204e4111810f044a09a40118337011e06143ba80af056214648a49195016a0fd20c2c2690046573c8cd844907e9043e35487c704d2051c01187590f165534ae7844908960cdc0478a7307ea043c36391412192492c92787248273424411283650de2200c09c88ad124209f43ce81850f96112489887eb0cce1ecc32780af02f61dec0ee82f68273225409c842301d90626210834682c33b940c484b2829f17b40d981fb019903e679a908502c240ca02acb71056e02e4447805481c307c4772409faef60e3a01dc24505f1005669f838f0fb21f04179872b1c8610942f8806b002a2a343e0863502f21cac01d87a72bc6098c2f5867d0e2a091477482f8807705e421287270be60e7c04f80f90075027e01686d302b100ee0bc96d1084a10a4696863504261c9c07084210e560b2401980fd022a47fc69f838f013e001401d815b2ba2034c9638ee900fa23dc52681fb01723b6c4b5403b8c6a084c393872b0f821bc41c08bff0076053c10c8edb04820b7a0a7cf21224e447c88882bb029e25a439e8549224100ee267821316c244247909127223e00ec10e8035060601ec0468c0c813f1cac3e084290c6a084c2f585f102f21b3c5ef809f0f5a0ec454642fd99525b0217dc1fb05cb227415d82c1a37a43dc32491b8848b086c7b082bb235d086e16082b91ec50806172904a828f108c122820105f60bcc10d811921220d741f3819f05e6014c17e87f9028d0bf6a7e822484030804122d091048a52aa100c2fb06ba0bcc4019091295608e41008185044a0f54a7e42fb883e0b0a17cd1b31ece0af48dd42f38c564a9a12dc25b16f109de13b80b885c3089429e875907fe0bcc05785190eb6088c3e3954d20f60b8419b820f100645fc155817485e714f4112875907fe51244f88add0446200c29e875907fe1d6c057944913e60bcc3e5956f0fd23cc4ba442f382ea06141b280dc85e3008c16142ef8f96420a113c227008d0ba64018176814f492c05342d9900605d214ac22521210a4e0b3807d05260a546bb42b18afe0ac20fdc2d92381031e035808100fe07ec0638cf885cf3dac8db82bd237d0b9676e82bd20990b8e09b91e7006a3daa170c57d05610b7e01a8f3485bb3fd48cb82d122a90b668e1864921f50b5e25084a50b610b4e2f88a8c859f1fe402342cdacda39942dc41e583ca3b92165c5771dc90a7e3bc829f053a239a162c167044201f2161c26106610236264808c858313cc04642bd89ea023215dc4f701190ae627c808c80df01bc04642b78b26023215ac4d101190ace32285dc8563191429c42af8c8a115a032c66100c90ab633180648547199403242a18a5a019214fc53100c90a7634980648537196403242958d1a0192149c69100c9059e2e980648093059c02440898f9e02220a4c72b02910a460738be8851b039c14f428b8aea4f4a13ec0e729cd09de07396b2808301042fb427597a20232124c5cb0491013e4d5804e815701ac05541d581ce0752030c0d100c1079e07381e684e7039caec419586aa0652133c0e7093509864018b4084b71fe45c642578f4e1d3a12ac7d9223d092e40280468487008c116c22d01f10886347806480b3108c02c95b1068d04ce110833107ce108495081328473041c4018052846f063c401819084571634046404d809a3e6a113c04d102506660268198844701344624221809a594a10dc04d1f05083e0268238841301344264207809a0af2100c04d20f107fe0268e5483f701344d641f5809a2b4a0e5c04d1599) (ReplayFast.packedGroup 6 0xe489180370c761acc03e81fb23f60be43738954807300dc008806b1ece05ac89f90510086042c01d92c10c2a47ecb68891703f6034c05b908909cd00de000801100d63d9c01b912302d644fc82886390c6e18c408588b9292657d40898917235645547fa81a1258e465c14c927c806f00043188001006e0784008806b2e3a055c31c9009139a465c01c850b237500e6008806b1ece414401c800101fa00b4008806b1ece04441c0805b0e561cb40658283135611bc002819d22aa0bd410e807a806f0004008806b1ece04443e2838100b642a413d86390c6e18c41099009139a584400481bf232e43ec7fa8105006e142c8dd872b0e5a032c141846f000a098c0ce82f500f6013c10e9154822700440358f67042604f4891816b20a1044608c9123022600043178111200e09ea08cc001002205ac89f90510086042cb978ae10c620be2089c001022642a480381e102aa045417987c30036175c3d686150c620be437393928227084c0a281c104f5044600086350c5e0044035972f027a44fc0e0912281cf00043ec82551cd60af488e406d85e64cd4036408781ce021a087c72b0001042600083f1002101160009625008a3972080c2410392084203cc90f127201e2049c0930516412c15c905081ef039c0e4837881df15d44a5808e81db000c03240e380021efc18b961281bf454c8a882bd1e69037601a8edc81b70a8414f808e81b356ac70740cf855e175c08986248197000428785112d01031e15a904c817b3b7415d904c816b1f6400040af878e0002052c06b0075023ea9b85b08007000c00e4089856e075c5fc407993661c8202cc0010e5a18c474e8e7f04822762026d6691fa2469c15c91aa80471c9c000401180463a9c20f800100f20044026872b131e01640118b6b1892039c002826b20ee200c41c407980020164008804d0046107c5b580e7006a18d46788079187207240f58f6080f3000402c80110046107c5b5803501ce01341288727066e31044c78c491ea60294031c32502110166008802302960164008c0010c72004202cc001009a18bc1be8163200e05b4b4a404d800218e4000841f0046004402c8727009a2dac61c80e7006a3cd411f842518810136000862f002201340ac972f069e0dfa026c0010022107c011845500b21c9c31a8061013a058c213804c80c3039c13380310e2a0c2495293c914ca00ea02cc0010c6a0004008841f0c5e008c02c8b6b123a039c01a8f6302ca13b45748a4c80b30004008841f004611543178061084e0162030c37f069e05640b140598002004420f802308aa18bc2ff972f050a099c04e804d8b6617fc0118455084a2e0c92882bf1e76096a018c0e71ebe453c14c918e804306cc1094003913a0af41604001821e00040d3880302b9000602c8031000618cca558001096a0cd4b0a82ed00425b72001c43f009a05d45a0819f0006108c0d78061015e0a4406e4061809a01640188003084602240a8830505e6287c39b4003809a02240a880610322023c031800300f1018e018804d01120544182842b00c61cda047c04d01120a540a84089809a1fd40cf40618a7a0182043c0351ea50136848804d044a52aa001c05900620c1425a82150006022439b407980b200c418282f303d212d41078737066e054c56e877504ea41b477482ca809b0134030c0012955013617480610846013444a807900620bcc02c84b5060a259410780a7066e08ec13a82d5030e0a942ac8573001e5e34a554079822200c2026c803115a213c211805900624cac0268331031601e4a558087040e3e8c0fe81730232018c0a284492489021e198804d00b200c425a8215040e537a030d4ab00b200c400084b500c2144c2dd855900b200c4000932b212210ac0e281c328ae1d4c0978cee80c30164018800126560bc41a382f3100601340da909108564bdc11d929f114e48c445991cf12ce199c08c87cb1f8e018408e87e880db47ec02940638046000421180311a5a0c1409d806d0d520894007808700c6103429086b30d62031c2a884b706ad021e2268fd480db00c4179864080c700c4179813b14ce1f1c99e80230002108c696806303e60a3c06382250d5202d400785ad05a61542031c03105e604ec533842300c6112c20780af004600040188d2d060a0bcc32082250d52003c036932f175501b61ea80010046031c8889121255e1cf45f3912680c71f1c0008031060a0bcc29087eb0c821ac4382899080b30404018405380ea0332018d4ab006210fc161404d81ce02e2018c031009a051c113404d8046013401887b7044d01368488423044a0f541a396c9047100c684880530046037c000803100b216a435c8667047200042d4822507aa562c7dc9203121e144c3cd8939130e1544a1d804c80b317d431f40318bea18fc0f9800107aa00c4011805301be1acc3f680592b62562c489885310d222c40b9814d011e06c41b4808700c60134099806d0842200c0d7408f81c644c458e406d800206c404380630332200c22481ae80c716a4a1f40598bea08940ff83d5006202f4b83812b2262018c0c1405380b208e201ec67f05590006087808f004600040c7833102ba089401e82f300a60f9c316812900d900f60658001036a036c0bb815d044a008c198808f01da047c0cf83e70242049c07780af007a0a94067811912ce)))) (q (q (ReplayFast.packedGroup 6 0x54031803f0b6200240228005029626044d7972d131e108c02880b9006201c45b34063802a009401f80110112307c031873308520cdc0a58a4d012e1bb4a0c806f0011025e19b800504a62e045268f530dda0ae48c84089802a009401f808900c602e415b800902820b3405981cf050e0a5c002842308522dac53f810d231d018e0128423004a00fc22a806323a226bc4c784290062310402e81c316a1018e01f8429000a1154008833703aa29346248c410e66492c376826b2df6018c04b9193057a4642044c025002a00fc0088733029610a419b80a7024a2934a0c86ed00de5bec01d406f884601bc0088ee901c6143482a85b9011e030404c8203128e0a8416582af05e65a6a028c009056e2d9c7614045808a014404482b707ba391a028c0b91c9209ac68f40458456075c12980b8804b009400880f700d60054109830505e6011406080c3050e13b405185f102c600ec07381411db6293402886e9016e5d62051c0150f61005e22a8016808b009400a80f704262a34008806b04260c1417994c90be2028c275803b01ce05042dc8579015a3b6a012c01101ee01ac00a8213060a0bcc0af8023151a53242f8895b02c600945748a4d1db6039c0228f2082eb084c0618a8d02c700440358213060a0bcca6485f112b6139c01d80e70282293476d415f802a03dc1098a8d01470044035830505e618842f882810182035405185b90075037609e80dc824b02e400a817481ff26044d7898f006103de00a804c81d3004409e8213061e3b6c811409d9a62567c73d406180223dda026c011042602aa022d3810572002200ac01100d2005409e804d00d6018480280fd0196008c00680ff013a0114074904b039234e44018d0881d30044035806901fa003440c8edd206600d40dc842116d502760a68047086a2c3c7438ccf01ee395a030c01100d20054006806101fd0136008806b013a032c07e800d01d213b4732804d1ebd03fe0088069002a04f400680ab03ee058a074c06900220054074800d162e027406580fd01fe005400690a7235259b49d0815f223d03fe2ae82b5059d03a60088069002a04f404e9049001a59b49d08a8c813b00440348015027a032c07e800d00c200fc76e809300220034034801500c204f407e803f017a0f4c0044061962e03a421a804b848e049408340158846012c008806b00d2032c07e800d002a1ac435b8061013a0f0c01a8a8d04e23be484485fd27023d8a04ec00d08aa032c07e80111ebe469c15e91a9270202dc42e40618d6e02745464015801a1154025801100d601a406580fd0012061400a805b030e008c03083c3085203fc07c814d1865061e0068455019603f4b3481871ec624747af418781fa00d200ac0fd001200440358245001a115403480cb016e217420384eb271a035401187150d7247b400281d5002a00d47b04185802201ac03480cb01fa422404e824509d6139c03d871501aa030c19e8707149a5a24163409d802203f4003404b80960614004404b8096003435b842301390616025801100d603f4006842316d63d7c0b182b9000e469a025c00d0095060e4478216821b04345c28bdd064e02e20c0c011149a01944d54017800a099c00b8c48815b02b4575413596d646b2077c2b7001102ce28080ee815b001405980ad0df6565a08dc1352325022604485b1001100e6081972d00725a82038c22b00e1042608d892280ef0424054807682ff0034755417d9bc20baa07dc33701f501c6038843b1a4105ce06781c70f6d05b60b682bb02e505ee0d28af104da3ef40dc4177856e02e20bac8011d51005667881c91871000600a800082e70954000416d9cd60002006c00d00010396072800082d70734000416594c2000204bc0970001057611a80008293052400040eb81d600020a9c7690001054657f8000829f2eec000414b8f1200020a3caf9000105166ff800082774d1400041399f3e0002099c845000104ae8658000824f5c540004123ad160002090d61300010476ab18000823347dc0004113941e0002088d10b0001042e7ad8000820b48cc00040fd8c720002070c6310001032e3178000816f1f5c00040918f8a0002046c7c3000101ee3e0800080df1efc00040698c6a0002032c72d0001016e37688188097108c22a403f802201aa01cc23304f100de00087c1046205243f487eb09c60382004c01100d600dc01f827b009600248fd82f9000f1a6c33a80010fae001a004c001002201ac01c9123007e09ec02d86350d6600240fd806480b7012c008806b0072448c01b803f04f618ec10995750bda053c0d981e50559012e000801100d600e4891803f04f60bcc31781c1022500fe000801100d600e489181e1009618bc8049575153e3fd442f919705e6044c0d087c31ece00dc034806f006a182c30a82f900864144175803f097a14f4211842901225d544179189114620145f8403f8002004403580370096185417c804320a2123c7b380392246078431790092aea2a7c7fa885f232e0bcc01a803f01720b440bc81df2525012e000801100d600e489181e11ece00dc034803500b65b440ab9007005a009c01780fd022e0d543e287ad00f618d410995752012217c0d0842309ce2a7c8cb91bb1fea10a451a825f2eaa455416e918926522dfc10f882b011a012a03dc0010f8a004403583550f5a) (q (ReplayFast.packedGroup 6 0xc600a807b023e3a9c02180d1258e012c04180312d0a2a32018c029002a01ec08f80051d4e01a407e80a90022019c36e803108520112041c11f000a01a4054801104b22a3407c820b03b5012e00280910741010e0148ea7000a005403d811f00d202a4008804300de108404d80f88077001403480fd015212f401d404380523a9c07e8005002a1ccc03d811f012209bc3d6804304fe0eb4037804b23da2a32037c0fd000a01a4054801100cf206401dc0890075012e36e8005015200c4025808300fe2d6402e8680809701ec08f8ea7008a2a14546404580f63a9c0348011162e0814219804a8087001408883bb06321162014cea701fa001436e80150e66032c04880110e2a1c1c386807700e600e408989a5149a4b1c9598028807300140488ea700ee01cc06580d3117600a633e83ba802b00140208ea7019603f40488023002a00a4276845f01a60d4433e804280533a9c0118005015201ec36e806901fa004402286ed005210a409b803915d20b8a01cc6dd149a00e40f34029800a3a9c02286ed0dba010400a802300f601a407e80a900220cdc526803904f2079c69b8129006a31cc0148f52808b3a9c0118005015201ec08f80fd0076050c5468ea701fa0014054803b02861ac4020807b023e01a406580112da2055c02280d12e8e0a5c0e38092802b008c00280cb01fa1e9c4c4816f0d961b9c36496d12f6a005403e404180f6047c36e80051d4e01a406580fd0022006c0178041004613ac016816f00de1b9c04696d1001204dc3588143038e01142a58066805b00b4002809114325aec0ca408d805e3a9c07e80cb0dba01ec020802309d61b9c36481030119010600280a901fa0d5403480110e6626ac4aa804100ee293409191ff06164f2401d4041800a01a407e89550e6602a400d802f004e047c048827f0e121c54020803b022e02260a18a8c80f701ec36e80051d4e01a407e80a9002210a406e407b8dba00147538069019603f4008809700f6008c04480072c224844b7086ee812f0cdc00280fd0152004436d8259006a025c5788241167a3d4a04bc00501523cd2049c137011b001405482e681130cdc00280cb01fa02a476e9043012604340638b8a80f7001403480cb01fa02a400883370e2e410c00390891ea6464415c82bd00124e048c9405b8576016a024c213000a02a40088a8d12b63a4c02480e716c208641208eda80f302e415b802480ef0014131860b1305013e00880230cea004c383871500120014048804f272210a419b8a4d02ee017a01fc01105d616c401f800902520362035c0e105e60014054821b056e01da02dc0050152046a022c005015203b2021c00501aa22ec0a24017805a0a0c9de8180802b001405496d102ae000c069800e80174cac00280910022295497b842929c2492c124977f213a2cb2002c015002201e4179808d0196038430a86110c162bdc002806b002e002401d804300b62554532815501a202fc0f081ef258e55ac149816d149a0bec76d800b038d005e03c801100d6001400a860b0c2a0384065808d05e63ba40e7814102aa55ac4aa89ab00c6293406f8edb08522ce2009c0110149001603c801501c2032c0028ee902aa0454b54860b10de05040e7802d05020044035861105e61ba452680e90852108c9ab8012800b005403c861501c2032c0468011001201ac01d802300861bb4373936f2d52001408a804502aa12e425380c501a2034c0f681e103de0d5c3c3801700f501e600a812f02b60564068802d022a01e41c7828880f3005409c815b02b25cac803972f28ee022400a812f01a2034c08a8079016e1eb400d802d017e1c6c008806b258e05c45268b0f00f60744210923b27de1b240bd4089802210a421192d700d65064526807b96d65a52009c015022a04bc05b87ad00221ccca0c86c9002501e669f878680e30bec151406f802201ac39986e70489004e01180150e36042c0818011016e01ac9b78a4d01722c3c009813480c700ec46180e680c3305c274405181b616c201fc0110b6209940044015807e043c00a402580222e7419b825916e22e048a04015802a3aac01f8023002a0144012842900222e7412c8b7105bd017e008825916e20122028c805049e004402f810705e60c14023806b00a2053401a8ef880a300440128305007e01ec00a80b9056e008c00488c3151a17b4116842900a1017e01f810f00c2177c01f805f0172008c0808df680bf00fc0128015056e00244618a8d0022008c21481d300a32bc4024403f804a0054008803f01c20c14035805f00a2018c023810700e21fdc0374071a442093a031c015004a00fc4028051860a004403580e100a1017e00a803f060a004403580e1004a018c028c22f1cba017c0388079011204b40288d28811300441178e5d00d60e22038c011045e01ac1c4804680bf0c1472e80e100be011c5ec80711a0d017e1828e5d002208bc03580e100f2017c008822f1d0204b40448d2880bf004418282eb045e3974070805f0482019404e4079975e589c6054063802a00fc07080631d5600fc182801100d603844028047020e01bc03880652b1604a403c8d0880e30044035807100dd02260a5816880e30d0c3de85bf029a562cadb8909116a03941cc826b1c0101be00880a1195e052c00240638cda092a028c26b086a03fc002403f804a) (ReplayFast.packedGroup 6 0x4182810701c2011c0028015021e057422480a90022001c6a495b11935001e00a80010a2200240068011000e08bc2c88caa800f0004182810701c2011c0028015021e05742248065015256c40948d5311da3552001c0150002043c070800502ba143c2278451033500060018015000a002c00085270046001c0a3959501224924a7586e7001a18ec303800f00121524018875502a1003e00a80030002008c79480050122001c0a392490016149c006863b0c0e1b9c1a981e308a244c40b380cf2b2a53ac37680a905ca15340bc833700ba006a003c015000600040118f29000a002c293800d0152004400785b10012001c01f80bc801f0014001800b00021b9c048851700ee1eb2000c015001a003c00080b1066d003e00a800300022994009801f001e006200fc015000a4c8c1d98104801f00540028091002607bc007800300022554532800b001a386c70887ab075e0ab4085861102c1006e0358c7d100a318a009c0030002299400a80050026041499183ba8027005400280010022000c40c8013001e12f4005848f001a02a422488990cea01342148099038e03e407580550011004e001800112aa005400280910242004c34b89eb0b0a0a74399801b003a5e1423f82b28037000c000801515d2004440c800502420ecc00cca4d02fd004e00a8ffd0231003e001800112aa0054006848f0026003c08e829d019a05942de930d002a003475091d70451003e00a816b000600044aa8005001e0064898819680330054007810b000600044aa800d084600640fc863a8033000c00084bd002a05ac005800f024e035c04c842902a606dc07d400f802a000c0008955001e004e0b582af08465d32007c01500020034110863a8003002c0018015001a001404880a900220bcc2f585f104861ccc369800102d65b4400e80730f5a04246b982af00da003c00c80130066063416b8009151a03e40c981a9139a090404384290e2d00664c2805322865402007c01502d60abc0028091023a0a747e14001802a001400185eb05e61ccc0488243001a003c069811d15d204843be82ad013e046401b82cb05fa29340048355163e000403c400f802a003400182f30be217ac00280a9282e003c01782d708fa0ab40388ee52582053c546400f80060bcca0b8015000a17ac00587330da60244121800d0be2003c009803305de2cb4260800119ee1c2419b8ee5149a0ab405c815301de0092009c0150022001400185eb0122090c00685f1091e02a400d84b7258216c400e8009009203e4039842900a9003e00182f3282e0054002800b0e6600342f580a900fa04644c288f705f61c142d884b705dd002e0018015001a00140548081003200ac04280bb019216e4005834d09860bcc09584e700e1002e0058015001a404a005c0c90056006400180151e0612fc01197a702560542001c015000a024400782f30006002c0ae810b035a0412001c00f05e60014054808100560214064812b00a6139c001400b800a0054228800f05e6009c0ab8449001a004400e80210026002c2d88d2d003e1ccca27824d0855007e00a800d001e0bcc0108013000a114400f87ab00ea252416581188043003c1798015027605242e7801e8017003c00a8005089e00340548063002607cc2d8802100161cca010c00f05e6001400a8451004e055c098801f802a008c00782f3000a11440138157001a024404f8021003e052417e90c7287205d2010c00501220054228800f05e6009c0ab809f0da6008c224800d01520044019825d004203ac2d880af1a5a0d2c0458429149a22641b3805f01e601745d34021804e001400a8449001e0bcc0068013006e47ec07a803d055a00840274027801e0bcc00a8005004e006c01785d105de007445c85f2803b0014021816e801f00540068005015218ec007811f003a018c00981f30b62073c01885b901e6154c0148035089200e400a800d006216e40798ee9000a0244008860702e6059a01cc005002a003431d800f023e007400985b1039e00c42dc80f30aa600a401a83ad012249241c796ba806b005400280910216041430886070e1e4c941df92490f0a015c1aa835102f20ea2014c015001a18ec002878f005204cc1dd4029802a003431d80050f1e270c03b801d002600c42dc80f30152018c0f9800f023e004401481f9038e05f2014c015001a00c42dc80f31dd2001404880110f6e071c157829b27c6014431281510e0a4e4200ec00f023e0054006863b000a02440548f4f0c2a1824306803500e65a74085848303f20a8c00e889d057200240758a8c801f0054006863b000a0244054800f04023b748258f4f182e18243068035057201ccb4e9053024e042c08c84e5090600243c2904f03f216c456580f0801f0054006863b002204f48448035002600a401881d3011e06ec10a800f058900d600a80610e1a183408c40298022584409e8015001a001405480630852335c01480de80631a5c2bc811880530054006801116710056020807b023e1b740028ea700d203f40548011002a1ccc0148035008600c457480390e1e01bc0f3803b0b4a002402d8f531e6a1e3419784290305010e4f38004806b032c07e800501520044b688ebf02ae4b1c0218259006a3cd47a98af10652060a021c00500d203f4054801108520cbc01a8f531e423c3c19481a3048d))) (q (ReplayFast.packedGroup 2 0x2e0018015000a000408780e102ba113c2288305001a02a40058157002e02e407480990011002e00380030002043c1828011003a02ac546802d012a04fa003c003002a0014000810f01c205742278451001a55d454f40038006001c40280150002002405c8007001a0c14008822f00b23972004c803000f) (q (ReplayFast.packedGroup 1 0x3840ae844f08a20c14008800b01ae002400e8a8d005a57d2004c003002a0014000810f01c2057422784510a1e019404881571aae005c05c81d90011) (ReplayFast.packedGroup 0 0x2d4003800300fe00540028001021e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41468 : (runProg 6 (evenMask 217) (s41468,get4 s41468 0) p41468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h12 h64 h68 h76 h84 h94 h96 h108 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s41468 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 (R u62 Z3278 62) 64),Z7040,(R u1 Z4 1)⟩,⟨Z773,Z4282,Z773,Z773⟩,⟨Z1458,(R Z5148 u84 84),Z1458,Z1458⟩,⟨(R Z2210 u44 44),(R Z5646 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3508,Z7203,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z964 u84 84),Z4500,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u65 Z1695 65),Z5301,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2428,Z5801,Z2428,Z2428⟩⟩,⟨⟨(R u1 Z392 1),Z3691,Z7372,(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),Z4935,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1845,(R Z5432 u96 96),Z1845,Z1845⟩,⟨(R Z2635 u52 52),(R Z6758 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z620,(R Z3903 u84 84),Z7642,Z620⟩,⟨Z1341,(R Z5066 u84 84),Z1341,Z1341⟩,⟨(R u71 Z2021 71),Z5570,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2872 u120 120),(R Z6869 u68 68),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3353,Z7071,(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R Z4358 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5176 u84 84),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2234,Z5680,Z2234,Z2234⟩⟩,⟨⟨Z294,Z3548,Z7243,Z294⟩,⟨(R Z993 u52 52),Z4595,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1740,(R Z5344 u96 96),Z1740,Z1740⟩,⟨Z2451,(R Z5847 u120 120),Z2451,Z2451⟩⟩,⟨⟨(R u12 Z443 12),Z3738,Z7447,(R u12 Z443 12)⟩,⟨Z1191,(R Z4966 u96 96),Z1191,Z1191⟩,⟨Z1895,Z5463,Z1895,Z1895⟩,⟨Z2658,(R Z6783 u68 68),Z2658,Z2658⟩⟩,⟨⟨Z652,Z4088,Z7713,Z652⟩,⟨Z1370,(R Z5083 u84 84),Z1370,Z1370⟩,⟨Z2055,(R Z5594 u96 96),Z2055,Z2055⟩,⟨(R u121 Z2955 121),Z6898,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3422,Z7108,(R u1 Z41 1)⟩,⟨Z879,(R Z4421 u96 96),Z879,Z879⟩,⟨Z1578,Z5208,Z1578,Z1578⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5707,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩⟩,⟨⟨(R u71 Z321 71),Z3593,Z7294,(R u71 Z321 71)⟩,⟨Z1072,Z4671,Z1072,Z1072⟩,⟨Z1761,Z5376,Z1761,Z1761⟩,⟨(R u57 Z2518 57),(R Z6717 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z491,Z3786,Z7512,Z491⟩,⟨Z1235,(R Z4990 u96 96),Z1235,Z1235⟩,⟨Z1928,(R Z5506 u120 120),Z1928,Z1928⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6808 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u94 Z690 94),(R Z4142 u84 84),Z7754,(R u94 Z690 94)⟩,⟨Z1391,(R Z5106 u84 84),Z1391,Z1391⟩,⟨(R u57 Z2089 57),(R Z5612 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),Z6925,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3451,Z7155,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z916 u84 84),(R Z4450 u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1612,(R Z5243 u96 96),Z1612,Z1612⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5776 u120 120),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z3642,Z7334,(R u7 Z338 7)⟩,⟨Z1105,(R Z4909 u84 84),Z1105,Z1105⟩,⟨Z1799,Z5407,Z1799,Z1799⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6740 u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u12 Z548 12),Z3833,Z7581,(R u12 Z548 12)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5036,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u7 Z1984 7),Z5527,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2830,(R Z6840 u68 68),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z736 71),Z4214,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1407,(R (R (R Z5124 u84 84) u96 96) u120 120),Z1407,Z1407⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5628 u96 96),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3254,Z6976,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3318,Z7045,(R u1 Z12 1)⟩,⟨Z782,(R Z4303 u120 120),Z782,Z782⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5157 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2217 108),(R (R Z5650 u96 96) u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩⟩,⟨⟨Z262,Z3517,Z7210,Z262⟩,⟨Z969,(R Z4504 u120 120),Z969,Z969⟩,⟨(R u65 Z1703 65),(R Z5311 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2435,(R Z5808 u120 120),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z402 1),Z3707,Z7401,(R u1 Z402 1)⟩,⟨(R u71 Z1161 71),Z4940,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u116 Z1850 116),(R Z5437 u96 96),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2643 116),(R Z6764 u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z629,Z3939,Z7647,Z629⟩,⟨Z1353,(R (R Z5070 u84 84) u120 120),Z1353,Z1353⟩,⟨Z2035,Z5580,Z2035,Z2035⟩,⟨Z2877,Z6885,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3373,Z7075,(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R Z4371 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5183 u84 84),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u108 Z2270 108),Z5686,(R u108 Z2270 108),(R u108 Z2270 108)⟩⟩,⟨⟨Z298,Z3564,Z7252,Z298⟩,⟨Z1028,Z4618,Z1028,Z1028⟩,⟨Z1746,(R Z5348 u96 96),Z1746,Z1746⟩,⟨(R u64 Z2462 64),(R Z5860 u120 120),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u12 Z456 12),Z3753,Z7461,(R u12 Z456 12)⟩,⟨Z1200,(R Z4976 u120 120),Z1200,Z1200⟩,⟨Z1900,Z5474,Z1900,Z1900⟩,⟨(R u116 Z2695 116),(R Z6787 u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z663,(R Z4111 u120 120),Z7734,Z663⟩,⟨Z1376,(R Z5088 u84 84),Z1376,Z1376⟩,⟨Z2067,(R Z5598 u96 96),Z2067,Z2067⟩,⟨(R u121 Z2962 121),Z6905,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3428,Z7128,(R u1 Z45 1)⟩,⟨Z887,(R Z4430 u96 96),Z887,Z887⟩,⟨Z1592,Z5221,Z1592,Z1592⟩,⟨Z2310,(R Z5744 u120 120),Z2310,Z2310⟩⟩,⟨⟨(R u71 Z326 71),Z3606,Z7299,(R u71 Z326 71)⟩,⟨Z1076,Z4702,Z1076,Z1076⟩,⟨Z1767,Z5381,Z1767,Z1767⟩,⟨(R u121 Z2538 121),(R Z6721 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u12 Z499 12),Z3803,Z7516,(R u12 Z499 12)⟩,⟨(R u121 Z1265 121),(R Z4999 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1951,(R Z5510 u96 96),Z1951,Z1951⟩,⟨Z2758,(R Z6815 u68 68),Z2758,Z2758⟩⟩,⟨⟨Z705,(R Z4155 u84 84),Z7824,Z705⟩,⟨Z1395,(R Z5111 u84 84),Z1395,Z1395⟩,⟨(R u57 Z2102 57),(R Z5616 u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3056 121),Z6933,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3458,Z7176,(R u12 Z155 12)⟩,⟨Z922,(R (R Z4459 u96 96) u120 120),Z922,Z922⟩,⟨Z1623,(R Z5255 u120 120),Z1623,Z1623⟩,⟨Z2402,Z5782,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z342 7),Z3649,Z7340,(R u7 Z342 7)⟩,⟨(R u94 Z1113 94),(R Z4915 u84 84),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1814,(R Z5416 u120 120),Z1814,Z1814⟩,⟨(R u116 Z2590 116),(R Z6745 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u12 Z554 12),Z3841,Z7590,(R u12 Z554 12)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5045,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u7 Z1992 7),Z5540,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2838,(R Z6845 u68 68),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z745 71),Z4227,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u12 Z1411 12),(R Z5128 u84 84),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5632 u96 96),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6987,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3326,Z7054,(R u1 Z16 1)⟩,⟨(R Z806 u76 76),Z4311,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u94 Z1476 94),(R Z5163 u84 84),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u108 Z2222 108),(R Z5660 u120 120),(R u108 Z2222 108),(R u108 Z2222 108)⟩⟩,⟨⟨Z269,Z3524,Z7220,Z269⟩,⟨Z975,Z4526,Z975,Z975⟩,⟨Z1720,(R Z5327 u96 96),Z1720,Z1720⟩,⟨Z2440,Z5821,Z2440,Z2440⟩⟩,⟨⟨(R u65 Z422 65),Z3713,Z7424,(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),Z4947,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5441 u96 96),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2647 116),(R Z6771 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z638,(R Z4050 u84 84),Z7689,Z638⟩,⟨Z1361,(R (R Z5075 u84 84) u96 96),Z1361,Z1361⟩,⟨Z2044,Z5586,Z2044,Z2044⟩,⟨(R (R Z2901 u52 52) u54 54),Z6889,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3380,Z7084,(R u65 Z33 65)⟩,⟨(R u65 Z851 65),Z4383,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1556,(R Z5192 u84 84),Z1556,Z1556⟩,⟨(R u108 Z2276 108),Z5696,(R u108 Z2276 108),(R u108 Z2276 108)⟩⟩,⟨⟨(R u7 Z312 7),Z3570,Z7265,(R u7 Z312 7)⟩,⟨Z1044,Z4646,Z1044,Z1044⟩,⟨Z1752,Z5352,Z1752,Z1752⟩,⟨(R u108 Z2485 108),Z5868,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨Z476,Z3763,Z7471,Z476⟩,⟨Z1206,(R Z4982 u96 96),Z1206,Z1206⟩,⟨Z1911,Z5488,Z1911,Z1911⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z6794 u68 68),(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4119,Z7742,(R (R Z678 u30 30) u46 46)⟩,⟨Z1381,(R Z5096 u84 84),Z1381,Z1381⟩,⟨(R Z2077 u120 120),(R Z5603 u96 96),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3019 57),Z6911,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3437,Z7132,(R u65 Z69 65)⟩,⟨Z908,(R Z4436 u96 96),Z908,Z908⟩,⟨Z1598,Z5233,Z1598,Z1598⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5751 u120 120),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z3613,Z7309,(R u71 Z330 71)⟩,⟨Z1088,(R Z4723 u120 120),Z1088,Z1088⟩,⟨Z1773,Z5390,Z1773,Z1773⟩,⟨(R u121 Z2547 121),(R Z6731 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z535,Z3818,Z7523,Z535⟩,⟨(R u121 Z1274 121),Z5015,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5514 u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6823 u68 68),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4176 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1399,(R (R Z5116 u84 84) u96 96),Z1399,Z1399⟩,⟨(R u121 Z2119 121),(R Z5620 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3060 121),Z6938,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3489,Z7189,(R u12 Z161 12)⟩,⟨Z940,(R Z4463 u96 96),Z940,Z940⟩,⟨(R u1 Z1666 1),(R Z5274 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2411,(R Z5786 u120 120),Z2411,Z2411⟩⟩,⟨⟨(R u71 Z363 71),Z3661,Z7347,(R u71 Z363 71)⟩,⟨Z1129,(R Z4920 u84 84),Z1129,Z1129⟩,⟨Z1818,Z5421,Z1818,Z1818⟩,⟨Z2613,(R Z6750 u68 68),Z2613,Z2613⟩⟩,⟨⟨(R u12 Z563 12),Z3861,Z7596,(R u12 Z563 12)⟩,⟨(R u94 Z1319 94),Z5056,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u7 Z1997 7),Z5549,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2850,(R Z6857 u68 68),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z751 71),Z4252,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1424,(R Z5134 u84 84),Z1424,Z1424⟩,⟨(R u108 Z2177 108),(R Z5636 u96 96),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3263 u125 125),Z6994,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z7060,(R u65 Z20 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z4338,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1487,(R (R Z5169 u84 84) u120 120),Z1487,Z1487⟩,⟨Z2226,(R Z5669 u120 120),Z2226,Z2226⟩⟩,⟨⟨Z288,Z3534,Z7228,Z288⟩,⟨Z982,Z4586,Z982,Z982⟩,⟨Z1729,(R Z5340 u96 96),Z1729,Z1729⟩,⟨Z2446,(R Z5836 u120 120),Z2446,Z2446⟩⟩,⟨⟨(R u65 Z430 65),Z3722,Z7437,(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),(R Z4953 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1879,Z5452,Z1879,Z1879⟩,⟨Z2652,(R Z6776 u68 68),Z2652,Z2652⟩⟩,⟨⟨Z647,(R Z4072 u96 96),Z7694,Z647⟩,⟨Z1365,(R Z5079 u84 84),Z1365,Z1365⟩,⟨Z2050,(R Z5590 u96 96),Z2050,Z2050⟩,⟨(R u57 Z2945 57),Z6893,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3386,Z7097,(R u1 Z37 1)⟩,⟨Z859,Z4394,Z859,Z859⟩,⟨Z1565,Z5201,Z1565,Z1565⟩,⟨(R u108 Z2285 108),Z5703,(R u108 Z2285 108),(R u108 Z2285 108)⟩⟩,⟨⟨(R u7 Z317 7),Z3578,Z7273,(R u7 Z317 7)⟩,⟨Z1056,(R Z4662 u120 120),Z1056,Z1056⟩,⟨Z1757,Z5361,Z1757,Z1757⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6713 u68 68),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R Z487 u76 76),Z3780,Z7494,(R Z487 u76 76)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4986 u96 96),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1921,(R Z5496 u120 120),Z1921,Z1921⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),(R Z6799 u68 68),(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨Z683,(R Z4131 u84 84),Z7748,Z683⟩,⟨Z1387,(R Z5101 u84 84),Z1387,Z1387⟩,⟨(R Z2081 u120 120),(R Z5608 u96 96),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3032 57),Z6920,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨Z88,Z3445,Z7146,Z88⟩,⟨(R Z912 u84 84),(R Z4443 u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1603 u96 96),(R Z5238 u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2336,(R Z5765 u120 120),Z2336,Z2336⟩⟩,⟨⟨Z334,Z3632,Z7322,Z334⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4904 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1789,(R Z5400 u120 120),Z1789,Z1789⟩,⟨Z2556,(R Z6735 u68 68),Z2556,Z2556⟩⟩,⟨⟨(R Z543 u76 76),Z3824,Z7530,(R Z543 u76 76)⟩,⟨(R u121 Z1280 121),Z5020,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5518 u96 96) u120 120),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2825,(R Z6834 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z722 7),Z4200,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1403,(R (R Z5120 u84 84) u96 96),Z1403,Z1403⟩,⟨(R u121 Z2126 121),(R Z5624 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6953,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3501,Z7194,(R u7 (R u1 Z205 1) 7)⟩,⟨Z954,Z4472,Z954,Z954⟩,⟨(R u1 Z1675 1),Z5290,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2423,Z5794,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z370 71),Z3670,Z7356,(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),Z4927,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1831,Z5426,Z1831,Z1831⟩,⟨Z2630,(R Z6754 u68 68),Z2630,Z2630⟩⟩,⟨⟨(R (R u12 Z572 12) u44 44),Z3866,Z7626,(R (R u12 Z572 12) u44 44)⟩,⟨(R u94 Z1326 94),(R (R Z5060 u84 84) u96 96),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u71 Z2013 71),Z5559,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2865,(R Z6863 u68 68),Z2865,Z2865⟩⟩,⟨⟨(R u12 Z765 12),(R Z4264 u96 96),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5141 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2204,(R Z5641 u96 96),Z2204,Z2204⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7024,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 (R u62 Z3279 62) 64),Z7042,(R u1 Z6 1)⟩,⟨(R u12 Z775 12),Z4283,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1461,(R Z5151 u84 84),Z1461,Z1461⟩,⟨(R Z2212 u44 44),(R (R Z5647 u96 96) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3509,Z7204,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z966 u84 84),(R Z4501 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u65 Z1698 65),Z5302,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2430,Z5802,Z2430,Z2430⟩⟩,⟨⟨(R u1 Z396 1),Z3692,Z7391,(R u1 Z396 1)⟩,⟨(R u7 Z1148 7),Z4937,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z1846 108),(R Z5433 u96 96),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2638 u52 52),(R Z6759 u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z621,Z3907,Z7643,Z621⟩,⟨Z1346,(R Z5067 u84 84),Z1346,Z1346⟩,⟨(R u71 Z2022 71),Z5571,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2873 u120 120),(R Z6875 u68 68),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3357,Z7072,(R u65 Z26 65)⟩,⟨(R u1 Z825 1),Z4362,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5180 u84 84) u120 120),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2235,Z5682,Z2235,Z2235⟩⟩,⟨⟨Z295,Z3550,Z7248,Z295⟩,⟨(R Z996 u52 52),Z4602,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1741,(R Z5345 u96 96),Z1741,Z1741⟩,⟨Z2452,Z5848,Z2452,Z2452⟩⟩,⟨⟨(R u12 Z452 12),Z3739,Z7448,(R u12 Z452 12)⟩,⟨Z1193,Z4967,Z1193,Z1193⟩,⟨Z1897,(R Z5470 u120 120),Z1897,Z1897⟩,⟨Z2659,(R Z6784 u68 68),Z2659,Z2659⟩⟩,⟨⟨Z653,Z4091,Z7717,Z653⟩,⟨Z1372,(R (R Z5085 u84 84) u120 120),Z1372,Z1372⟩,⟨Z2057,(R (R Z5595 u96 96) u120 120),Z2057,Z2057⟩,⟨(R u121 Z2956 121),Z6900,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3424,Z7118,(R u1 Z42 1)⟩,⟨Z882,(R Z4422 u96 96),Z882,Z882⟩,⟨Z1579,(R Z5209 u96 96),Z1579,Z1579⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5714 u120 120),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩⟩,⟨⟨(R u71 Z322 71),Z3594,Z7295,(R u71 Z322 71)⟩,⟨Z1073,Z4686,Z1073,Z1073⟩,⟨Z1762,Z5377,Z1762,Z1762⟩,⟨(R u57 Z2521 57),(R Z6718 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R Z492 u76 76),Z3789,Z7513,(R Z492 u76 76)⟩,⟨(R u57 Z1239 57),Z4992,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1931,(R Z5507 u120 120),Z1931,Z1931⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6810 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u94 Z692 94),(R Z4150 u84 84),Z7760,(R u94 Z692 94)⟩,⟨Z1392,(R Z5107 u84 84),Z1392,Z1392⟩,⟨(R u57 Z2095 57),(R Z5613 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z6926,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3452,Z7158,(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,(R Z4451 u96 96),Z917,Z917⟩,⟨Z1614,(R (R Z5244 u96 96) u120 120),Z1614,Z1614⟩,⟨(R (R Z2346 u110 110) u125 125),Z5777,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z3644,Z7336,(R u7 Z339 7)⟩,⟨(R u94 Z1107 94),(R Z4911 u84 84),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1803,(R Z5409 u120 120),Z1803,Z1803⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6741 u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u12 Z549 12),Z3835,Z7587,(R u12 Z549 12)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5037,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u7 Z1986 7),(R Z5529 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2832,(R Z6841 u68 68),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z739 71),Z4215,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u12 Z1408 12),(R (R Z5125 u84 84) u96 96),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5629 u96 96) u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3255,Z6982,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3319,Z7046,(R u1 Z13 1)⟩,⟨Z788,Z4306,Z788,Z788⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5158 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2219 108),(R (R Z5651 u96 96) u120 120),(R u108 Z2219 108),(R u108 Z2219 108)⟩⟩,⟨⟨Z265,Z3519,Z7216,Z265⟩,⟨Z971,Z4505,Z971,Z971⟩,⟨(R u65 Z1704 65),(R Z5314 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2437,(R Z5814 u120 120),Z2437,Z2437⟩⟩,⟨⟨(R u65 Z415 65),Z3708,Z7404,(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),Z4944,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5438 u96 96),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2644 116),(R Z6767 u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z631,Z3947,Z7668,Z631⟩,⟨Z1355,(R Z5071 u84 84),Z1355,Z1355⟩,⟨Z2038,Z5582,Z2038,Z2038⟩,⟨(R u64 Z2886 64),Z6886,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,Z7077,(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R Z4372 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5188 u84 84),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u108 Z2271 108),Z5688,(R u108 Z2271 108),(R u108 Z2271 108)⟩⟩,⟨⟨(R u7 Z304 7),Z3566,Z7254,(R u7 Z304 7)⟩,⟨Z1032,Z4619,Z1032,Z1032⟩,⟨Z1749,(R (R Z5349 u96 96) u120 120),Z1749,Z1749⟩,⟨Z2463,(R Z5861 u120 120),Z2463,Z2463⟩⟩,⟨⟨Z459,Z3754,Z7463,Z459⟩,⟨Z1202,Z4977,Z1202,Z1202⟩,⟨Z1903,Z5479,Z1903,Z1903⟩,⟨(R u116 Z2700 116),(R Z6788 u68 68),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4114,Z7736,(R (R Z675 u30 30) u46 46)⟩,⟨Z1377,(R (R Z5089 u84 84) u96 96),Z1377,Z1377⟩,⟨Z2069,(R Z5599 u96 96),Z2069,Z2069⟩,⟨(R u121 Z2963 121),Z6906,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3430,Z7129,(R u65 Z66 65)⟩,⟨Z888,(R Z4431 u96 96),Z888,Z888⟩,⟨Z1594,(R Z5222 u96 96),Z1594,Z1594⟩,⟨Z2313,Z5745,Z2313,Z2313⟩⟩,⟨⟨(R u71 Z327 71),Z3608,Z7300,(R u71 Z327 71)⟩,⟨Z1077,Z4714,Z1077,Z1077⟩,⟨Z1768,Z5382,Z1768,Z1768⟩,⟨(R u121 Z2541 121),(R Z6723 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u12 Z500 12),Z3805,Z7519,(R u12 Z500 12)⟩,⟨(R u121 Z1268 121),Z5000,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1954,(R Z5511 u96 96),Z1954,Z1954⟩,⟨Z2761,(R Z6818 u68 68),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z707 7),(R Z4162 u84 84),Z7826,(R u7 Z707 7)⟩,⟨Z1396,(R (R Z5112 u84 84) u120 120),Z1396,Z1396⟩,⟨(R u121 Z2112 121),(R Z5617 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3057 121),Z6934,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3469,Z7178,(R u12 Z156 12)⟩,⟨Z926,(R (R Z4460 u96 96) u120 120),Z926,Z926⟩,⟨(R Z1627 u30 30),Z5257,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2404,(R Z5783 u120 120),Z2404,Z2404⟩⟩,⟨⟨(R u7 Z343 7),Z3651,Z7342,(R u7 Z343 7)⟩,⟨(R u94 Z1116 94),(R Z4916 u84 84),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1815,Z5417,Z1815,Z1815⟩,⟨Z2596,(R Z6747 u68 68),Z2596,Z2596⟩⟩,⟨⟨(R u12 Z557 12),Z3854,Z7591,(R u12 Z557 12)⟩,⟨(R u94 Z1315 94),Z5052,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u7 Z1993 7),Z5541,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2843,(R Z6847 u68 68),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z746 71),Z4230,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1412,(R Z5129 u84 84),Z1412,Z1412⟩,⟨(R u108 Z2164 108),(R Z5633 u96 96),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6991,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3328,Z7055,(R u1 Z17 1)⟩,⟨(R (R Z807 u76 76) u96 96),(R Z4318 u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u94 Z1481 94),(R Z5165 u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u108 Z2223 108),Z5661,(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨Z270,Z3530,Z7222,Z270⟩,⟨Z976,Z4555,Z976,Z976⟩,⟨Z1723,Z5330,Z1723,Z1723⟩,⟨Z2441,Z5826,Z2441,Z2441⟩⟩,⟨⟨(R u65 Z424 65),Z3715,Z7427,(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R Z4949 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1871,(R Z5442 u96 96),Z1871,Z1871⟩,⟨(R u116 Z2648 116),(R Z6772 u68 68),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z641,Z4058,Z7690,Z641⟩,⟨Z1362,(R Z5076 u84 84),Z1362,Z1362⟩,⟨Z2047,(R Z5587 u96 96),Z2047,Z2047⟩,⟨(R u57 Z2939 57),Z6890,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,Z7085,(R u65 Z34 65)⟩,⟨(R u65 Z853 65),Z4386,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1557,Z5193,Z1557,Z1557⟩,⟨(R u108 Z2279 108),(R Z5699 u120 120),(R u108 Z2279 108),(R u108 Z2279 108)⟩⟩,⟨⟨(R u7 Z314 7),Z3572,Z7266,(R u7 Z314 7)⟩,⟨Z1046,Z4647,Z1046,Z1046⟩,⟨Z1754,Z5353,Z1754,Z1754⟩,⟨(R u108 Z2487 108),(R Z5869 u120 120),(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨Z484,Z3775,Z7482,Z484⟩,⟨Z1207,(R Z4983 u96 96),Z1207,Z1207⟩,⟨Z1914,Z5489,Z1914,Z1914⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),(R Z6795 u68 68),(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨Z679,(R Z4126 u84 84),Z7743,Z679⟩,⟨Z1384,(R Z5098 u84 84),Z1384,Z1384⟩,⟨Z2078,(R (R Z5605 u96 96) u120 120),Z2078,Z2078⟩,⟨(R u57 Z3020 57),Z6912,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3439,Z7134,(R u65 Z70 65)⟩,⟨Z909,(R Z4439 u96 96),Z909,Z909⟩,⟨(R Z1600 u96 96),Z5234,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5756,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z3615,Z7310,(R u71 Z331 71)⟩,⟨(R Z1097 u30 30),(R Z4724 u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1779,(R Z5394 u120 120),Z1779,Z1779⟩,⟨(R u121 Z2548 121),(R Z6732 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z538,Z3821,Z7524,Z538⟩,⟨(R u121 Z1276 121),Z5016,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z1972 u110 110),(R Z5515 u96 96),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6829 u68 68),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4178 u84 84) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u12 Z1400 12),(R (R Z5117 u84 84) u96 96),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u121 Z2121 121),(R Z5621 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3071,Z6939,Z3071,Z3071⟩⟩⟩,⟨⟨⟨Z164,Z3491,Z7191,Z164⟩,⟨Z941,(R Z4464 u96 96),Z941,Z941⟩,⟨(R u1 Z1668 1),Z5275,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2412,(R Z5787 u120 120),Z2412,Z2412⟩⟩,⟨⟨(R u71 Z364 71),Z3663,Z7353,(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),Z4921,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1819,Z5422,Z1819,Z1819⟩,⟨Z2625,(R Z6751 u68 68),Z2625,Z2625⟩⟩,⟨⟨(R (R u12 Z569 12) u44 44),Z3862,Z7605,(R (R u12 Z569 12) u44 44)⟩,⟨(R u94 Z1320 94),(R Z5057 u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u71 Z2007 71),Z5550,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2851,(R Z6858 u68 68),Z2851,Z2851⟩⟩,⟨⟨Z758,Z4258,Z758,Z758⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5135 u84 84) u120 120),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5637 u96 96),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6995,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,Z7061,(R u65 Z21 65)⟩,⟨Z811,Z4342,Z811,Z811⟩,⟨Z1490,(R Z5170 u84 84),Z1490,Z1490⟩,⟨Z2228,Z5670,Z2228,Z2228⟩⟩,⟨⟨Z289,Z3545,Z7238,Z289⟩,⟨Z984,Z4587,Z984,Z984⟩,⟨Z1732,(R Z5341 u96 96),Z1732,Z1732⟩,⟨Z2448,Z5837,Z2448,Z2448⟩⟩,⟨⟨(R u65 Z431 65),Z3733,Z7444,(R u65 Z431 65)⟩,⟨Z1182,Z4956,Z1182,Z1182⟩,⟨Z1885,Z5453,Z1885,Z1885⟩,⟨Z2655,(R Z6779 u68 68),Z2655,Z2655⟩⟩,⟨⟨Z649,Z4076,Z7696,Z649⟩,⟨Z1366,(R Z5080 u84 84),Z1366,Z1366⟩,⟨Z2052,(R Z5591 u96 96),Z2052,Z2052⟩,⟨(R u57 Z2946 57),Z6894,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3388,Z7100,(R u1 Z38 1)⟩,⟨Z864,Z4408,Z864,Z864⟩,⟨Z1566,(R Z5205 u120 120),Z1566,Z1566⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5704,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩⟩,⟨⟨(R u71 Z318 71),Z3579,Z7275,(R u71 Z318 71)⟩,⟨Z1058,(R Z4663 u120 120),Z1058,Z1058⟩,⟨Z1758,Z5362,Z1758,Z1758⟩,⟨Z2507,(R Z6714 u68 68),Z2507,Z2507⟩⟩,⟨⟨(R Z488 u76 76),Z3782,Z7502,(R Z488 u76 76)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z4987 u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z1923,Z5497,Z1923,Z1923⟩,⟨Z2719,(R Z6801 u68 68),Z2719,Z2719⟩⟩,⟨⟨(R u94 Z684 94),(R (R Z4138 u84 84) u96 96),Z7749,(R u94 Z684 94)⟩,⟨Z1388,(R (R Z5102 u84 84) u96 96),Z1388,Z1388⟩,⟨(R Z2082 u120 120),(R Z5609 u96 96),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3033 57),Z6922,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3446,Z7147,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z913 u84 84),(R Z4444 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1604 u96 96),(R Z5240 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2339,Z5766,Z2339,Z2339⟩⟩,⟨⟨(R u7 Z335 7),Z3633,Z7326,(R u7 Z335 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4905 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1790,Z5401,Z1790,Z1790⟩,⟨Z2560,(R Z6737 u68 68),Z2560,Z2560⟩⟩,⟨⟨(R Z544 u76 76),Z3825,Z7541,(R Z544 u76 76)⟩,⟨Z1282,Z5029,Z1282,Z1282⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5519 u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2826,(R Z6836 u68 68),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z723 7),(R Z4203 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u12 Z1404 12),(R (R Z5121 u84 84) u96 96),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u121 Z2128 121),(R Z5625 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3211,Z6961,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3503,Z7195,(R u7 (R u1 Z206 1) 7)⟩,⟨Z956,Z4478,Z956,Z956⟩,⟨(R u65 Z1689 65),Z5292,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2425,Z5796,Z2425,Z2425⟩⟩,⟨⟨(R Z386 u68 68),Z3677,Z7357,(R Z386 u68 68)⟩,⟨(R u7 Z1141 7),Z4930,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5428 u120 120),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2632,(R Z6755 u68 68),Z2632,Z2632⟩⟩,⟨⟨Z599,Z3868,Z7633,Z599⟩,⟨Z1328,(R Z5061 u84 84),Z1328,Z1328⟩,⟨(R u71 Z2016 71),(R Z5563 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2866,(R Z6864 u68 68),Z2866,Z2866⟩⟩,⟨⟨(R u12 Z769 12),Z4274,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5142 u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2206,(R Z5642 u96 96),Z2206,Z2206⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7030,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 (R u62 Z3280 62) 64),Z7043,(R u1 Z7 1)⟩,⟨(R u12 Z776 12),Z4286,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1464,(R (R Z5154 u84 84) u120 120),Z1464,Z1464⟩,⟨(R Z2213 u44 44),(R Z5648 u96 96),(R Z2213 u44 44),(R Z2213 u44 44)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3512,Z7205,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z967 u84 84),(R Z4502 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u65 Z1700 65),(R Z5304 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2431,Z5805,Z2431,Z2431⟩⟩,⟨⟨(R u1 Z398 1),Z3694,Z7398,(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),Z4938,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u116 Z1847 116),(R Z5434 u96 96),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2640 116),(R Z6761 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z623,Z3927,Z7644,Z623⟩,⟨Z1349,(R Z5068 u84 84),Z1349,Z1349⟩,⟨(R u71 Z2023 71),Z5575,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2874 u120 120),(R Z6877 u68 68),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3359,Z7073,(R u65 Z27 65)⟩,⟨(R u1 Z827 1),Z4366,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5181 u84 84),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2241,(R Z5684 u120 120),Z2241,Z2241⟩⟩,⟨⟨Z296,Z3551,Z7249,Z296⟩,⟨Z1023,(R Z4610 u120 120),Z1023,Z1023⟩,⟨Z1743,(R Z5346 u96 96),Z1743,Z1743⟩,⟨Z2453,(R Z5850 u120 120),Z2453,Z2453⟩⟩,⟨⟨(R u12 Z453 12),Z3750,Z7450,(R u12 Z453 12)⟩,⟨Z1195,Z4969,Z1195,Z1195⟩,⟨Z1898,Z5471,Z1898,Z1898⟩,⟨Z2665,(R Z6785 u68 68),Z2665,Z2665⟩⟩,⟨⟨Z654,Z4094,Z7726,Z654⟩,⟨Z1373,(R Z5086 u84 84),Z1373,Z1373⟩,⟨Z2058,(R Z5596 u96 96),Z2058,Z2058⟩,⟨(R u121 Z2957 121),Z6902,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3425,Z7121,(R u1 Z43 1)⟩,⟨Z884,(R Z4424 u96 96),Z884,Z884⟩,⟨Z1590,Z5216,Z1590,Z1590⟩,⟨Z2295,Z5715,Z2295,Z2295⟩⟩,⟨⟨(R u71 Z324 71),Z3595,Z7297,(R u71 Z324 71)⟩,⟨Z1074,(R Z4698 u120 120),Z1074,Z1074⟩,⟨Z1764,(R Z5379 u120 120),Z1764,Z1764⟩,⟨(R u57 Z2522 57),(R Z6719 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z493,Z3792,Z7514,Z493⟩,⟨(R u57 Z1242 57),Z4994,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1937,Z5508,Z1937,Z1937⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6811 u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u94 Z695 94),(R Z4151 u84 84),Z7800,(R u94 Z695 94)⟩,⟨Z1393,(R Z5108 u84 84),Z1393,Z1393⟩,⟨(R u57 Z2097 57),(R (R Z5614 u96 96) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3048 121),Z6931,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3454,Z7164,(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,(R Z4456 u96 96),Z919,Z919⟩,⟨(R u64 Z1615 64),(R Z5245 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2347 u125 125),Z5779,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z3645,Z7337,(R u7 Z340 7)⟩,⟨Z1108,(R Z4912 u84 84),Z1108,Z1108⟩,⟨Z1805,(R Z5412 u120 120),Z1805,Z1805⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6742 u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u12 Z551 12),Z3837,Z7588,(R u12 Z551 12)⟩,⟨(R Z1312 u58 58),(R Z5039 u120 120),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u7 Z1987 7),Z5530,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2834,(R Z6842 u68 68),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z740 71),Z4218,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1409,(R (R Z5126 u84 84) u96 96),Z1409,Z1409⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5630 u96 96),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3256,Z6983,Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3321,Z7048,(R u1 Z14 1)⟩,⟨Z799,Z4308,Z799,Z799⟩,⟨(R u94 Z1474 94),(R Z5159 u84 84),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u108 Z2220 108),(R Z5652 u96 96),(R u108 Z2220 108),(R u108 Z2220 108)⟩⟩,⟨⟨Z267,Z3521,Z7217,Z267⟩,⟨Z972,Z4512,Z972,Z972⟩,⟨Z1706,Z5317,Z1706,Z1706⟩,⟨Z2438,Z5817,Z2438,Z2438⟩⟩,⟨⟨(R u65 Z418 65),Z3710,Z7413,(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),Z4945,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u116 Z1856 116),(R Z5439 u96 96),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2645 116),(R Z6768 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z632,Z3955,Z7681,Z632⟩,⟨Z1358,(R Z5072 u84 84),Z1358,Z1358⟩,⟨Z2041,(R Z5584 u120 120),Z2041,Z2041⟩,⟨Z2888,Z6887,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3376,Z7079,(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z4376,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1553,(R (R Z5190 u84 84) u120 120),Z1553,Z1553⟩,⟨(R u108 Z2273 108),(R Z5690 u120 120),(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨(R u7 Z306 7),Z3568,Z7256,(R u7 Z306 7)⟩,⟨Z1038,Z4623,Z1038,Z1038⟩,⟨Z1750,(R Z5350 u96 96),Z1750,Z1750⟩,⟨(R u64 Z2464 64),Z5864,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z465,Z3756,Z7465,Z465⟩,⟨Z1203,(R Z4979 u96 96),Z1203,Z1203⟩,⟨Z1905,Z5480,Z1905,Z1905⟩,⟨(R u116 Z2706 116),(R Z6790 u68 68),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4116,Z7740,(R (R Z676 u30 30) u46 46)⟩,⟨Z1378,(R Z5094 u84 84),Z1378,Z1378⟩,⟨Z2071,(R Z5600 u96 96),Z2071,Z2071⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6909,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3433,Z7130,(R u65 Z67 65)⟩,⟨Z897,(R Z4434 u96 96),Z897,Z897⟩,⟨Z1595,Z5223,Z1595,Z1595⟩,⟨(R (R Z2316 u46 46) u61 61),Z5748,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z3610,Z7301,(R u71 Z328 71)⟩,⟨Z1079,(R Z4721 u120 120),Z1079,Z1079⟩,⟨Z1770,Z5388,Z1770,Z1770⟩,⟨(R u121 Z2542 121),(R Z6725 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u12 Z503 12),Z3806,Z7521,(R u12 Z503 12)⟩,⟨(R u121 Z1270 121),Z5001,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1957,(R Z5512 u96 96),Z1957,Z1957⟩,⟨Z2764,(R Z6819 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z710 7),(R Z4168 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u12 Z1397 12),(R Z5113 u84 84),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u121 Z2115 121),(R Z5618 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3058 121),Z6936,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3472,Z7180,(R u12 Z158 12)⟩,⟨Z932,(R Z4461 u96 96),Z932,Z932⟩,⟨Z1659,Z5266,Z1659,Z1659⟩,⟨Z2407,Z5784,Z2407,Z2407⟩⟩,⟨⟨(R u7 Z344 7),Z3653,Z7343,(R u7 Z344 7)⟩,⟨(R u94 Z1119 94),(R (R Z4918 u84 84) u120 120),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1816,Z5419,Z1816,Z1816⟩,⟨(R u116 Z2602 116),(R Z6748 u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u12 Z558 12),Z3858,Z7592,(R u12 Z558 12)⟩,⟨Z1316,(R Z5054 u120 120),Z1316,Z1316⟩,⟨(R u7 Z1995 7),Z5544,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2848,(R Z6849 u68 68),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z748 71),(R Z4243 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u12 Z1413 12),(R Z5130 u84 84),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u108 Z2166 108),(R Z5634 u96 96),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6992,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3335,Z7058,(R u1 Z18 1)⟩,⟨(R Z808 u96 96),Z4322,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1484,(R Z5166 u84 84),Z1484,Z1484⟩,⟨(R u108 Z2224 108),Z5662,(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨Z284,Z3531,Z7226,Z284⟩,⟨Z978,Z4559,Z978,Z978⟩,⟨Z1724,(R Z5337 u120 120),Z1724,Z1724⟩,⟨Z2443,Z5833,Z2443,Z2443⟩⟩,⟨⟨(R u65 Z427 65),Z3716,Z7434,(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),Z4950,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1873,Z5449,Z1873,Z1873⟩,⟨(R u116 Z2649 116),(R Z6773 u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z644,Z4059,Z7691,Z644⟩,⟨Z1363,(R Z5077 u84 84),Z1363,Z1363⟩,⟨Z2048,(R Z5588 u96 96),Z2048,Z2048⟩,⟨(R u57 Z2940 57),Z6891,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨Z35,Z3384,Z7088,Z35⟩,⟨(R u65 Z854 65),Z4390,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1560,(R Z5195 u96 96),Z1560,Z1560⟩,⟨(R u108 Z2280 108),Z5701,(R u108 Z2280 108),(R u108 Z2280 108)⟩⟩,⟨⟨(R u7 Z315 7),Z3574,Z7267,(R u7 Z315 7)⟩,⟨Z1049,Z4650,Z1049,Z1049⟩,⟨Z1755,Z5358,Z1755,Z1755⟩,⟨Z2489,Z5871,Z2489,Z2489⟩⟩,⟨⟨Z485,Z3776,Z7490,Z485⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z4984 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z1919,(R Z5491 u120 120),Z1919,Z1919⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6796 u68 68),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z680,(R Z4128 u84 84),Z7745,Z680⟩,⟨Z1385,(R (R Z5099 u84 84) u120 120),Z1385,Z1385⟩,⟨(R Z2079 u120 120),(R Z5606 u96 96),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3021 57),Z6918,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3441,Z7136,(R u65 Z71 65)⟩,⟨Z910,(R Z4440 u96 96),Z910,Z910⟩,⟨(R Z1601 u96 96),(R Z5235 u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2332,Z5759,Z2332,Z2332⟩⟩,⟨⟨(R u71 Z332 71),Z3616,Z7314,(R u71 Z332 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4726 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1787,Z5395,Z1787,Z1787⟩,⟨(R u121 Z2550 121),(R Z6733 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z540 u76 76),Z3822,Z7526,(R Z540 u76 76)⟩,⟨(R u121 Z1277 121),(R Z5018 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z1973 u118 118),(R Z5516 u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6831 u68 68),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4182 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1401,(R (R Z5118 u84 84) u96 96),Z1401,Z1401⟩,⟨(R u121 Z2123 121),(R (R Z5622 u96 96) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3095 u44 44) u52 52) u58 58),Z6949,(R (R (R Z3095 u44 44) u52 52) u58 58),(R (R (R Z3095 u44 44) u52 52) u58 58)⟩⟩⟩,⟨⟨⟨Z194,Z3498,Z7192,Z194⟩,⟨Z942,(R Z4466 u96 96),Z942,Z942⟩,⟨(R u1 Z1672 1),(R Z5282 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2413,Z5788,Z2413,Z2413⟩⟩,⟨⟨(R u71 Z368 71),Z3665,Z7354,(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),(R Z4924 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1822,Z5424,Z1822,Z1822⟩,⟨Z2626,(R Z6752 u68 68),Z2626,Z2626⟩⟩,⟨⟨(R (R u12 Z570 12) u44 44),Z3863,Z7607,(R (R u12 Z570 12) u44 44)⟩,⟨Z1322,(R Z5058 u84 84),Z1322,Z1322⟩,⟨(R u71 Z2010 71),Z5551,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2862,(R Z6860 u68 68),Z2862,Z2862⟩⟩,⟨⟨(R u12 Z759 12),(R Z4262 u96 96),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5136 u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2189,(R Z5639 u96 96),Z2189,Z2189⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6996,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,Z7068,(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z4343,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1499 u125 125),(R Z5172 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2230,Z5671,Z2230,Z2230⟩⟩,⟨⟨Z291,Z3546,Z7240,Z291⟩,⟨Z987,Z4590,Z987,Z987⟩,⟨Z1734,(R Z5342 u96 96),Z1734,Z1734⟩,⟨Z2449,(R Z5840 u120 120),Z2449,Z2449⟩⟩,⟨⟨Z436,Z3735,Z7445,Z436⟩,⟨Z1183,(R Z4963 u120 120),Z1183,Z1183⟩,⟨Z1893,Z5457,Z1893,Z1893⟩,⟨Z2656,(R Z6780 u68 68),Z2656,Z2656⟩⟩,⟨⟨Z650,Z4082,Z7705,Z650⟩,⟨Z1368,(R Z5081 u84 84),Z1368,Z1368⟩,⟨Z2053,(R Z5592 u96 96),Z2053,Z2053⟩,⟨(R u57 Z2947 57),Z6895,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3390,Z7102,(R u1 Z39 1)⟩,⟨Z875,Z4414,Z875,Z875⟩,⟨Z1574,Z5206,Z1574,Z1574⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5705 u120 120),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩⟩,⟨⟨(R u71 Z319 71),Z3589,Z7278,(R u71 Z319 71)⟩,⟨Z1067,Z4666,Z1067,Z1067⟩,⟨Z1759,(R Z5370 u120 120),Z1759,Z1759⟩,⟨(R u57 Z2509 57),(R Z6715 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z489 u76 76),Z3783,Z7503,(R Z489 u76 76)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z4988 u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z1924,Z5498,Z1924,Z1924⟩,⟨Z2735,(R Z6803 u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u94 Z686 94),(R (R Z4139 u84 84) u96 96),Z7751,(R u94 Z686 94)⟩,⟨Z1389,(R Z5103 u84 84),Z1389,Z1389⟩,⟨Z2083,(R Z5610 u96 96),Z2083,Z2083⟩,⟨(R u57 Z3034 57),Z6923,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3447,Z7152,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z914 u84 84),(R Z4446 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1605,(R Z5241 u96 96),Z1605,Z1605⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5771 u120 120),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z3635,Z7332,(R u7 Z336 7)⟩,⟨Z1103,(R Z4907 u84 84),Z1103,Z1103⟩,⟨Z1791,(R Z5405 u120 120),Z1791,Z1791⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6738 u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z545,Z3829,Z7568,Z545⟩,⟨Z1288,(R Z5033 u120 120),Z1288,Z1288⟩,⟨Z1977,(R Z5520 u96 96),Z1977,Z1977⟩,⟨Z2827,(R Z6838 u68 68),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z725 7),(R Z4204 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1405,(R (R Z5122 u84 84) u96 96),Z1405,Z1405⟩,⟨Z2131,(R Z5626 u96 96),Z2131,Z2131⟩,⟨(R u64 Z3221 64),Z6972,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3505,Z7197,(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,Z4484,Z958,Z958⟩,⟨(R u65 Z1692 65),(R Z5295 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2426,Z5797,Z2426,Z2426⟩⟩,⟨⟨Z387,Z3689,Z7359,Z387⟩,⟨(R u7 Z1143 7),Z4931,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5429,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2633,(R Z6756 u68 68),Z2633,Z2633⟩⟩,⟨⟨Z609,Z3875,Z7634,Z609⟩,⟨(R u94 Z1331 94),(R Z5063 u84 84),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u71 Z2018 71),Z5564,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2868,(R Z6866 u68 68),Z2868,Z2868⟩⟩,⟨⟨(R u12 Z770 12),Z4275,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5145 u84 84) u120 120),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2207,(R (R Z5644 u96 96) u120 120),Z2207,Z2207⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7038,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3317,Z7044,(R u1 Z11 1)⟩,⟨(R u12 Z777 12),Z4292,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5155 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2216 108),(R Z5649 u96 96),(R u108 Z2216 108),(R u108 Z2216 108)⟩⟩,⟨⟨Z247,Z3515,Z7208,Z247⟩,⟨(R Z968 u84 84),(R Z4503 u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u65 Z1701 65),(R Z5310 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2433,Z5806,Z2433,Z2433⟩⟩,⟨⟨(R u1 Z401 1),Z3696,Z7400,(R u1 Z401 1)⟩,⟨(R u71 Z1158 71),(R Z4939 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z1849 108),(R Z5436 u96 96),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2642 116),(R Z6763 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z625,Z3931,Z7645,Z625⟩,⟨Z1352,(R Z5069 u84 84),Z1352,Z1352⟩,⟨Z2030,Z5576,Z2030,Z2030⟩,⟨(R Z2876 u120 120),Z6884,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3372,Z7074,(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z4370 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5182 u84 84),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u108 Z2269 108),Z5685,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨Z297,Z3563,Z7250,Z297⟩,⟨Z1025,Z4614,Z1025,Z1025⟩,⟨Z1744,(R Z5347 u96 96),Z1744,Z1744⟩,⟨Z2454,(R Z5851 u120 120),Z2454,Z2454⟩⟩,⟨⟨(R u12 Z454 12),Z3752,Z7452,(R u12 Z454 12)⟩,⟨Z1197,Z4972,Z1197,Z1197⟩,⟨Z1899,Z5472,Z1899,Z1899⟩,⟨(R u116 Z2694 116),(R Z6786 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z657,Z4095,Z7733,Z657⟩,⟨Z1375,(R Z5087 u84 84),Z1375,Z1375⟩,⟨Z2061,(R Z5597 u96 96),Z2061,Z2061⟩,⟨(R u121 Z2961 121),Z6903,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3427,Z7123,(R u1 Z44 1)⟩,⟨Z885,(R Z4428 u96 96),Z885,Z885⟩,⟨Z1591,Z5220,Z1591,Z1591⟩,⟨Z2308,Z5733,Z2308,Z2308⟩⟩,⟨⟨(R u71 Z325 71),Z3596,Z7298,(R u71 Z325 71)⟩,⟨Z1075,(R Z4699 u120 120),Z1075,Z1075⟩,⟨Z1765,Z5380,Z1765,Z1765⟩,⟨(R u121 Z2535 121),(R Z6720 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u12 Z496 12),Z3801,Z7515,(R u12 Z496 12)⟩,⟨(R u57 Z1248 57),Z4995,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5509 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2757,(R Z6813 u68 68),Z2757,Z2757⟩⟩,⟨⟨(R Z700 u110 110),(R Z4154 u84 84),Z7809,(R Z700 u110 110)⟩,⟨Z1394,(R Z5109 u84 84),Z1394,Z1394⟩,⟨(R u57 Z2100 57),(R Z5615 u96 96),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3055 121),Z6932,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3456,Z7173,(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,(R (R Z4458 u96 96) u120 120),Z921,Z921⟩,⟨(R u64 Z1616 64),(R Z5246 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2401,(R Z5780 u120 120),Z2401,Z2401⟩⟩,⟨⟨(R u7 Z341 7),Z3647,Z7338,(R u7 Z341 7)⟩,⟨(R u94 Z1110 94),(R Z4914 u84 84),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1813,(R Z5415 u120 120),Z1813,Z1813⟩,⟨(R u116 Z2589 116),(R Z6743 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u12 Z552 12),Z3840,Z7589,(R u12 Z552 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5040,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u7 Z1990 7),Z5531,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,(R Z6843 u68 68),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z742 71),Z4226,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u12 Z1410 12),(R Z5127 u84 84),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5631 u96 96),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3257,Z6986,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3325,Z7050,(R u1 Z15 1)⟩,⟨(R (R Z805 u76 76) u96 96),Z4310,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u94 Z1475 94),(R (R Z5162 u84 84) u120 120),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u108 Z2221 108),Z5653,(R u108 Z2221 108),(R u108 Z2221 108)⟩⟩,⟨⟨Z268,Z3522,Z7219,Z268⟩,⟨Z973,Z4518,Z973,Z973⟩,⟨Z1712,Z5321,Z1712,Z1712⟩,⟨Z2439,(R Z5820 u120 120),Z2439,Z2439⟩⟩,⟨⟨(R u65 Z421 65),Z3712,Z7416,(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),Z4946,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z5440 u96 96) u120 120),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2646 116),(R Z6769 u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z635,Z3967,Z7688,Z635⟩,⟨Z1359,(R Z5073 u84 84),Z1359,Z1359⟩,⟨Z2042,(R Z5585 u120 120),Z2042,Z2042⟩,⟨(R u64 Z2898 64),Z6888,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3378,Z7083,(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z4382,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1554,(R (R Z5191 u84 84) u120 120),Z1554,Z1554⟩,⟨(R u108 Z2274 108),(R Z5695 u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩⟩,⟨⟨(R u7 Z309 7),Z3569,Z7258,(R u7 Z309 7)⟩,⟨Z1041,Z4642,Z1041,Z1041⟩,⟨Z1751,(R Z5351 u96 96),Z1751,Z1751⟩,⟨(R u64 Z2474 64),(R Z5866 u120 120),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z473,Z3757,Z7469,Z473⟩,⟨Z1205,(R Z4981 u96 96),Z1205,Z1205⟩,⟨Z1908,(R Z5485 u120 120),Z1908,Z1908⟩,⟨(R (R u116 Z2713 116) u120 120),(R Z6793 u68 68),(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4118,Z7741,(R (R Z677 u30 30) u46 46)⟩,⟨Z1379,(R Z5095 u84 84),Z1379,Z1379⟩,⟨Z2074,(R Z5601 u96 96),Z2074,Z2074⟩,⟨Z3018,Z6910,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3436,Z7131,(R u65 Z68 65)⟩,⟨Z899,(R Z4435 u96 96),Z899,Z899⟩,⟨Z1597,(R Z5232 u120 120),Z1597,Z1597⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5750 u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z3611,Z7308,(R u71 Z329 71)⟩,⟨Z1082,(R Z4722 u120 120),Z1082,Z1082⟩,⟨Z1771,Z5389,Z1771,Z1771⟩,⟨(R u121 Z2544 121),(R Z6726 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z519,Z3809,Z7522,Z519⟩,⟨(R u121 Z1271 121),Z5006,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1963,(R Z5513 u96 96),Z1963,Z1963⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6822 u68 68),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4172 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1398,(R (R Z5115 u84 84) u96 96),Z1398,Z1398⟩,⟨(R u121 Z2117 121),(R Z5619 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),Z6937,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3488,Z7188,(R u12 Z159 12)⟩,⟨Z938,(R Z4462 u96 96),Z938,Z938⟩,⟨(R u1 Z1663 1),Z5271,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2408,Z5785,Z2408,Z2408⟩⟩,⟨⟨(R u71 Z362 71),Z3656,Z7345,(R u71 Z362 71)⟩,⟨(R Z1125 u118 118),(R Z4919 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1817,Z5420,Z1817,Z1817⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6749 u68 68),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u12 Z560 12),Z3859,Z7594,(R u12 Z560 12)⟩,⟨Z1317,(R Z5055 u120 120),Z1317,Z1317⟩,⟨(R u7 Z1996 7),(R Z5548 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2849,(R Z6856 u68 68),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z749 71),Z4245,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u12 Z1414 12),(R Z5132 u84 84),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2171,(R (R Z5635 u96 96) u120 120),Z2171,Z2171⟩,⟨(R (R Z3261 u125 125) u128 128),Z6993,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,Z7059,(R u65 Z19 65)⟩,⟨(R (R Z809 u76 76) u96 96),Z4334,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1485,(R Z5168 u84 84),Z1485,Z1485⟩,⟨(R u108 Z2225 108),Z5667,(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨Z287,Z3533,Z7227,Z287⟩,⟨Z981,(R Z4580 u120 120),Z981,Z981⟩,⟨Z1726,Z5338,Z1726,Z1726⟩,⟨Z2444,(R Z5835 u120 120),Z2444,Z2444⟩⟩,⟨⟨(R u65 Z428 65),Z3718,Z7436,(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),Z4951,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1876,(R Z5451 u120 120),Z1876,Z1876⟩,⟨Z2651,(R Z6774 u68 68),Z2651,Z2651⟩⟩,⟨⟨Z646,(R Z4071 u96 96),Z7692,Z646⟩,⟨Z1364,(R Z5078 u84 84),Z1364,Z1364⟩,⟨Z2049,(R Z5589 u96 96),Z2049,Z2049⟩,⟨(R u57 Z2941 57),Z6892,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,Z7090,(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z4391,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1564,Z5198,Z1564,Z1564⟩,⟨(R u108 Z2282 108),(R Z5702 u120 120),(R u108 Z2282 108),(R u108 Z2282 108)⟩⟩,⟨⟨(R u7 Z316 7),Z3575,Z7269,(R u7 Z316 7)⟩,⟨Z1053,Z4654,Z1053,Z1053⟩,⟨Z1756,(R Z5360 u120 120),Z1756,Z1756⟩,⟨(R u108 Z2498 108),(R Z5872 u120 120),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z486,Z3778,Z7491,Z486⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z4985 u96 96),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z1920,Z5493,Z1920,Z1920⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),(R Z6798 u68 68),(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u94 Z681 94),(R Z4130 u84 84),Z7747,(R u94 Z681 94)⟩,⟨Z1386,(R Z5100 u84 84),Z1386,Z1386⟩,⟨(R Z2080 u120 120),(R Z5607 u96 96),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3022 57),Z6919,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3443,Z7145,(R Z87 u68 68)⟩,⟨(R Z911 u84 84),(R Z4442 u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1602 u96 96),(R Z5237 u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2334,Z5760,Z2334,Z2334⟩⟩,⟨⟨(R u71 Z333 71),Z3620,Z7320,(R u71 Z333 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4727 u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1788,Z5397,Z1788,Z1788⟩,⟨(R u121 Z2551 121),(R Z6734 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z541 u76 76),Z3823,Z7528,(R Z541 u76 76)⟩,⟨(R u121 Z1279 121),Z5019,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5517 u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2771 u125 125),(R Z6832 u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4186 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u12 Z1402 12),(R (R Z5119 u84 84) u96 96),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u121 Z2125 121),(R Z5623 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6950,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3500,Z7193,(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,(R Z4467 u96 96),Z943,Z943⟩,⟨(R u1 Z1674 1),(R Z5289 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2418,(R Z5793 u120 120),Z2418,Z2418⟩⟩,⟨⟨(R u71 Z369 71),Z3666,Z7355,(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),Z4926,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1825,Z5425,Z1825,Z1825⟩,⟨Z2629,(R Z6753 u68 68),Z2629,Z2629⟩⟩,⟨⟨(R (R u12 Z571 12) u44 44),Z3864,Z7613,(R (R u12 Z571 12) u44 44)⟩,⟨(R u94 Z1325 94),(R Z5059 u84 84),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u71 Z2012 71),Z5558,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2863,(R Z6862 u68 68),Z2863,Z2863⟩⟩,⟨⟨(R u12 Z764 12),(R Z4263 u96 96),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5138 u84 84),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2200,(R (R Z5640 u96 96) u120 120),Z2200,Z2200⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7016,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,Z7069,(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z4350,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5175 u84 84) u120 120),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2233,(R Z5677 u120 120),Z2233,Z2233⟩⟩,⟨⟨Z292,Z3547,Z7241,Z292⟩,⟨(R Z992 u52 52),Z4594,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1735,(R Z5343 u96 96),Z1735,Z1735⟩,⟨Z2450,(R Z5844 u120 120),Z2450,Z2450⟩⟩,⟨⟨Z440,Z3737,Z7446,Z440⟩,⟨Z1189,Z4964,Z1189,Z1189⟩,⟨Z1894,(R Z5461 u120 120),Z1894,Z1894⟩,⟨Z2657,(R Z6782 u68 68),Z2657,Z2657⟩⟩,⟨⟨Z651,Z4083,Z7707,Z651⟩,⟨Z1369,(R Z5082 u84 84),Z1369,Z1369⟩,⟨Z2054,(R Z5593 u96 96),Z2054,Z2054⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6896,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3412,Z7107,(R u1 Z40 1)⟩,⟨Z877,Z4419,Z877,Z877⟩,⟨Z1577,Z5207,Z1577,Z1577⟩,⟨(R u108 (R Z2292 u76 76) 108),(R Z5706 u120 120),(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩⟩,⟨⟨(R u71 Z320 71),Z3591,Z7293,(R u71 Z320 71)⟩,⟨Z1070,Z4670,Z1070,Z1070⟩,⟨Z1760,Z5371,Z1760,Z1760⟩,⟨(R u57 Z2512 57),(R Z6716 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z490 u76 76),Z3784,Z7506,(R Z490 u76 76)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z4989 u96 96),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z1925,Z5502,Z1925,Z1925⟩,⟨Z2738,(R Z6807 u68 68),Z2738,Z2738⟩⟩,⟨⟨Z689,(R (R Z4140 u84 84) u96 96),Z7753,Z689⟩,⟨Z1390,(R Z5105 u84 84),Z1390,Z1390⟩,⟨(R u57 Z2086 57),(R Z5611 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3045 121),Z6924,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3449,Z7153,(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,(R Z4448 u96 96),Z915,Z915⟩,⟨Z1611,(R Z5242 u96 96),Z1611,Z1611⟩,⟨(R (R Z2344 u110 110) u125 125),Z5772,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z3641,Z7333,(R u7 Z337 7)⟩,⟨(R u94 Z1104 94),(R (R Z4908 u84 84) u96 96),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1797,Z5406,Z1797,Z1797⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6739 u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u12 Z547 12),Z3830,Z7578,(R u12 Z547 12)⟩,⟨Z1290,Z5034,Z1290,Z1290⟩,⟨(R u7 Z1981 7),Z5521,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2828,(R Z6839 u68 68),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z733 71),Z4208,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u12 Z1406 12),(R (R Z5123 u84 84) u96 96),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2136,(R Z5627 u96 96),Z2136,Z2136⟩,⟨Z3231,Z6973,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3506,Z7199,(R u71 (R u65 Z221 65) 71)⟩,⟨Z961,Z4486,Z961,Z961⟩,⟨(R u65 Z1694 65),(R Z5300 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2427,(R Z5799 u120 120),Z2427,Z2427⟩⟩,⟨⟨(R u1 Z389 1),Z3690,Z7364,(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),(R Z4934 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5431 u96 96),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2634 u52 52),(R Z6757 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z615,Z3881,Z7637,Z615⟩,⟨(R Z1338 u122 122),(R Z5064 u84 84),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u71 Z2019 71),(R Z5569 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2869,(R Z6868 u68 68),Z2869,Z2869⟩⟩,⟨⟨(R u12 Z771 12),Z4276,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1447,(R Z5146 u84 84),Z1447,Z1447⟩,⟨Z2209,(R Z5645 u96 96),Z2209,Z2209⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7039,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41468 ok41468)
